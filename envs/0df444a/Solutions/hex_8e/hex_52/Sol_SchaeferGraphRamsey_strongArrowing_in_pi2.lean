-- Prove2me | solution 1 for SchaeferGraphRamsey.strongArrowing_in_pi2
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-07T10:12:23.377056+00:00
-- url     : https://prove2.me/submissions/03aff2c6-fd8f-456e-ba9b-9da80a15f31d

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Definitions.hex_84.hex_b5.Def_BudgetCoreExchange_Sigma2P
import Definitions.hex_59.hex_d6.Def_SchaeferGraphRamsey_Core
import Definitions.hex_4a.hex_35.Def_SchaeferGraphRamsey_Pi2P

set_option autoImplicit false

/-! ==================== PointerMachine.lean ==================== -/


namespace SchaeferGraphRamseyPM

open CookPvsNP

/-- Direction of a pointer movement in a `k`-head two-way deterministic finite automaton. -/
inductive Dir where
  | left
  | stay
  | right
  deriving DecidableEq, Repr

instance : Fintype Dir where
  elems := {.left, .stay, .right}
  complete := by intro d; cases d <;> simp

/-- Move a bounded pointer `p ≤ L` by one step in direction `d`, clamping to `[0, L]`. -/
def Dir.apply (L p : ℕ) : Dir → ℕ
  | .left => p - 1
  | .stay => p
  | .right => if p < L then p + 1 else p

theorem Dir.apply_le {L p : ℕ} (hp : p ≤ L) (d : Dir) : d.apply L p ≤ L := by
  cases d with
  | left => dsimp [Dir.apply]; omega
  | stay => exact hp
  | right => dsimp [Dir.apply]; split_ifs <;> omega

/-- A `k`-head two-way deterministic finite automaton (`PointerMachine`) over input alphabet `Sym`. -/
structure PointerMachine (Sym : Type) (k : ℕ) where
  Q : Type
  [finQ : Fintype Q]
  [decQ : DecidableEq Q]
  q₀ : Q
  qaccept : Q
  qreject : Q
  accept_ne_reject : qaccept ≠ qreject
  δ : Q → (Fin k → Option Sym) → (Fin k → Bool) → (Fin k → Fin k → Bool) → Q × (Fin k → Dir)

attribute [instance] PointerMachine.finQ PointerMachine.decQ

namespace PointerMachine

variable {Sym : Type} {k : ℕ} (M : PointerMachine Sym k)

def IsHalting (q : M.Q) : Prop := q = M.qaccept ∨ q = M.qreject

instance (q : M.Q) : Decidable (M.IsHalting q) := by
  unfold IsHalting; infer_instance

/-- One step of the `PointerMachine` on input `s`. -/
def step (s : List Sym) (cfg : M.Q × (Fin k → ℕ)) : M.Q × (Fin k → ℕ) :=
  if M.IsHalting cfg.1 then cfg
  else
    let syms : Fin k → Option Sym := fun j => s[cfg.2 j]?
    let zeros : Fin k → Bool := fun j => decide (cfg.2 j = 0)
    let sames : Fin k → Fin k → Bool := fun i j => decide (cfg.2 i = cfg.2 j)
    let (q', dirs) := M.δ cfg.1 syms zeros sames
    (q', fun j => (dirs j).apply s.length (cfg.2 j))

def init : M.Q × (Fin k → ℕ) := (M.q₀, fun _ => 0)

def run (s : List Sym) (n : ℕ) : M.Q × (Fin k → ℕ) := (M.step s)^[n] M.init

def HaltsWithin (n : ℕ) (s : List Sym) : Prop := M.IsHalting (M.run s n).1

def Accepts (s : List Sym) : Prop := ∃ n, (M.run s n).1 = M.qaccept

private theorem run_succ (s : List Sym) (n : ℕ) :
    M.run s (n + 1) = M.step s (M.run s n) :=
  Function.iterate_succ_apply' (M.step s) n M.init

theorem run_pos_le (s : List Sym) (n : ℕ) : ∀ j, (M.run s n).2 j ≤ s.length := by
  induction n with
  | zero => intro j; exact Nat.zero_le _
  | succ n ih =>
      intro j
      rw [run_succ]
      unfold step
      split_ifs
      · exact ih j
      · exact Dir.apply_le (ih j) _

/-! ### Compilation to a 1-tape `CookPvsNP.TM` -/

inductive TapeSym (Sym : Type) (k : ℕ) where
  | raw (a : Sym)
  | cell (sym : Option Sym) (isLeft : Bool) (heads : Fin k → Bool)
  deriving DecidableEq

private def tapeSymEquiv (Sym : Type) (k : ℕ) :
    TapeSym Sym k ≃ Sym ⊕ (Option Sym × Bool × (Fin k → Bool)) where
  toFun
    | .raw a => Sum.inl a
    | .cell sym isLeft heads => Sum.inr (sym, isLeft, heads)
  invFun
    | Sum.inl a => .raw a
    | Sum.inr (sym, isLeft, heads) => .cell sym isLeft heads
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro (_ | ⟨_, _, _⟩) <;> rfl

instance instFintypeTapeSym [Fintype Sym] : Fintype (TapeSym Sym k) :=
  Fintype.ofEquiv _ (tapeSymEquiv Sym k).symm

/-- Finite control states of the compiled 1-tape Turing machine. -/
inductive SimState (Sym : Type) (k : ℕ) (Q : Type) where
  | initStart
  | initRest
  | initRewind
  | enterScan (q : Q)
  | scanR (q : Q) (syms : Fin k → Option Sym) (zeros : Fin k → Bool) (sames : Fin k → Fin k → Bool)
  | moveL (q : Q) (dirs : Fin k → Dir) (carryL : Fin k → Bool)
  | enterMoveR (q : Q) (dirs : Fin k → Dir)
  | moveR (q : Q) (dirs : Fin k → Dir) (carryR : Fin k → Bool)
  | rewind (q : Q)
  | qaccept
  | qreject
  deriving DecidableEq

private def simStateEquiv (Sym : Type) (k : ℕ) (Q : Type) :
    SimState Sym k Q ≃
      (Unit ⊕ Unit ⊕ Unit) ⊕
      (Q ⊕
       (Q × (Fin k → Option Sym) × (Fin k → Bool) × (Fin k → Fin k → Bool)) ⊕
       (Q × (Fin k → Dir) × (Fin k → Bool)) ⊕
       (Q × (Fin k → Dir)) ⊕
       (Q × (Fin k → Dir) × (Fin k → Bool)) ⊕
       Q ⊕ Unit ⊕ Unit) where
  toFun
    | .initStart => Sum.inl (Sum.inl ())
    | .initRest => Sum.inl (Sum.inr (Sum.inl ()))
    | .initRewind => Sum.inl (Sum.inr (Sum.inr ()))
    | .enterScan q => Sum.inr (Sum.inl q)
    | .scanR q s z eq => Sum.inr (Sum.inr (Sum.inl (q, s, z, eq)))
    | .moveL q d c => Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, d, c))))
    | .enterMoveR q d => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, d)))))
    | .moveR q d c => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, d, c))))))
    | .rewind q => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q))))))
    | .qaccept => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))
    | .qreject => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))
  invFun
    | Sum.inl (Sum.inl ()) => .initStart
    | Sum.inl (Sum.inr (Sum.inl ())) => .initRest
    | Sum.inl (Sum.inr (Sum.inr ())) => .initRewind
    | Sum.inr (Sum.inl q) => .enterScan q
    | Sum.inr (Sum.inr (Sum.inl (q, s, z, eq))) => .scanR q s z eq
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, d, c)))) => .moveL q d c
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, d))))) => .enterMoveR q d
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, d, c)))))) => .moveR q d c
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q)))))) => .rewind q
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))) => .qaccept
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))) => .qreject
  left_inv := by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> rfl
  right_inv := by
    rintro ((⟨⟩ | ⟨⟩ | ⟨⟩) | (_ | ⟨_, _, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | _ | ⟨⟩ | ⟨⟩)) <;> rfl

instance instFintypeSimState [Fintype Sym] [Fintype M.Q] : Fintype (SimState Sym k M.Q) :=
  Fintype.ofEquiv _ (simStateEquiv Sym k M.Q).symm

/-- Transition function of the compiled 1-tape Turing machine. -/
def simDelta [DecidableEq Sym] :
    SimState Sym k M.Q → Option (TapeSym Sym k) →
    SimState Sym k M.Q × Option (TapeSym Sym k) × Move
  | .initStart, some (.raw a) =>
      (.initRest, some (.cell (some a) true (fun _ => true)), .right)
  | .initStart, none =>
      (.enterScan M.q₀, some (.cell none true (fun _ => true)), .left)
  | .initRest, some (.raw a) =>
      (.initRest, some (.cell (some a) false (fun _ => false)), .right)
  | .initRest, none =>
      (.initRewind, some (.cell none false (fun _ => false)), .left)
  | .initRewind, some (.cell sym true heads) =>
      (.enterScan M.q₀, some (.cell sym true heads), .left)
  | .initRewind, s =>
      (.initRewind, s, .left)
  | .enterScan q, none =>
      if q = M.qaccept then (.qaccept, none, .right)
      else if q = M.qreject then (.qreject, none, .right)
      else (.scanR q (fun _ => none) (fun _ => false) (fun _ _ => false), none, .right)
  | .scanR q syms zeros sames, some (.cell sym isLeft heads) =>
      let syms' : Fin k → Option Sym := fun j => if heads j then sym else syms j
      let zeros' : Fin k → Bool := fun j => zeros j || (heads j && isLeft)
      let sames' : Fin k → Fin k → Bool := fun i j => sames i j || (heads i && heads j)
      match sym with
      | some a =>
          (.scanR q syms' zeros' sames', some (.cell (some a) isLeft heads), .right)
      | none =>
          let (q', dirs) := M.δ q syms' zeros' sames'
          if isLeft then
            (.enterScan q', some (.cell none true heads), .left)
          else
            let leaveL : Fin k → Bool := fun j => heads j && (dirs j == .left)
            let heads' : Fin k → Bool := fun j => heads j && !(dirs j == .left)
            (.moveL q' dirs leaveL, some (.cell none false heads'), .left)
  | .moveL q' dirs carryL, some (.cell sym isLeft heads) =>
      if isLeft then
        let heads' : Fin k → Bool := fun j => carryL j || heads j
        (.enterMoveR q' dirs, some (.cell sym true heads'), .left)
      else
        let leaveL : Fin k → Bool := fun j => heads j && (dirs j == .left)
        let heads' : Fin k → Bool := fun j => carryL j || (heads j && !(dirs j == .left))
        (.moveL q' dirs leaveL, some (.cell sym false heads'), .left)
  | .enterMoveR q' dirs, none =>
      (.moveR q' dirs (fun _ => false), none, .right)
  | .moveR q' dirs carryR, some (.cell sym isLeft heads) =>
      match sym with
      | some a =>
          let leaveR : Fin k → Bool := fun j => heads j && (dirs j == .right)
          let heads' : Fin k → Bool := fun j => carryR j || (heads j && !(dirs j == .right))
          (.moveR q' dirs leaveR, some (.cell (some a) isLeft heads'), .right)
      | none =>
          let heads' : Fin k → Bool := fun j => carryR j || heads j
          (.rewind q', some (.cell none isLeft heads'), .left)
  | .rewind q', some (.cell sym true heads) =>
      (.enterScan q', some (.cell sym true heads), .left)
  | .rewind q', s =>
      (.rewind q', s, .left)
  | _, s => (.qreject, s, .right)

def compile [DecidableEq Sym] [Fintype Sym] : TM (TapeSym Sym k) where
  Q := SimState Sym k M.Q
  q₀ := .initStart
  qaccept := .qaccept
  qreject := .qreject
  accept_ne_reject := by intro h; cases h
  δ := M.simDelta

/-! ### Lightweight TM stepping helpers (avoid unfolding `compile` Fintype instances) -/

private theorem compile_step_right [DecidableEq Sym] [Fintype Sym]
    {q q' : SimState Sym k M.Q} {s s' : Option (TapeSym Sym k)}
    {l r : List (Option (TapeSym Sym k))}
    (ha : q ≠ .qaccept) (hr : q ≠ .qreject)
    (hδ : M.simDelta q s = (q', s', .right)) :
    M.compile.step { state := q, left := l, head := s, right := r } =
      { state := q', left := s' :: l, head := r.headD none, right := r.tail } := by
  have hnot : ¬ M.compile.IsHalting { state := q, left := l, head := s, right := r } := by
    intro h; rcases h with h | h; exact ha h; exact hr h
  rw [TM.step, if_neg hnot]
  dsimp only [compile]
  rw [hδ]

private theorem compile_step_left_nil [DecidableEq Sym] [Fintype Sym]
    {q q' : SimState Sym k M.Q} {s s' : Option (TapeSym Sym k)}
    {r : List (Option (TapeSym Sym k))}
    (ha : q ≠ .qaccept) (hr : q ≠ .qreject)
    (hδ : M.simDelta q s = (q', s', .left)) :
    M.compile.step { state := q, left := [], head := s, right := r } =
      { state := q', left := [], head := none, right := s' :: r } := by
  have hnot : ¬ M.compile.IsHalting { state := q, left := [], head := s, right := r } := by
    intro h; rcases h with h | h; exact ha h; exact hr h
  rw [TM.step, if_neg hnot]
  dsimp only [compile]
  rw [hδ]

private theorem compile_step_left_cons [DecidableEq Sym] [Fintype Sym]
    {q q' : SimState Sym k M.Q} {s s' a : Option (TapeSym Sym k)}
    {l r : List (Option (TapeSym Sym k))}
    (ha : q ≠ .qaccept) (hr : q ≠ .qreject)
    (hδ : M.simDelta q s = (q', s', .left)) :
    M.compile.step { state := q, left := a :: l, head := s, right := r } =
      { state := q', left := l, head := a, right := s' :: r } := by
  have hnot : ¬ M.compile.IsHalting { state := q, left := a :: l, head := s, right := r } := by
    intro h; rcases h with h | h; exact ha h; exact hr h
  rw [TM.step, if_neg hnot]
  dsimp only [compile]
  rw [hδ]

private theorem run_add {Γ : Type} (T : TM Γ) (m n : ℕ) (c : Cfg Γ T.Q) :
    T.run (m + n) c = T.run n (T.run m c) := by
  simp only [TM.run, Nat.add_comm m n, Function.iterate_add_apply]

private theorem run_succ_left {Γ : Type} (T : TM Γ) (n : ℕ) (c : Cfg Γ T.Q) :
    T.run (n + 1) c = T.run n (T.step c) :=
  Function.iterate_succ_apply T.step n c

private theorem run_one {Γ : Type} (T : TM Γ) (c : Cfg Γ T.Q) :
    T.run 1 c = T.step c := rfl

private theorem run_halting {Γ : Type} (T : TM Γ) {c : Cfg Γ T.Q} (h : T.IsHalting c) (n : ℕ) :
    T.run n c = c := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [run_succ_left, TM.step, if_pos h, ih]

/-! ### Tape encoding and sweep correctness lemmas -/

private def cellAt (s : List Sym) (pos : Fin k → ℕ) (i : ℕ) : Option (TapeSym Sym k) :=
  some (.cell s[i]? (decide (i = 0)) (fun j => decide (pos j = i)))

private def tapeSlice (s : List Sym) (pos : Fin k → ℕ) (a b : ℕ) : List (Option (TapeSym Sym k)) :=
  (List.range (b - a)).map (fun t => cellAt s pos (a + t))

private theorem tapeSlice_zero (s : List Sym) (pos : Fin k → ℕ) (a : ℕ) :
    tapeSlice s pos a a = [] := by
  simp [tapeSlice]

private theorem tapeSlice_cons {s : List Sym} {pos : Fin k → ℕ} {a b : ℕ} (h : a < b) :
    tapeSlice s pos a b = cellAt s pos a :: tapeSlice s pos (a + 1) b := by
  unfold tapeSlice
  have hsub : b - a = (b - (a + 1)) + 1 := by omega
  rw [hsub, List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [Nat.add_zero]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_apply]
  congr 1; omega

private theorem tapeSlice_snoc {s : List Sym} {pos : Fin k → ℕ} {a b : ℕ} (h : a ≤ b) :
    tapeSlice s pos a (b + 1) = tapeSlice s pos a b ++ [cellAt s pos b] := by
  unfold tapeSlice
  have hsub : b + 1 - a = (b - a) + 1 := by omega
  rw [hsub, List.range_succ, List.map_append, List.map_singleton]
  have heq : a + (b - a) = b := by omega
  rw [heq]

/-- Canonical resting configuration at `enterScan q` (head on blank just left of cell 0). -/
private def enterCfg [DecidableEq Sym] [Fintype Sym]
    (s : List Sym) (q : M.Q) (pos : Fin k → ℕ) :
    Cfg (TapeSym Sym k) (M.compile).Q :=
  { state := .enterScan q
    left := []
    head := none
    right := tapeSlice s pos 0 (s.length + 1) }

/-! #### Phase 0: Initialization (`init` → `enterCfg s M.q₀ (fun _ => 0)`) -/

private theorem sim_initRest [DecidableEq Sym] [Fintype Sym] (s : List Sym) :
    ∀ (d i : ℕ), 1 ≤ i → i + d = s.length →
      M.compile.run (d + 1)
        { state := .initRest
          left := (tapeSlice s (fun _ => 0) 0 i).reverse
          head := ((s.drop i).map (some ∘ TapeSym.raw)).headD none
          right := ((s.drop i).map (some ∘ TapeSym.raw)).tail } =
      { state := .initRewind
        left := (tapeSlice s (fun _ => 0) 0 (s.length - 1)).reverse
        head := cellAt s (fun _ => 0) (s.length - 1)
        right := [cellAt s (fun _ => 0) s.length] } := by
  intro d
  induction d with
  | zero =>
      intro i hi hlen
      have hi_eq : i = s.length := by omega
      subst hi_eq
      simp only [Nat.zero_add, List.drop_length, List.map_nil, List.headD_nil, List.tail_nil]
      rw [run_one]
      have hsnoc : tapeSlice s (fun _ : Fin k => 0) 0 s.length =
          tapeSlice s (fun _ : Fin k => 0) 0 (s.length - 1) ++ [cellAt s (fun _ : Fin k => 0) (s.length - 1)] := by
        have := tapeSlice_snoc (s := s) (pos := fun _ : Fin k => 0) (a := 0) (b := s.length - 1) (by omega)
        rwa [show s.length - 1 + 1 = s.length by omega] at this
      rw [hsnoc, List.reverse_append, List.reverse_singleton, List.singleton_append]
      rw [M.compile_step_left_cons (by simp) (by simp) rfl]
      congr 1
      have hcell_end : some (.cell none false (fun _ : Fin k => false)) = cellAt s (fun _ => 0) s.length := by
        simp only [cellAt, List.getElem?_eq_none (le_refl s.length)]
        have hne0 : s.length ≠ 0 := by omega
        have hne0' : (0 : ℕ) ≠ s.length := by omega
        simp only [hne0, decide_false]
        congr 2; funext j; simp [hne0']
      rw [hcell_end]
  | succ d ih =>
      intro i hi hlen
      have hilt : i < s.length := by omega
      have hdrop : s.drop i = s[i] :: s.drop (i + 1) := List.drop_eq_getElem_cons hilt
      rw [run_succ_left, hdrop]
      simp only [List.map_cons, Function.comp_apply, List.headD_cons, List.tail_cons]
      rw [M.compile_step_right (by simp) (by simp) rfl]
      have hcell_i : some (.cell (some s[i]) false (fun _ : Fin k => false)) = cellAt s (fun _ => 0) i := by
        simp only [cellAt, List.getElem?_eq_getElem hilt]
        have hne0 : i ≠ 0 := by omega
        have hne0' : (0 : ℕ) ≠ i := by omega
        simp only [hne0, decide_false]
        congr 2; funext j; simp [hne0']
      rw [hcell_i]
      have hrev : cellAt s (fun _ : Fin k => 0) i :: (tapeSlice s (fun _ : Fin k => 0) 0 i).reverse =
          (tapeSlice s (fun _ : Fin k => 0) 0 (i + 1)).reverse := by
        rw [tapeSlice_snoc (by omega), List.reverse_append, List.reverse_singleton, List.singleton_append]
      rw [hrev]
      exact ih (i + 1) (by omega) (by omega)

private theorem sim_rewind_gen [DecidableEq Sym] [Fintype Sym]
    (s : List Sym) (pos : Fin k → ℕ) (q : M.Q) (st : SimState Sym k M.Q)
    (baseL : List (Option (TapeSym Sym k))) (hbase : baseL = [] ∨ baseL = [none])
    (hst_halt : st ≠ .qaccept ∧ st ≠ .qreject)
    (hst_step : ∀ (sym : Option Sym) (isLeft : Bool) (heads : Fin k → Bool),
      M.simDelta st (some (.cell sym isLeft heads)) =
        if isLeft then (.enterScan q, some (.cell sym true heads), .left)
        else (st, some (.cell sym false heads), .left)) :
    ∀ (i : ℕ), i ≤ s.length →
      M.compile.run (i + 1)
        { state := st
          left := (tapeSlice s pos 0 i).reverse ++ baseL
          head := cellAt s pos i
          right := tapeSlice s pos (i + 1) (s.length + 1) } =
      M.enterCfg s q pos := by
  intro i hi
  induction i with
  | zero =>
      rw [run_one, tapeSlice_zero, List.reverse_nil, List.nil_append]
      have hcell0 : cellAt s pos 0 = some (.cell s[0]? true (fun j => decide (pos j = 0))) := by
        simp [cellAt]
      have hδ : M.simDelta st (cellAt s pos 0) = (.enterScan q, cellAt s pos 0, .left) := by
        rw [hcell0, hst_step]; simp
      have hcons := tapeSlice_cons (s := s) (pos := pos) (a := 0) (b := s.length + 1) (Nat.zero_lt_succ _)
      rcases hbase with rfl | rfl
      · rw [M.compile_step_left_nil hst_halt.1 hst_halt.2 hδ]
        simp only [enterCfg, hcons]
      · rw [M.compile_step_left_cons hst_halt.1 hst_halt.2 hδ]
        simp only [enterCfg, hcons]
  | succ i ih =>
      rw [run_succ_left]
      have hsnoc := tapeSlice_snoc (s := s) (pos := pos) (a := 0) (b := i) (Nat.zero_le i)
      have hcons := tapeSlice_cons (s := s) (pos := pos) (a := i + 1) (b := s.length + 1) (by omega)
      have hcell : cellAt s pos (i + 1) = some (.cell s[i + 1]? false (fun j => decide (pos j = i + 1))) := by
        simp [cellAt]
      have hδ : M.simDelta st (cellAt s pos (i + 1)) = (st, cellAt s pos (i + 1), .left) := by
        rw [hcell, hst_step]; simp
      rw [hsnoc, List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons_append]
      rw [M.compile_step_left_cons hst_halt.1 hst_halt.2 hδ, ← hcons]
      exact ih (by omega)

private theorem sim_init [DecidableEq Sym] [Fintype Sym] (s : List Sym) :
    M.compile.run (2 * s.length + 1) (M.compile.init (s.map TapeSym.raw)) =
      M.enterCfg s M.q₀ (fun _ => 0) := by
  cases s with
  | nil =>
      simp only [List.length_nil, Nat.mul_zero, Nat.zero_add, List.map_nil]
      have hinit0 : M.compile.init [] = { state := .initStart, left := [], head := none, right := [] } := rfl
      rw [hinit0, run_one, M.compile_step_left_nil (by simp) (by simp) rfl]
      have hcons := tapeSlice_cons (s := ([] : List Sym)) (pos := fun _ : Fin k => 0) (a := 0) (b := 1) (by omega)
      rw [enterCfg]
      simp only [List.length_nil, Nat.zero_add]
      rw [hcons, tapeSlice_zero]
      simp [cellAt]
  | cons a tl =>
      set s := a :: tl
      have hlen : s.length = tl.length + 1 := rfl
      let n1 : ℕ := 1
      let n2 : ℕ := tl.length + 1
      let n3 : ℕ := tl.length + 1
      have hsteps : 2 * s.length + 1 = n1 + (n2 + n3) := by simp [n1, n2, n3, hlen]; omega
      rw [hsteps, run_add, run_add]
      change M.compile.run (tl.length + 1) (M.compile.run (tl.length + 1) (M.compile.run 1 (M.compile.init (s.map TapeSym.raw)))) = _
      rw [run_one]
      have hinit : M.compile.init (s.map TapeSym.raw) =
          { state := .initStart, left := [], head := some (.raw a),
            right := tl.map (some ∘ TapeSym.raw) } := by
        simp [TM.init, compile, s, List.map_map]
      rw [hinit, M.compile_step_right (by simp) (by simp) rfl]
      have hcell0 : some (.cell (some a) true (fun _ : Fin k => true)) = cellAt s (fun _ => 0) 0 := by
        simp [cellAt, s]
      have hrev1 : [cellAt s (fun _ : Fin k => 0) 0] = (tapeSlice s (fun _ : Fin k => 0) 0 1).reverse := by
        rw [tapeSlice_cons (by omega), tapeSlice_zero, List.reverse_singleton]
      rw [hcell0, hrev1]
      have htl_drop : tl.map (some ∘ TapeSym.raw (k := k)) = (s.drop 1).map (some ∘ TapeSym.raw (k := k)) := rfl
      rw [htl_drop, M.sim_initRest s tl.length 1 (by omega) (by omega)]
      have hts_end : [cellAt s (fun _ : Fin k => 0) s.length] =
          tapeSlice s (fun _ : Fin k => 0) (tl.length + 1) (s.length + 1) := by
        rw [← hlen, tapeSlice_cons (Nat.lt_succ_self _), tapeSlice_zero]
      have hsub1 : s.length - 1 = tl.length := by omega
      rw [hsub1, hts_end]
      simpa using M.sim_rewind_gen s (fun _ => 0) M.q₀ .initRewind [] (Or.inl rfl) (by simp)
        (fun sym isLeft heads => by cases isLeft <;> rfl) tl.length (by omega)

/-! #### Phase 1–4: Simulating one `PointerMachine` step -/

private theorem sim_scanR [DecidableEq Sym] [Fintype Sym]
    (s : List Sym) (q : M.Q) (pos : Fin k → ℕ) (hpos : ∀ j, pos j ≤ s.length) :
    ∀ (d i : ℕ) (hdi : i + d = s.length)
      (syms : Fin k → Option Sym) (zeros : Fin k → Bool) (sames : Fin k → Fin k → Bool),
      (∀ j, pos j < i → syms j = s[pos j]?) →
      (∀ j, zeros j = decide (pos j = 0 ∧ pos j < i)) →
      (∀ j₁ j₂, sames j₁ j₂ = decide (pos j₁ = pos j₂ ∧ pos j₁ < i)) →
      M.compile.run d
        { state := .scanR q syms zeros sames
          left := (tapeSlice s pos 0 i).reverse ++ [none]
          head := cellAt s pos i
          right := tapeSlice s pos (i + 1) (s.length + 1) } =
      { state := .scanR q
          (fun j => if pos j < s.length then s[pos j]? else syms j)
          (fun j => decide (pos j = 0 ∧ pos j < s.length))
          (fun j₁ j₂ => decide (pos j₁ = pos j₂ ∧ pos j₁ < s.length))
        left := (tapeSlice s pos 0 s.length).reverse ++ [none]
        head := cellAt s pos s.length
        right := [] } := by
  intro d
  induction d with
  | zero =>
      intro i hdi syms zeros sames hsy hze hsa
      have hi_eq : i = s.length := by omega
      subst hi_eq
      simp only [TM.run, Function.iterate_zero, id_eq, tapeSlice_zero]
      congr 1
      · congr 1
        · funext j; split_ifs with hlt
          · exact hsy j hlt
          · rfl
        · funext j; exact hze j
        · funext j₁ j₂; exact hsa j₁ j₂
  | succ d ih =>
      intro i hdi syms zeros sames hsy hze hsa
      have hilt : i < s.length := by omega
      rw [run_succ_left]
      have hcons := tapeSlice_cons (s := s) (pos := pos) (a := i + 1) (b := s.length + 1) (by omega)
      have hsnoc := tapeSlice_snoc (s := s) (pos := pos) (a := 0) (b := i) (Nat.zero_le i)
      have hcell : cellAt s pos i = some (.cell (some s[i]) (decide (i = 0)) (fun j => decide (pos j = i))) := by
        simp [cellAt, List.getElem?_eq_getElem hilt]
      let syms' : Fin k → Option Sym := fun j => if decide (pos j = i) then some s[i] else syms j
      let zeros' : Fin k → Bool := fun j => zeros j || (decide (pos j = i) && decide (i = 0))
      let sames' : Fin k → Fin k → Bool := fun j₁ j₂ => sames j₁ j₂ || (decide (pos j₁ = i) && decide (pos j₂ = i))
      have hδ : M.simDelta (.scanR q syms zeros sames) (cellAt s pos i) =
          (.scanR q syms' zeros' sames', cellAt s pos i, .right) := by
        rw [hcell]; rfl
      rw [M.compile_step_right (by simp) (by simp) hδ, hcons, List.headD_cons, List.tail_cons]
      rw [show cellAt s pos i :: ((tapeSlice s pos 0 i).reverse ++ [none]) =
          (tapeSlice s pos 0 (i + 1)).reverse ++ [none] by
        rw [hsnoc, List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons_append]]
      have hsy' : ∀ j, pos j < i + 1 → syms' j = s[pos j]? := by
        intro j hj
        dsimp only [syms']
        by_cases heq : pos j = i
        · simp [heq, List.getElem?_eq_getElem hilt]
        · simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact hsy j (by omega)
      have hze' : ∀ j, zeros' j = decide (pos j = 0 ∧ pos j < i + 1) := by
        intro j; dsimp only [zeros']; rw [hze j]
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        omega
      have hsa' : ∀ j₁ j₂, sames' j₁ j₂ = decide (pos j₁ = pos j₂ ∧ pos j₁ < i + 1) := by
        intro j₁ j₂; dsimp only [sames']; rw [hsa j₁ j₂]
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        omega
      rw [ih (i + 1) (by omega) syms' zeros' sames' hsy' hze' hsa']
      congr 2
      funext j
      split_ifs with hlt
      · rfl
      · dsimp only [syms']
        have hne_i : pos j ≠ i := by omega
        simp [hne_i]

private def posL (pos : Fin k → ℕ) (dirs : Fin k → Dir) : Fin k → ℕ :=
  fun j => if dirs j = .left then pos j - 1 else pos j

private def posR (L : ℕ) (pos : Fin k → ℕ) (dirs : Fin k → Dir) : Fin k → ℕ :=
  fun j => (dirs j).apply L (pos j)

private theorem dir_posR_after_posL (L p : ℕ) (d : Dir) :
    d.apply L p =
      if d = .right ∧ (if d = .left then p - 1 else p) < L
      then (if d = .left then p - 1 else p) + 1
      else (if d = .left then p - 1 else p) := by
  cases d <;> simp [Dir.apply]

private theorem dir_moveL_zero (p : ℕ) (d : Dir) :
    ((decide (p = 1) && (d == .left)) || decide (p = 0)) =
      decide ((if d = .left then p - 1 else p) = 0) := by
  cases d <;> apply Bool.eq_iff_iff.mpr <;> simp <;> omega

private theorem dir_moveL_succ (p i : ℕ) (d : Dir) :
    ((decide (p = i + 2) && (d == .left)) || (decide (p = i + 1) && !(d == .left))) =
      decide ((if d = .left then p - 1 else p) = i + 1) := by
  cases d <;> apply Bool.eq_iff_iff.mpr <;> simp <;> omega

private theorem dir_moveR_end (L p : ℕ) (hL : 0 < L) (hp : p ≤ L) (d : Dir) :
    ((decide (0 < L ∧ (if d = .left then p - 1 else p) + 1 = L) && (d == .right)) ||
      decide ((if d = .left then p - 1 else p) = L)) =
      decide (d.apply L p = L) := by
  cases d
  · have hlr : (Dir.left == Dir.right) = false := rfl
    simp [Dir.apply, hlr]; rfl
  · have hsr : (Dir.stay == Dir.right) = false := rfl
    simp [Dir.apply, hsr]; rfl
  · apply Bool.eq_iff_iff.mpr
    by_cases hlt : p < L <;> simp [Dir.apply, hlt] <;> omega

private theorem dir_moveR_mid (L p i : ℕ) (hi : i < L) (d : Dir) :
    ((decide (0 < i ∧ (if d = .left then p - 1 else p) + 1 = i) && (d == .right)) ||
      (decide ((if d = .left then p - 1 else p) = i) && !(d == .right))) =
      decide (d.apply L p = i) := by
  cases d
  · have hlr : (Dir.left == Dir.right) = false := rfl
    simp [Dir.apply, hlr]; rfl
  · have hsr : (Dir.stay == Dir.right) = false := rfl
    simp [Dir.apply, hsr]; rfl
  · apply Bool.eq_iff_iff.mpr
    by_cases hlt : p < L <;> simp [Dir.apply, hlt] <;> omega

private theorem dir_turnL_end (L p : ℕ) (hL : 0 < L) (hp : p ≤ L) (d : Dir) :
    (decide (p = L) && !(d == .left)) =
      decide ((if d = .left then p - 1 else p) = L) := by
  cases d <;> apply Bool.eq_iff_iff.mpr <;> simp <;> omega

private theorem posR_eq_after_posL {L : ℕ} {pos : Fin k → ℕ} {dirs : Fin k → Dir} (j : Fin k) :
    posR L pos dirs j =
      if dirs j = .right ∧ posL pos dirs j < L then posL pos dirs j + 1 else posL pos dirs j :=
  dir_posR_after_posL L (pos j) (dirs j)

private theorem sim_moveL [DecidableEq Sym] [Fintype Sym]
    (s : List Sym) (q' : M.Q) (pos : Fin k → ℕ) (dirs : Fin k → Dir)
    (hpos : ∀ j, pos j ≤ s.length) (hne0 : 0 < s.length) :
    ∀ (i : ℕ) (hi : i < s.length),
      M.compile.run (i + 1)
        { state := .moveL q' dirs (fun j => decide (pos j = i + 1) && (dirs j == .left))
          left := (tapeSlice s pos 0 i).reverse ++ [none]
          head := cellAt s pos i
          right := tapeSlice s (posL pos dirs) (i + 1) (s.length + 1) } =
      { state := .enterMoveR q' dirs
        left := []
        head := none
        right := tapeSlice s (posL pos dirs) 0 (s.length + 1) } := by
  intro i hi
  induction i with
  | zero =>
      rw [run_one, tapeSlice_zero, List.reverse_nil, List.nil_append]
      have hcell0 : cellAt s pos 0 = some (.cell s[0]? true (fun j => decide (pos j = 0))) := by
        simp [cellAt]
      have hcell0' : some (.cell s[0]? true (fun j =>
          (decide (pos j = 1) && (dirs j == .left)) || decide (pos j = 0))) =
          cellAt s (posL pos dirs) 0 := by
        simp only [cellAt, decide_true]
        congr 2; funext j; exact dir_moveL_zero (pos j) (dirs j)
      have hδ : M.simDelta (.moveL q' dirs (fun j => decide (pos j = 1) && (dirs j == .left)))
          (cellAt s pos 0) = (.enterMoveR q' dirs, cellAt s (posL pos dirs) 0, .left) := by
        rw [hcell0, ← hcell0']; rfl
      rw [M.compile_step_left_cons (by simp) (by simp) hδ]
      rw [← tapeSlice_cons (by omega)]
  | succ i ih =>
      rw [run_succ_left]
      have hsnoc := tapeSlice_snoc (s := s) (pos := pos) (a := 0) (b := i) (Nat.zero_le i)
      have hcons := tapeSlice_cons (s := s) (pos := posL pos dirs) (a := i + 1) (b := s.length + 1) (by omega)
      have hcell : cellAt s pos (i + 1) = some (.cell s[i + 1]? false (fun j => decide (pos j = i + 1))) := by
        simp [cellAt]
      have hcell' : some (.cell s[i + 1]? false (fun j =>
          (decide (pos j = i + 2) && (dirs j == .left)) ||
          (decide (pos j = i + 1) && !(dirs j == .left)))) =
          cellAt s (posL pos dirs) (i + 1) := by
        simp only [cellAt, Nat.succ_ne_zero, decide_false]
        congr 2; funext j; exact dir_moveL_succ (pos j) i (dirs j)
      have hδ : M.simDelta (.moveL q' dirs (fun j => decide (pos j = i + 2) && (dirs j == .left)))
          (cellAt s pos (i + 1)) =
          (.moveL q' dirs (fun j => decide (pos j = i + 1) && (dirs j == .left)),
           cellAt s (posL pos dirs) (i + 1), .left) := by
        rw [hcell, ← hcell']; rfl
      rw [hsnoc, List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons_append]
      rw [M.compile_step_left_cons (by simp) (by simp) hδ, ← hcons]
      exact ih (by omega)

private theorem sim_moveR [DecidableEq Sym] [Fintype Sym]
    (s : List Sym) (q' : M.Q) (pos : Fin k → ℕ) (dirs : Fin k → Dir)
    (hpos : ∀ j, pos j ≤ s.length) (hne0 : 0 < s.length) :
    ∀ (d i : ℕ) (hdi : i + d = s.length),
      M.compile.run (d + 1)
        { state := .moveR q' dirs (fun j => decide (0 < i ∧ posL pos dirs j + 1 = i) && (dirs j == .right))
          left := (tapeSlice s (posR s.length pos dirs) 0 i).reverse ++ [none]
          head := cellAt s (posL pos dirs) i
          right := tapeSlice s (posL pos dirs) (i + 1) (s.length + 1) } =
      { state := .rewind q'
        left := (tapeSlice s (posR s.length pos dirs) 0 (s.length - 1)).reverse ++ [none]
        head := cellAt s (posR s.length pos dirs) (s.length - 1)
        right := [cellAt s (posR s.length pos dirs) s.length] } := by
  intro d
  induction d with
  | zero =>
      intro i hdi
      have hi_eq : i = s.length := by omega
      subst hi_eq
      simp only [Nat.zero_add, tapeSlice_zero]
      rw [run_one]
      have hsnoc : tapeSlice s (posR s.length pos dirs) 0 s.length =
          tapeSlice s (posR s.length pos dirs) 0 (s.length - 1) ++
          [cellAt s (posR s.length pos dirs) (s.length - 1)] := by
        have := tapeSlice_snoc (s := s) (pos := posR s.length pos dirs) (a := 0) (b := s.length - 1) (by omega)
        rwa [show s.length - 1 + 1 = s.length by omega] at this
      have hne_s : s.length ≠ 0 := by omega
      have hcell : cellAt s (posL pos dirs) s.length =
          some (.cell none false (fun j => decide (posL pos dirs j = s.length))) := by
        simp [cellAt, List.getElem?_eq_none (le_refl s.length), hne_s]
      have hcell' : some (.cell none false (fun j =>
          (decide (0 < s.length ∧ posL pos dirs j + 1 = s.length) && (dirs j == .right)) ||
          decide (posL pos dirs j = s.length))) =
          cellAt s (posR s.length pos dirs) s.length := by
        simp only [cellAt, List.getElem?_eq_none (le_refl s.length), hne_s, decide_false]
        congr 2; funext j; exact dir_moveR_end s.length (pos j) hne0 (hpos j) (dirs j)
      have hδ : M.simDelta (.moveR q' dirs (fun j => decide (0 < s.length ∧ posL pos dirs j + 1 = s.length) && (dirs j == .right)))
          (cellAt s (posL pos dirs) s.length) =
          (.rewind q', cellAt s (posR s.length pos dirs) s.length, .left) := by
        rw [hcell, ← hcell']; rfl
      rw [hsnoc, List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons_append]
      rw [M.compile_step_left_cons (by simp) (by simp) hδ]
  | succ d ih =>
      intro i hdi
      have hilt : i < s.length := by omega
      rw [run_succ_left]
      have hcons := tapeSlice_cons (s := s) (pos := posL pos dirs) (a := i + 1) (b := s.length + 1) (by omega)
      have hsnoc := tapeSlice_snoc (s := s) (pos := posR s.length pos dirs) (a := 0) (b := i) (Nat.zero_le i)
      have hcell : cellAt s (posL pos dirs) i =
          some (.cell (some s[i]) (decide (i = 0)) (fun j => decide (posL pos dirs j = i))) := by
        simp [cellAt, List.getElem?_eq_getElem hilt]
      have hcell' : some (.cell (some s[i]) (decide (i = 0)) (fun j =>
          (decide (0 < i ∧ posL pos dirs j + 1 = i) && (dirs j == .right)) ||
          (decide (posL pos dirs j = i) && !(dirs j == .right)))) =
          cellAt s (posR s.length pos dirs) i := by
        simp only [cellAt, List.getElem?_eq_getElem hilt]
        congr 2; funext j; exact dir_moveR_mid s.length (pos j) i hilt (dirs j)
      have hcarry : (fun j => decide (posL pos dirs j = i) && (dirs j == .right)) =
          (fun j => decide (0 < i + 1 ∧ posL pos dirs j + 1 = i + 1) && (dirs j == .right)) := by
        funext j; simp
      have hδ : M.simDelta (.moveR q' dirs (fun j => decide (0 < i ∧ posL pos dirs j + 1 = i) && (dirs j == .right)))
          (cellAt s (posL pos dirs) i) =
          (.moveR q' dirs (fun j => decide (0 < i + 1 ∧ posL pos dirs j + 1 = i + 1) && (dirs j == .right)),
           cellAt s (posR s.length pos dirs) i, .right) := by
        rw [hcell, ← hcell', ← hcarry]; rfl
      rw [M.compile_step_right (by simp) (by simp) hδ, hcons, List.headD_cons, List.tail_cons]
      rw [show cellAt s (posR s.length pos dirs) i :: ((tapeSlice s (posR s.length pos dirs) 0 i).reverse ++ [none]) =
          (tapeSlice s (posR s.length pos dirs) 0 (i + 1)).reverse ++ [none] by
        rw [hsnoc, List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons_append]]
      exact ih (i + 1) (by omega)

/-- Exact step simulation: one non-halting `PointerMachine` step takes `stepCost s.length` TM steps. -/
private def stepCost (L : ℕ) : ℕ := if L = 0 then 2 else 4 * L + 4

private theorem sim_one_step [DecidableEq Sym] [Fintype Sym]
    (s : List Sym) (q : M.Q) (pos : Fin k → ℕ)
    (hpos : ∀ j, pos j ≤ s.length) (hnot : ¬ M.IsHalting q) :
    M.compile.run (stepCost s.length) (M.enterCfg s q pos) =
      M.enterCfg s (M.step s (q, pos)).1 (M.step s (q, pos)).2 := by
  have hqa : q ≠ M.qaccept := fun h => hnot (Or.inl h)
  have hqr : q ≠ M.qreject := fun h => hnot (Or.inr h)
  have hδ_enter : M.simDelta (.enterScan q) none =
      (.scanR q (fun _ => none) (fun _ => false) (fun _ _ => false), none, .right) := by
    simp [simDelta, hqa, hqr]
  have hstep_enter : M.compile.step (M.enterCfg s q pos) =
      { state := .scanR q (fun _ => none) (fun _ => false) (fun _ _ => false)
        left := (tapeSlice s pos 0 0).reverse ++ [none]
        head := cellAt s pos 0
        right := tapeSlice s pos 1 (s.length + 1) } := by
    have hcons := tapeSlice_cons (s := s) (pos := pos) (a := 0) (b := s.length + 1) (Nat.zero_lt_succ _)
    dsimp only [enterCfg]
    rw [M.compile_step_right (by simp) (by simp) hδ_enter, hcons,
        List.headD_cons, List.tail_cons, tapeSlice_zero, List.reverse_nil, List.nil_append]
  dsimp only [stepCost]
  by_cases hL0 : s.length = 0
  · simp only [hL0, ↓reduceIte]
    rw [run_succ_left, hstep_enter, run_one, tapeSlice_zero, List.reverse_nil, List.nil_append]
    have hcell0 : cellAt s pos 0 = some (.cell none true (fun j => decide (pos j = 0))) := by
      simp [cellAt, List.getElem?_eq_none (by omega : s.length ≤ 0)]
    have hts1 : tapeSlice s pos 1 (s.length + 1) = [] := by
      rw [hL0]; exact tapeSlice_zero s pos 1
    have hsy0 : (fun j => if decide (pos j = 0) then (none : Option Sym) else none) =
        fun j => s[pos j]? := by
      funext j
      have hj : pos j = 0 := by have := hpos j; omega
      simp [hj, List.getElem?_eq_none (by omega : s.length ≤ 0)]
    have hze0 : (fun j => false || (decide (pos j = 0) && true)) = fun j => decide (pos j = 0) := by
      funext j; simp
    have hsa0 : (fun j₁ j₂ => false || (decide (pos j₁ = 0) && decide (pos j₂ = 0))) =
        fun j₁ j₂ => decide (pos j₁ = pos j₂) := by
      funext j₁ j₂
      have h1 : pos j₁ = 0 := by have := hpos j₁; omega
      have h2 : pos j₂ = 0 := by have := hpos j₂; omega
      simp [h1, h2]
    set res := M.δ q (fun j => s[pos j]?) (fun j => decide (pos j = 0)) (fun i j => decide (pos i = pos j))
    have hδ0 : M.simDelta (.scanR q (fun _ => none) (fun _ => false) (fun _ _ => false))
        (cellAt s pos 0) = (.enterScan res.1, cellAt s pos 0, .left) := by
      rw [hcell0]
      dsimp only [simDelta]
      rw [hsy0, hze0, hsa0]
      simp [res]
    rw [hts1, M.compile_step_left_cons (by simp) (by simp) hδ0]
    have hpos_eq : (fun j => (res.2 j).apply s.length (pos j)) = pos := by
      funext j
      have hj : pos j = 0 := by have := hpos j; omega
      cases res.2 j <;> simp [Dir.apply, hL0, hj]
    have hstep_eq : M.step s (q, pos) = (res.1, pos) := by
      simp [step, hnot, res, hpos_eq]
    rw [hstep_eq, enterCfg]
    have hcons0 : tapeSlice s pos 0 (s.length + 1) = [cellAt s pos 0] := by
      rw [tapeSlice_cons (Nat.zero_lt_succ _), hts1]
    rw [hcons0]
  · simp only [hL0, ↓reduceIte]
    have hLpos : 0 < s.length := Nat.pos_of_ne_zero hL0
    set syms0 : Fin k → Option Sym := fun j => if pos j < s.length then s[pos j]? else none
    set zeros0 : Fin k → Bool := fun j => decide (pos j = 0 ∧ pos j < s.length)
    set sames0 : Fin k → Fin k → Bool := fun j₁ j₂ => decide (pos j₁ = pos j₂ ∧ pos j₁ < s.length)
    have hsy_final : (fun j => if decide (pos j = s.length) then (none : Option Sym) else syms0 j) =
        fun j => s[pos j]? := by
      funext j; dsimp only [syms0]
      by_cases heq : pos j = s.length
      · simp [heq]
      · have hlt : pos j < s.length := lt_of_le_of_ne (hpos j) heq
        simp [heq, hlt]
    have hze_final : (fun j => zeros0 j || (decide (pos j = s.length) && false)) =
        fun j => decide (pos j = 0) := by
      funext j; dsimp only [zeros0]
      by_cases hp : pos j = 0
      · simp [hp, hLpos]
      · simp [hp]
    have hsa_final : (fun j₁ j₂ => sames0 j₁ j₂ || (decide (pos j₁ = s.length) && decide (pos j₂ = s.length))) =
        fun j₁ j₂ => decide (pos j₁ = pos j₂) := by
      funext j₁ j₂; dsimp only [sames0]
      have h1 := hpos j₁; have h2 := hpos j₂
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      omega
    set res := M.δ q (fun j => s[pos j]?) (fun j => decide (pos j = 0)) (fun i j => decide (pos i = pos j))
    set q' := res.1
    set dirs := res.2
    have hstep_eq : M.step s (q, pos) = (q', posR s.length pos dirs) := by
      unfold step posR
      rw [if_neg hnot]
    rw [hstep_eq]
    have h1 : M.compile.run (1 + s.length) (M.enterCfg s q pos) =
        { state := .scanR q syms0 zeros0 sames0
          left := (tapeSlice s pos 0 s.length).reverse ++ [none]
          head := cellAt s pos s.length
          right := [] } := by
      rw [run_add, run_one, hstep_enter]
      exact M.sim_scanR s q pos hpos s.length 0 (Nat.zero_add _)
        (fun _ => none) (fun _ => false) (fun _ _ => false)
        (fun _ hj => absurd hj (Nat.not_lt_zero _))
        (fun _ => by simp)
        (fun _ _ => by simp)
    have hsnoc_L : tapeSlice s pos 0 s.length =
        tapeSlice s pos 0 (s.length - 1) ++ [cellAt s pos (s.length - 1)] := by
      have := tapeSlice_snoc (s := s) (pos := pos) (a := 0) (b := s.length - 1) (by omega)
      rwa [show s.length - 1 + 1 = s.length by omega] at this
    have hcell_L : cellAt s pos s.length =
        some (.cell none false (fun j => decide (pos j = s.length))) := by
      simp [cellAt, hL0]
    have hcell_L' : some (.cell none false (fun j => decide (pos j = s.length) && !(dirs j == .left))) =
        cellAt s (posL pos dirs) s.length := by
      simp only [cellAt, List.getElem?_eq_none (le_refl s.length), hL0, decide_false]
      congr 2; funext j; exact dir_turnL_end s.length (pos j) hLpos (hpos j) (dirs j)
    have hδ_turn : M.simDelta (.scanR q syms0 zeros0 sames0) (cellAt s pos s.length) =
        (.moveL q' dirs (fun j => decide (pos j = (s.length - 1) + 1) && (dirs j == .left)),
         cellAt s (posL pos dirs) s.length, .left) := by
      rw [hcell_L]
      dsimp only [simDelta]
      rw [hsy_final, hze_final, hsa_final]
      simp only [Bool.false_eq_true, ↓reduceIte, show s.length - 1 + 1 = s.length by omega, q', dirs, res]
      rw [hcell_L']
    have h2 : M.compile.run (1 + (s.length - 1 + 1))
        { state := .scanR q syms0 zeros0 sames0
          left := (tapeSlice s pos 0 s.length).reverse ++ [none]
          head := cellAt s pos s.length
          right := [] } =
        { state := .enterMoveR q' dirs
          left := []
          head := none
          right := tapeSlice s (posL pos dirs) 0 (s.length + 1) } := by
      rw [run_add, run_one, hsnoc_L, List.reverse_append, List.reverse_singleton,
          List.singleton_append, List.cons_append]
      rw [M.compile_step_left_cons (by simp) (by simp) hδ_turn]
      have hts_L : [cellAt s (posL pos dirs) s.length] =
          tapeSlice s (posL pos dirs) ((s.length - 1) + 1) (s.length + 1) := by
        rw [show s.length - 1 + 1 = s.length by omega, tapeSlice_cons (Nat.lt_succ_self _), tapeSlice_zero]
      rw [hts_L]
      exact M.sim_moveL s q' pos dirs hpos hLpos (s.length - 1) (by omega)
    have h3 : M.compile.run (1 + (s.length + 1))
        { state := .enterMoveR q' dirs
          left := []
          head := none
          right := tapeSlice s (posL pos dirs) 0 (s.length + 1) } =
        { state := .rewind q'
          left := (tapeSlice s (posR s.length pos dirs) 0 (s.length - 1)).reverse ++ [none]
          head := cellAt s (posR s.length pos dirs) (s.length - 1)
          right := [cellAt s (posR s.length pos dirs) s.length] } := by
      rw [run_add, run_one]
      have hcons0 := tapeSlice_cons (s := s) (pos := posL pos dirs) (a := 0) (b := s.length + 1) (Nat.zero_lt_succ _)
      have hcarry0 : (fun _ : Fin k => false) =
          (fun j => decide (0 < 0 ∧ posL pos dirs j + 1 = 0) && (dirs j == .right)) := by
        funext j; simp
      have hδ_emr : M.simDelta (.enterMoveR q' dirs) none =
          (.moveR q' dirs (fun j => decide (0 < 0 ∧ posL pos dirs j + 1 = 0) && (dirs j == .right)), none, .right) := by
        rw [← hcarry0]; rfl
      rw [M.compile_step_right (by simp) (by simp) hδ_emr, hcons0, List.headD_cons, List.tail_cons]
      rw [show [none] = (tapeSlice s (posR s.length pos dirs) 0 0).reverse ++ [none] by
        simp [tapeSlice_zero]]
      exact M.sim_moveR s q' pos dirs hpos hLpos s.length 0 (Nat.zero_add _)
    have h4 : M.compile.run (s.length - 1 + 1)
        { state := .rewind q'
          left := (tapeSlice s (posR s.length pos dirs) 0 (s.length - 1)).reverse ++ [none]
          head := cellAt s (posR s.length pos dirs) (s.length - 1)
          right := [cellAt s (posR s.length pos dirs) s.length] } =
        M.enterCfg s q' (posR s.length pos dirs) := by
      have hts_end : [cellAt s (posR s.length pos dirs) s.length] =
          tapeSlice s (posR s.length pos dirs) ((s.length - 1) + 1) (s.length + 1) := by
        rw [show s.length - 1 + 1 = s.length by omega, tapeSlice_cons (Nat.lt_succ_self _), tapeSlice_zero]
      rw [hts_end]
      exact M.sim_rewind_gen s (posR s.length pos dirs) q' (.rewind q') [none] (Or.inr rfl) (by simp)
        (fun sym isLeft heads => by cases isLeft <;> rfl) (s.length - 1) (by omega)
    let n1 := 1 + s.length
    let n2 := 1 + (s.length - 1 + 1)
    let n3 := 1 + (s.length + 1)
    let n4 := s.length - 1 + 1
    rw [show 4 * s.length + 4 = ((n1 + n2) + n3) + n4 by omega]
    rw [run_add M.compile ((n1 + n2) + n3) n4, run_add M.compile (n1 + n2) n3, run_add M.compile n1 n2]
    dsimp only [n1, n2, n3, n4]
    rw [h1, h2, h3, h4]

private theorem sim_halting_enter [DecidableEq Sym] [Fintype Sym]
    (s : List Sym) (q : M.Q) (pos : Fin k → ℕ) (hq : M.IsHalting q) :
    M.compile.IsHalting (M.compile.run 1 (M.enterCfg s q pos)) ∧
    ((M.compile.run 1 (M.enterCfg s q pos)).state = .qaccept ↔ q = M.qaccept) := by
  rw [run_one]
  rcases hq with rfl | rfl
  · have hδ : M.simDelta (.enterScan M.qaccept) none = (.qaccept, none, .right) := by
      simp [simDelta]
    dsimp only [enterCfg]
    rw [M.compile_step_right (by simp) (by simp) hδ]
    exact ⟨Or.inl rfl, ⟨fun _ => rfl, fun _ => rfl⟩⟩
  · have hδ : M.simDelta (.enterScan M.qreject) none = (.qreject, none, .right) := by
      simp [simDelta, M.accept_ne_reject.symm]
    dsimp only [enterCfg]
    rw [M.compile_step_right (by simp) (by simp) hδ]
    refine ⟨Or.inr rfl, ?_⟩
    constructor
    · intro h; cases h
    · intro h; exact False.elim (M.accept_ne_reject h.symm)

private theorem sim_run [DecidableEq Sym] [Fintype Sym] (s : List Sym) :
    ∀ n : ℕ,
      (¬ M.IsHalting (M.run s n).1 →
        M.compile.run (n * stepCost s.length) (M.enterCfg s M.q₀ (fun _ => 0)) =
          M.enterCfg s (M.run s n).1 (M.run s n).2) ∧
      (M.IsHalting (M.run s n).1 →
        ∃ t ≤ n * stepCost s.length + 1,
          M.compile.IsHalting (M.compile.run t (M.enterCfg s M.q₀ (fun _ => 0))) ∧
          ((M.compile.run t (M.enterCfg s M.q₀ (fun _ => 0))).state = .qaccept ↔
            (M.run s n).1 = M.qaccept)) := by
  intro n
  induction n with
  | zero =>
      constructor
      · intro _
        simp only [Nat.zero_mul, TM.run, Function.iterate_zero, id_eq, run, init]
      · intro h0
        obtain ⟨hhalt, hacc⟩ := M.sim_halting_enter s M.q₀ (fun _ => 0) h0
        exact ⟨1, by omega, hhalt, hacc⟩
  | succ n ih =>
      by_cases hn : M.IsHalting (M.run s n).1
      · have hsame : M.run s (n + 1) = M.run s n := by
          rw [run_succ]; simp [step, hn]
        rw [hsame]
        constructor
        · intro hnot; exact absurd hn hnot
        · intro _
          obtain ⟨t, ht, hhalt, hacc⟩ := ih.2 hn
          have hmul : n * stepCost s.length ≤ (n + 1) * stepCost s.length :=
            Nat.mul_le_mul_right _ (Nat.le_succ n)
          exact ⟨t, by omega, hhalt, hacc⟩
      · have hcfg := ih.1 hn
        have hstep := M.sim_one_step s (M.run s n).1 (M.run s n).2 (M.run_pos_le s n) hn
        have hrun_succ : M.compile.run ((n + 1) * stepCost s.length) (M.enterCfg s M.q₀ (fun _ => 0)) =
            M.enterCfg s (M.run s (n + 1)).1 (M.run s (n + 1)).2 := by
          rw [Nat.add_mul, Nat.one_mul, run_add, hcfg, hstep, run_succ]
        constructor
        · intro _; exact hrun_succ
        · intro hhalt_next
          obtain ⟨hh, hacc⟩ := M.sim_halting_enter s (M.run s (n + 1)).1 (M.run s (n + 1)).2 hhalt_next
          refine ⟨(n + 1) * stepCost s.length + 1, le_refl _, ?_, ?_⟩
          · rw [run_add, hrun_succ]; exact hh
          · rw [run_add, hrun_succ]; exact hacc

private theorem poly_bound_helper (d : ℕ) :
    ∃ K : ℕ, ∀ L : ℕ, (2 * L + 1) + ((L ^ d + d) * stepCost L + 1) ≤ L ^ K + K := by
  refine ⟨8 * d + 12, fun L => ?_⟩
  have hsc : stepCost L ≤ 4 * L + 4 := by
    dsimp only [stepCost]; split_ifs <;> omega
  by_cases hL : L ≤ 1
  · interval_cases L
    · simp only [stepCost, ↓reduceIte]
      have h0 : 0 ^ d ≤ 1 := by cases d <;> simp
      have h0K : 0 ^ (8 * d + 12) = 0 := Nat.zero_pow (by omega)
      omega
    · simp only [one_pow, stepCost, Nat.one_ne_zero, ↓reduceIte]
      omega
  · have hL2 : 2 ≤ L := by omega
    have hLsq : 4 ≤ L * L := by nlinarith
    have h4L : 4 * L + 4 ≤ L ^ 4 := by
      have : L ^ 4 = (L * L) * (L * L) := by ring
      nlinarith
    have h2L : 2 * L + 2 ≤ L ^ 3 := by
      have : L ^ 3 = L * (L * L) := by ring
      nlinarith
    have hdL : d ≤ L ^ d := by
      have h2d : d ≤ 2 ^ d := Nat.le_of_lt Nat.lt_two_pow_self
      exact le_trans h2d (Nat.pow_le_pow_left hL2 d)
    have hsum_d : L ^ d + d ≤ L ^ (d + 1) := by
      rw [pow_succ]; nlinarith
    have hprod : (L ^ d + d) * stepCost L ≤ L ^ (d + 5) := by
      calc (L ^ d + d) * stepCost L
          ≤ L ^ (d + 1) * L ^ 4 := Nat.mul_le_mul hsum_d (le_trans hsc h4L)
        _ = L ^ (d + 5) := by rw [← pow_add]
    have h3le : L ^ 3 ≤ L ^ (d + 5) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2mul : 2 * L ^ (d + 5) ≤ L ^ (d + 6) := by
      calc 2 * L ^ (d + 5) ≤ L * L ^ (d + 5) := Nat.mul_le_mul_right _ hL2
        _ = L ^ (d + 6) := by ring
    have h6le : L ^ (d + 6) ≤ L ^ (8 * d + 12) := Nat.pow_le_pow_right (by omega) (by omega)
    omega

/-- Any language decided by a polynomial-time `k`-head `PointerMachine` belongs to `CookPvsNP.P`. -/
theorem inP_of_pointerMachine [DecidableEq Sym] [Fintype Sym]
    (L : Lang Sym) (d : ℕ)
    (hhalts : ∀ s : List Sym, M.HaltsWithin (s.length ^ d + d) s)
    (hdec : ∀ s : List Sym, s ∈ L ↔ M.Accepts s) :
    L ∈ CookPvsNP.P Sym := by
  obtain ⟨K, hK⟩ := poly_bound_helper d
  let ι : Sym ↪ TapeSym Sym k := ⟨TapeSym.raw, fun _ _ h => TapeSym.raw.inj h⟩
  refine ⟨TapeSym Sym k, inferInstance, ι, M.compile, K, ?_, ?_⟩
  · intro s
    have hmap : s.map ι = s.map TapeSym.raw := rfl
    rw [hmap]
    have hpm := hhalts s
    obtain ⟨t, ht, hhalt_t, _⟩ := (M.sim_run s (s.length ^ d + d)).2 hpm
    have htot : (2 * s.length + 1) + t ≤ s.length ^ K + K :=
      le_trans (Nat.add_le_add_left ht _) (hK s.length)
    have hcfg_t : M.compile.run ((2 * s.length + 1) + t) (M.compile.init (s.map TapeSym.raw)) =
        M.compile.run t (M.enterCfg s M.q₀ (fun _ => 0)) := by
      rw [run_add, M.sim_init s]
    have hrem : s.length ^ K + K = ((2 * s.length + 1) + t) + (s.length ^ K + K - ((2 * s.length + 1) + t)) := by
      omega
    show M.compile.IsHalting (M.compile.run (s.length ^ K + K) (M.compile.init (s.map TapeSym.raw)))
    rw [hrem, run_add, hcfg_t, run_halting M.compile hhalt_t]
    exact hhalt_t
  · intro s
    have hmap : s.map ι = s.map TapeSym.raw := rfl
    rw [hmap, hdec s]
    have hpm := hhalts s
    obtain ⟨t, _, hhalt_t, hacc_t⟩ := (M.sim_run s (s.length ^ d + d)).2 hpm
    have hcfg_t : M.compile.run ((2 * s.length + 1) + t) (M.compile.init (s.map TapeSym.raw)) =
        M.compile.run t (M.enterCfg s M.q₀ (fun _ => 0)) := by
      rw [run_add, M.sim_init s]
    have hpm_fix : ∀ n₀, M.IsHalting (M.run s n₀).1 → ∀ m, M.run s (n₀ + m) = M.run s n₀ := by
      intro n₀ hh m
      induction m with
      | zero => rfl
      | succ m ih =>
          rw [← Nat.add_assoc, run_succ, ih]; simp [step, hh]
    constructor
    · rintro ⟨n, hn⟩
      have hsame_acc : (M.run s (s.length ^ d + d)).1 = M.qaccept := by
        by_cases hle : n ≤ s.length ^ d + d
        · have h1 := hpm_fix n (Or.inl hn) (s.length ^ d + d - n)
          rw [show n + (s.length ^ d + d - n) = s.length ^ d + d by omega] at h1
          rw [h1, hn]
        · have h1 := hpm_fix (s.length ^ d + d) hpm (n - (s.length ^ d + d))
          rw [show s.length ^ d + d + (n - (s.length ^ d + d)) = n by omega] at h1
          rw [← h1, hn]
      refine ⟨(2 * s.length + 1) + t, ?_⟩
      rw [hcfg_t]
      exact hacc_t.mpr hsame_acc
    · rintro ⟨m, hm⟩
      have htm_acc : (M.compile.run t (M.enterCfg s M.q₀ (fun _ => 0))).state = .qaccept := by
        by_cases hle : (2 * s.length + 1) + t ≤ m
        · have h1 : M.compile.run m (M.compile.init (s.map TapeSym.raw)) =
              M.compile.run t (M.enterCfg s M.q₀ (fun _ => 0)) := by
            rw [show m = ((2 * s.length + 1) + t) + (m - ((2 * s.length + 1) + t)) by omega,
                run_add, hcfg_t, run_halting M.compile hhalt_t]
          rw [← h1]; exact hm
        · have h1 : M.compile.run ((2 * s.length + 1) + t) (M.compile.init (s.map TapeSym.raw)) =
              M.compile.run m (M.compile.init (s.map TapeSym.raw)) := by
            rw [show (2 * s.length + 1) + t = m + (((2 * s.length + 1) + t) - m) by omega,
                run_add, run_halting M.compile (Or.inl hm)]
          rw [← hcfg_t, h1]; exact hm
      exact ⟨s.length ^ d + d, hacc_t.mp htm_acc⟩

end PointerMachine

/-! ### Boolean combinators for `PointerMachine` (`compl`, `and`, `or`) -/

section Combinators

variable {Sym : Type}

def PointerMachine.compl {k : ℕ} (M : PointerMachine Sym k) : PointerMachine Sym k where
  Q := M.Q
  finQ := M.finQ
  decQ := M.decQ
  q₀ := M.q₀
  qaccept := M.qreject
  qreject := M.qaccept
  accept_ne_reject := M.accept_ne_reject.symm
  δ := M.δ

theorem PointerMachine.compl_isHalting {k : ℕ} (M : PointerMachine Sym k) (q : M.Q) :
    M.compl.IsHalting q ↔ M.IsHalting q := by
  simp only [PointerMachine.IsHalting, PointerMachine.compl]; tauto

theorem PointerMachine.compl_step {k : ℕ} (M : PointerMachine Sym k) (s : List Sym)
    (cfg : M.Q × (Fin k → ℕ)) : M.compl.step s cfg = M.step s cfg := by
  simp only [PointerMachine.step, M.compl_isHalting]
  rfl

theorem PointerMachine.compl_run {k : ℕ} (M : PointerMachine Sym k) (s : List Sym) (n : ℕ) :
    M.compl.run s n = M.run s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [PointerMachine.run_succ, PointerMachine.run_succ, ih]
    exact M.compl_step s (M.run s n)

theorem PointerMachine.compl_haltsWithin {k : ℕ} (M : PointerMachine Sym k) {T : ℕ} {s : List Sym}
    (h : M.HaltsWithin T s) : M.compl.HaltsWithin T s := by
  rw [PointerMachine.HaltsWithin, M.compl_run, M.compl_isHalting]; exact h

theorem PointerMachine.compl_accepts_iff {k : ℕ} (M : PointerMachine Sym k) {T : ℕ} {s : List Sym}
    (h : M.HaltsWithin T s) : M.compl.Accepts s ↔ ¬ M.Accepts s := by
  have hfix : ∀ n₀, M.IsHalting (M.run s n₀).1 → ∀ m, M.run s (n₀ + m) = M.run s n₀ := by
    intro n₀ hh m
    induction m with
    | zero => rfl
    | succ m ih => rw [← Nat.add_assoc, PointerMachine.run_succ, ih]; simp [PointerMachine.step, hh]
  have hat : ∀ n, M.IsHalting (M.run s n).1 → (M.run s n).1 = (M.run s T).1 := by
    intro n hn
    by_cases hle : n ≤ T
    · have := hfix n hn (T - n); rw [show n + (T - n) = T by omega] at this; rw [this]
    · have := hfix T h (n - T); rw [show T + (n - T) = n by omega] at this; rw [this]
  constructor
  · rintro ⟨n₁, h₁⟩ ⟨n₂, h₂⟩
    rw [M.compl_run] at h₁
    have e1 := hat n₁ (Or.inr h₁)
    have e2 := hat n₂ (Or.inl h₂)
    exact M.accept_ne_reject ((e2.symm.trans h₂).symm.trans (e1.symm.trans h₁))
  · intro hnot
    rcases h with hacc | hrej
    · exact (hnot ⟨T, hacc⟩).elim
    · exact ⟨T, by rw [M.compl_run]; exact hrej⟩

def PointerMachine.and {k₁ k₂ : ℕ} (M₁ : PointerMachine Sym k₁) (M₂ : PointerMachine Sym k₂) :
    PointerMachine Sym (k₁ + k₂) where
  Q := M₁.Q ⊕ M₂.Q
  finQ := inferInstance
  decQ := inferInstance
  q₀ := .inl M₁.q₀
  qaccept := .inr M₂.qaccept
  qreject := .inr M₂.qreject
  accept_ne_reject := fun h => M₂.accept_ne_reject (Sum.inr.inj h)
  δ := fun q syms zeros sames =>
    match q with
    | .inl q₁ =>
        if q₁ = M₁.qaccept then (.inr M₂.q₀, fun _ => .stay)
        else if q₁ = M₁.qreject then (.inr M₂.qreject, fun _ => .stay)
        else
          let r := M₁.δ q₁
            (fun i => syms (Fin.castAdd k₂ i))
            (fun i => zeros (Fin.castAdd k₂ i))
            (fun i j => sames (Fin.castAdd k₂ i) (Fin.castAdd k₂ j))
          (.inl r.1, fun j => if h : j.val < k₁ then r.2 ⟨j.val, h⟩ else .stay)
    | .inr q₂ =>
        let r := M₂.δ q₂
          (fun i => syms (Fin.natAdd k₁ i))
          (fun i => zeros (Fin.natAdd k₁ i))
          (fun i j => sames (Fin.natAdd k₁ i) (Fin.natAdd k₁ j))
        (.inr r.1, fun j => if h : j.val < k₁ then .stay else r.2 ⟨j.val - k₁, by omega⟩)

private def splitPos {k₁ k₂ : ℕ} (p₁ : Fin k₁ → ℕ) (p₂ : Fin k₂ → ℕ) : Fin (k₁ + k₂) → ℕ :=
  fun j => if h : j.val < k₁ then p₁ ⟨j.val, h⟩ else p₂ ⟨j.val - k₁, by omega⟩

private theorem splitPos_castAdd {k₁ k₂ : ℕ} (p₁ : Fin k₁ → ℕ) (p₂ : Fin k₂ → ℕ) (i : Fin k₁) :
    splitPos p₁ p₂ (Fin.castAdd k₂ i) = p₁ i := by
  simp [splitPos, i.isLt]

private theorem splitPos_natAdd {k₁ k₂ : ℕ} (p₁ : Fin k₁ → ℕ) (p₂ : Fin k₂ → ℕ) (i : Fin k₂) :
    splitPos p₁ p₂ (Fin.natAdd k₁ i) = p₂ i := by
  simp [splitPos]

theorem PointerMachine.and_run_phase1 {k₁ k₂ : ℕ}
    (M₁ : PointerMachine Sym k₁) (M₂ : PointerMachine Sym k₂) (s : List Sym) :
    ∀ n, (∀ m < n, ¬ M₁.IsHalting (M₁.run s m).1) →
      (M₁.and M₂).run s n = (.inl (M₁.run s n).1, splitPos (M₁.run s n).2 (fun _ => 0)) := by
  intro n
  induction n with
  | zero =>
    intro _
    simp only [PointerMachine.run, Function.iterate_zero, id_eq, PointerMachine.init, PointerMachine.and]
    congr 1; funext j; simp [splitPos]
  | succ n ih =>
    intro hnh
    have hnh' : ∀ m < n, ¬ M₁.IsHalting (M₁.run s m).1 := fun m hm => hnh m (Nat.lt_succ_of_lt hm)
    have hcur : ¬ M₁.IsHalting (M₁.run s n).1 := hnh n (Nat.lt_succ_self n)
    have hne1 : (M₁.run s n).1 ≠ M₁.qaccept := fun h => hcur (Or.inl h)
    have hne2 : (M₁.run s n).1 ≠ M₁.qreject := fun h => hcur (Or.inr h)
    rw [PointerMachine.run_succ, ih hnh']
    have hnotH : ¬ (M₁.and M₂).IsHalting (.inl (M₁.run s n).1) := by
      simp [PointerMachine.IsHalting, PointerMachine.and]
    rw [PointerMachine.run_succ]
    simp only [PointerMachine.step, hnotH, ↓reduceIte, hcur]
    dsimp only [PointerMachine.and]
    simp only [hne1, hne2, ↓reduceIte, splitPos_castAdd]
    congr 1
    funext j
    by_cases hj : j.val < k₁
    · simp [splitPos, hj]
    · simp [splitPos, hj, Dir.apply]

theorem PointerMachine.and_run_phase2 {k₁ k₂ : ℕ}
    (M₁ : PointerMachine Sym k₁) (M₂ : PointerMachine Sym k₂) (s : List Sym)
    (p₁ : Fin k₁ → ℕ) :
    ∀ n, ((M₁.and M₂).step s)^[n] (.inr M₂.q₀, splitPos p₁ (fun _ => 0)) =
      (.inr (M₂.run s n).1, splitPos p₁ (M₂.run s n).2) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, PointerMachine.run_succ]
    simp only [PointerMachine.step]
    by_cases h : M₂.IsHalting (M₂.run s n).1
    · have h' : (M₁.and M₂).IsHalting (.inr (M₂.run s n).1) := by
        rcases h with h | h <;> [exact Or.inl (congrArg Sum.inr h); exact Or.inr (congrArg Sum.inr h)]
      simp [h, h']
    · have h' : ¬ (M₁.and M₂).IsHalting (.inr (M₂.run s n).1) := by
        rintro (h1 | h1) <;> [exact h (Or.inl (Sum.inr.inj h1)); exact h (Or.inr (Sum.inr.inj h1))]
      simp only [h, h', ↓reduceIte]
      dsimp only [PointerMachine.and]
      simp only [splitPos_natAdd]
      congr 1
      funext j
      by_cases hj : j.val < k₁
      · simp [splitPos, hj, Dir.apply]
      · simp [splitPos, hj]

theorem PointerMachine.and_spec {k₁ k₂ : ℕ}
    (M₁ : PointerMachine Sym k₁) (M₂ : PointerMachine Sym k₂) (s : List Sym)
    {T₁ T₂ : ℕ} (h₁ : M₁.HaltsWithin T₁ s) (h₂ : M₂.HaltsWithin T₂ s) :
    (M₁.and M₂).HaltsWithin (T₁ + 1 + T₂) s ∧
    ((M₁.and M₂).Accepts s ↔ M₁.Accepts s ∧ M₂.Accepts s) := by
  classical
  have hex : ∃ n, M₁.IsHalting (M₁.run s n).1 := ⟨T₁, h₁⟩
  let t₁ := Nat.find hex
  have ht₁_halt : M₁.IsHalting (M₁.run s t₁).1 := Nat.find_spec hex
  have ht₁_le : t₁ ≤ T₁ := Nat.find_min' hex h₁
  have ht₁_min : ∀ m < t₁, ¬ M₁.IsHalting (M₁.run s m).1 := fun m hm => Nat.find_min hex hm
  have hph1 := M₁.and_run_phase1 M₂ s t₁ ht₁_min
  have hfix : ∀ {k} (M : PointerMachine Sym k) n₀, M.IsHalting (M.run s n₀).1 →
      ∀ m, M.run s (n₀ + m) = M.run s n₀ := by
    intro k M n₀ hh m
    induction m with
    | zero => rfl
    | succ m ih => rw [← Nat.add_assoc, PointerMachine.run_succ, ih]; simp [PointerMachine.step, hh]
  have hrun_split : ∀ a b, (M₁.and M₂).run s (a + b) =
      ((M₁.and M₂).step s)^[b] ((M₁.and M₂).run s a) := by
    intro a b
    unfold PointerMachine.run
    rw [Nat.add_comm a b, Function.iterate_add_apply]
  rcases ht₁_halt with hacc1 | hrej1
  · have hstep1 : (M₁.and M₂).run s (t₁ + 1) = (.inr M₂.q₀, splitPos (M₁.run s t₁).2 (fun _ => 0)) := by
      rw [PointerMachine.run_succ, hph1]
      have hnotH : ¬ (M₁.and M₂).IsHalting (.inl (M₁.run s t₁).1) := by
        simp [PointerMachine.IsHalting, PointerMachine.and]
      simp only [PointerMachine.step, hnotH, ↓reduceIte]
      dsimp only [PointerMachine.and]
      simp only [hacc1, ↓reduceIte, Dir.apply]
    have hat : (M₁.and M₂).run s (t₁ + 1 + T₂) =
        (.inr (M₂.run s T₂).1, splitPos (M₁.run s t₁).2 (M₂.run s T₂).2) := by
      rw [hrun_split, hstep1, M₁.and_run_phase2 M₂ s (M₁.run s t₁).2 T₂]
    have hhalt_at : (M₁.and M₂).IsHalting ((M₁.and M₂).run s (t₁ + 1 + T₂)).1 := by
      rw [hat]
      rcases h₂ with h2a | h2r <;> [exact Or.inl (congrArg Sum.inr h2a); exact Or.inr (congrArg Sum.inr h2r)]
    have hhw : (M₁.and M₂).HaltsWithin (T₁ + 1 + T₂) s := by
      have hrem : T₁ + 1 + T₂ = (t₁ + 1 + T₂) + (T₁ - t₁) := by omega
      rw [PointerMachine.HaltsWithin, hrem, hfix (M₁.and M₂) (t₁ + 1 + T₂) hhalt_at (T₁ - t₁)]
      exact hhalt_at
    refine ⟨hhw, ?_⟩
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨⟨t₁, hacc1⟩, ?_⟩
      have hsame : ((M₁.and M₂).run s (t₁ + 1 + T₂)).1 = (M₁.and M₂).qaccept := by
        by_cases hle : n ≤ t₁ + 1 + T₂
        · have := hfix (M₁.and M₂) n (Or.inl hn) (t₁ + 1 + T₂ - n)
          rw [show n + (t₁ + 1 + T₂ - n) = t₁ + 1 + T₂ by omega] at this
          rw [this, hn]
        · have := hfix (M₁.and M₂) (t₁ + 1 + T₂) hhalt_at (n - (t₁ + 1 + T₂))
          rw [show t₁ + 1 + T₂ + (n - (t₁ + 1 + T₂)) = n by omega] at this
          rw [← this, hn]
      rw [hat] at hsame
      exact ⟨T₂, Sum.inr.inj hsame⟩
    · rintro ⟨_, ⟨n₂, hn₂⟩⟩
      refine ⟨t₁ + 1 + n₂, ?_⟩
      rw [hrun_split, hstep1, M₁.and_run_phase2 M₂ s (M₁.run s t₁).2 n₂]
      exact congrArg Sum.inr hn₂
  · have hstep1 : (M₁.and M₂).run s (t₁ + 1) = (.inr M₂.qreject, splitPos (M₁.run s t₁).2 (fun _ => 0)) := by
      rw [PointerMachine.run_succ, hph1]
      have hnotH : ¬ (M₁.and M₂).IsHalting (.inl (M₁.run s t₁).1) := by
        simp [PointerMachine.IsHalting, PointerMachine.and]
      simp only [PointerMachine.step, hnotH, ↓reduceIte]
      dsimp only [PointerMachine.and]
      have hne : M₁.qreject ≠ M₁.qaccept := M₁.accept_ne_reject.symm
      simp only [hrej1, hne, ↓reduceIte, Dir.apply]
    have hhalt_at : (M₁.and M₂).IsHalting ((M₁.and M₂).run s (t₁ + 1)).1 := by
      rw [hstep1]; exact Or.inr rfl
    have hhw : (M₁.and M₂).HaltsWithin (T₁ + 1 + T₂) s := by
      have hrem : T₁ + 1 + T₂ = (t₁ + 1) + (T₁ - t₁ + T₂) := by omega
      rw [PointerMachine.HaltsWithin, hrem, hfix (M₁.and M₂) (t₁ + 1) hhalt_at (T₁ - t₁ + T₂)]
      exact hhalt_at
    refine ⟨hhw, ?_⟩
    constructor
    · rintro ⟨n, hn⟩
      exfalso
      have hsame : ((M₁.and M₂).run s (t₁ + 1)).1 = (M₁.and M₂).qaccept := by
        by_cases hle : n ≤ t₁ + 1
        · have := hfix (M₁.and M₂) n (Or.inl hn) (t₁ + 1 - n)
          rw [show n + (t₁ + 1 - n) = t₁ + 1 by omega] at this; rw [this, hn]
        · have := hfix (M₁.and M₂) (t₁ + 1) hhalt_at (n - (t₁ + 1))
          rw [show t₁ + 1 + (n - (t₁ + 1)) = n by omega] at this; rw [← this, hn]
      rw [hstep1] at hsame
      exact M₂.accept_ne_reject (Sum.inr.inj hsame).symm
    · rintro ⟨⟨n₁, hn₁⟩, _⟩
      exfalso
      have hsame : (M₁.run s t₁).1 = M₁.qaccept := by
        by_cases hle : n₁ ≤ t₁
        · have := hfix M₁ n₁ (Or.inl hn₁) (t₁ - n₁)
          rw [show n₁ + (t₁ - n₁) = t₁ by omega] at this; rw [this, hn₁]
        · have := hfix M₁ t₁ (Or.inr hrej1) (n₁ - t₁)
          rw [show t₁ + (n₁ - t₁) = n₁ by omega] at this; rw [← this, hn₁]
      exact M₁.accept_ne_reject (hsame.symm.trans hrej1)

def PointerMachine.or {k₁ k₂ : ℕ} (M₁ : PointerMachine Sym k₁) (M₂ : PointerMachine Sym k₂) :
    PointerMachine Sym (k₁ + k₂) :=
  (M₁.compl.and M₂.compl).compl

theorem PointerMachine.or_spec {k₁ k₂ : ℕ}
    (M₁ : PointerMachine Sym k₁) (M₂ : PointerMachine Sym k₂) (s : List Sym)
    {T₁ T₂ : ℕ} (h₁ : M₁.HaltsWithin T₁ s) (h₂ : M₂.HaltsWithin T₂ s) :
    (M₁.or M₂).HaltsWithin (T₁ + 1 + T₂) s ∧
    ((M₁.or M₂).Accepts s ↔ M₁.Accepts s ∨ M₂.Accepts s) := by
  have h := (M₁.compl).and_spec M₂.compl s (M₁.compl_haltsWithin h₁) (M₂.compl_haltsWithin h₂)
  refine ⟨(M₁.compl.and M₂.compl).compl_haltsWithin h.1, ?_⟩
  change (M₁.compl.and M₂.compl).compl.Accepts s ↔ M₁.Accepts s ∨ M₂.Accepts s
  rw [(M₁.compl.and M₂.compl).compl_accepts_iff h.1, h.2,
      M₁.compl_accepts_iff h₁, M₂.compl_accepts_iff h₂]
  tauto

end Combinators

end SchaeferGraphRamseyPM

/-! ==================== PMProg.lean ==================== -/


namespace SchaeferGraphRamseyPM

/-- Structured imperative DSL for `k`-head `PointerMachine`s with finite register state `R`. -/
inductive PMStmt (Sym : Type) (k : ℕ) (R : Type) where
  | noop
  | accept
  | reject
  | move (h : Fin k) (d : Dir)
  | setReg (f : R → (Fin k → Option Sym) → (Fin k → Bool) → (Fin k → Fin k → Bool) → R)
  | seq (s₁ s₂ : PMStmt Sym k R)
  | ite (cond : R → (Fin k → Option Sym) → (Fin k → Bool) → (Fin k → Fin k → Bool) → Bool)
        (t e : PMStmt Sym k R)
  | whileLoop (cond : R → (Fin k → Option Sym) → (Fin k → Bool) → (Fin k → Fin k → Bool) → Bool)
              (body : PMStmt Sym k R)

namespace PMStmt

variable {Sym : Type} {k : ℕ} {R : Type}

/-- Finite program-counter type of a structured statement. -/
def PC : PMStmt Sym k R → Type
  | .noop => Unit
  | .accept => Unit
  | .reject => Unit
  | .move _ _ => Unit
  | .setReg _ => Unit
  | .seq s₁ s₂ => PC s₁ ⊕ PC s₂
  | .ite _ t e => Option (PC t ⊕ PC e)
  | .whileLoop _ body => Option (PC body)

instance instFintypePC : (s : PMStmt Sym k R) → Fintype (PC s)
  | .noop => inferInstanceAs (Fintype Unit)
  | .accept => inferInstanceAs (Fintype Unit)
  | .reject => inferInstanceAs (Fintype Unit)
  | .move _ _ => inferInstanceAs (Fintype Unit)
  | .setReg _ => inferInstanceAs (Fintype Unit)
  | .seq s₁ s₂ => letI := instFintypePC s₁; letI := instFintypePC s₂; inferInstanceAs (Fintype (PC s₁ ⊕ PC s₂))
  | .ite _ t e => letI := instFintypePC t; letI := instFintypePC e; inferInstanceAs (Fintype (Option (PC t ⊕ PC e)))
  | .whileLoop _ b => letI := instFintypePC b; inferInstanceAs (Fintype (Option (PC b)))

instance instDecidableEqPC : (s : PMStmt Sym k R) → DecidableEq (PC s)
  | .noop => inferInstanceAs (DecidableEq Unit)
  | .accept => inferInstanceAs (DecidableEq Unit)
  | .reject => inferInstanceAs (DecidableEq Unit)
  | .move _ _ => inferInstanceAs (DecidableEq Unit)
  | .setReg _ => inferInstanceAs (DecidableEq Unit)
  | .seq s₁ s₂ => letI := instDecidableEqPC s₁; letI := instDecidableEqPC s₂; inferInstanceAs (DecidableEq (PC s₁ ⊕ PC s₂))
  | .ite _ t e => letI := instDecidableEqPC t; letI := instDecidableEqPC e; inferInstanceAs (DecidableEq (Option (PC t ⊕ PC e)))
  | .whileLoop _ b => letI := instDecidableEqPC b; letI := instDecidableEqPC b; inferInstanceAs (DecidableEq (Option (PC b)))

/-- Entry PC of a structured statement. -/
def entry : (s : PMStmt Sym k R) → PC s
  | .noop => ()
  | .accept => ()
  | .reject => ()
  | .move _ _ => ()
  | .setReg _ => ()
  | .seq s₁ _ => Sum.inl (entry s₁)
  | .ite _ _ _ => none
  | .whileLoop _ _ => none

/-- Outcome of a single small step inside a statement. -/
inductive StepOut (P : Type) (R : Type) (k : ℕ) where
  | accept
  | reject
  | cont (pc : P) (r : R) (dirs : Fin k → Dir)
  | exit (r : R) (dirs : Fin k → Dir)

def stayDirs : Fin k → Dir := fun _ => .stay

def singleDir (h : Fin k) (d : Dir) : Fin k → Dir :=
  fun j => if j = h then d else .stay

/-- Small-step transition function of a structured statement. -/
def stepFn : (s : PMStmt Sym k R) → PC s → R →
    (Fin k → Option Sym) → (Fin k → Bool) → (Fin k → Fin k → Bool) →
    StepOut (PC s) R k
  | .noop, _, r, _, _, _ => .exit r stayDirs
  | .accept, _, _, _, _, _ => .accept
  | .reject, _, _, _, _, _ => .reject
  | .move h d, _, r, _, _, _ => .exit r (singleDir h d)
  | .setReg f, _, r, syms, zeros, sames => .exit (f r syms zeros sames) stayDirs
  | .seq s₁ s₂, Sum.inl p₁, r, syms, zeros, sames =>
      match stepFn s₁ p₁ r syms zeros sames with
      | .accept => .accept
      | .reject => .reject
      | .cont p₁' r' dirs => .cont (Sum.inl p₁') r' dirs
      | .exit r' dirs => .cont (Sum.inr (entry s₂)) r' dirs
  | .seq _ s₂, Sum.inr p₂, r, syms, zeros, sames =>
      match stepFn s₂ p₂ r syms zeros sames with
      | .accept => .accept
      | .reject => .reject
      | .cont p₂' r' dirs => .cont (Sum.inr p₂') r' dirs
      | .exit r' dirs => .exit r' dirs
  | .ite cond t e, none, r, syms, zeros, sames =>
      if cond r syms zeros sames then
        .cont (some (Sum.inl (entry t))) r stayDirs
      else
        .cont (some (Sum.inr (entry e))) r stayDirs
  | .ite _ t _, some (Sum.inl pt), r, syms, zeros, sames =>
      match stepFn t pt r syms zeros sames with
      | .accept => .accept
      | .reject => .reject
      | .cont pt' r' dirs => .cont (some (Sum.inl pt')) r' dirs
      | .exit r' dirs => .exit r' dirs
  | .ite _ _ e, some (Sum.inr pe), r, syms, zeros, sames =>
      match stepFn e pe r syms zeros sames with
      | .accept => .accept
      | .reject => .reject
      | .cont pe' r' dirs => .cont (some (Sum.inr pe')) r' dirs
      | .exit r' dirs => .exit r' dirs
  | .whileLoop cond body, none, r, syms, zeros, sames =>
      if cond r syms zeros sames then
        .cont (some (entry body)) r stayDirs
      else
        .exit r stayDirs
  | .whileLoop _ body, some pb, r, syms, zeros, sames =>
      match stepFn body pb r syms zeros sames with
      | .accept => .accept
      | .reject => .reject
      | .cont pb' r' dirs => .cont (some pb') r' dirs
      | .exit r' dirs => .cont none r' dirs

/-- Configuration of a statement execution (either running, exited normally, accepted, or rejected). -/
inductive Cfg (P : Type) (R : Type) (k : ℕ) where
  | run (pc : P) (r : R) (pos : Fin k → ℕ)
  | done (r : R) (pos : Fin k → ℕ)
  | accepted (pos : Fin k → ℕ)
  | rejected (pos : Fin k → ℕ)

def applyDirs (L : ℕ) (pos : Fin k → ℕ) (dirs : Fin k → Dir) : Fin k → ℕ :=
  fun j => (dirs j).apply L (pos j)

theorem applyDirs_stay (L : ℕ) (pos : Fin k → ℕ) : applyDirs L pos stayDirs = pos := by
  funext j; rfl

theorem applyDirs_single (L : ℕ) (pos : Fin k → ℕ) (h : Fin k) (d : Dir) :
    applyDirs L pos (singleDir h d) = Function.update pos h (d.apply L (pos h)) := by
  funext j
  by_cases hj : j = h
  · subst hj; simp [applyDirs, singleDir]
  · simp [applyDirs, singleDir, hj, Dir.apply]

/-- One step of `stmt` on input `s`. -/
def stepCfg (stmt : PMStmt Sym k R) (s : List Sym) : Cfg (PC stmt) R k → Cfg (PC stmt) R k
  | .done r pos => .done r pos
  | .accepted pos => .accepted pos
  | .rejected pos => .rejected pos
  | .run pc r pos =>
      let syms : Fin k → Option Sym := fun j => s[pos j]?
      let zeros : Fin k → Bool := fun j => decide (pos j = 0)
      let sames : Fin k → Fin k → Bool := fun i j => decide (pos i = pos j)
      match stepFn stmt pc r syms zeros sames with
      | .accept => .accepted pos
      | .reject => .rejected pos
      | .cont pc' r' dirs => .run pc' r' (applyDirs s.length pos dirs)
      | .exit r' dirs => .done r' (applyDirs s.length pos dirs)

def runCfg (stmt : PMStmt Sym k R) (s : List Sym) : ℕ → Cfg (PC stmt) R k → Cfg (PC stmt) R k
  | 0, c => c
  | t + 1, c => runCfg stmt s t (stepCfg stmt s c)

theorem runCfg_add (stmt : PMStmt Sym k R) (s : List Sym) (t₁ t₂ : ℕ) (c : Cfg (PC stmt) R k) :
    runCfg stmt s (t₁ + t₂) c = runCfg stmt s t₂ (runCfg stmt s t₁ c) := by
  induction t₁ generalizing c with
  | zero => simp [runCfg]
  | succ t₁ ih =>
      rw [Nat.succ_add]
      exact ih (stepCfg stmt s c)

/-- Big-step execution predicate: starting from `(entry stmt, r, pos)`, `stmt` terminates in `t` steps
with terminal result `out` (`done r' pos'`, `accepted pos'`, or `rejected pos'`). -/
def Execs (stmt : PMStmt Sym k R) (s : List Sym) (r : R) (pos : Fin k → ℕ)
    (t : ℕ) (out : Cfg (PC stmt) R k) : Prop :=
  runCfg stmt s t (.run (entry stmt) r pos) = out

theorem execs_noop (s : List Sym) (r : R) (pos : Fin k → ℕ) :
    Execs (.noop : PMStmt Sym k R) s r pos 1 (.done r pos) := by
  simp [Execs, runCfg, stepCfg, stepFn, applyDirs_stay]

theorem execs_accept (s : List Sym) (r : R) (pos : Fin k → ℕ) :
    Execs (.accept : PMStmt Sym k R) s r pos 1 (.accepted pos) := by
  simp [Execs, runCfg, stepCfg, stepFn]

theorem execs_reject (s : List Sym) (r : R) (pos : Fin k → ℕ) :
    Execs (.reject : PMStmt Sym k R) s r pos 1 (.rejected pos) := by
  simp [Execs, runCfg, stepCfg, stepFn]

theorem execs_move (s : List Sym) (h : Fin k) (d : Dir) (r : R) (pos : Fin k → ℕ) :
    Execs (.move h d : PMStmt Sym k R) s r pos 1
      (.done r (Function.update pos h (d.apply s.length (pos h)))) := by
  simp [Execs, runCfg, stepCfg, stepFn, applyDirs_single]

theorem execs_setReg (s : List Sym)
    (f : R → (Fin k → Option Sym) → (Fin k → Bool) → (Fin k → Fin k → Bool) → R)
    (r : R) (pos : Fin k → ℕ) :
    Execs (.setReg f : PMStmt Sym k R) s r pos 1
      (.done (f r (fun j => s[pos j]?) (fun j => decide (pos j = 0))
                  (fun i j => decide (pos i = pos j))) pos) := by
  simp [Execs, runCfg, stepCfg, stepFn, applyDirs_stay]

-- Lifting lemmas for seq, ite, whileLoop!
private theorem seq_lift_left (s₁ s₂ : PMStmt Sym k R) (s : List Sym) (t : ℕ)
    (p₁ : PC s₁) (r : R) (pos : Fin k → ℕ) :
    (∀ p₁' r' pos', runCfg s₁ s t (.run p₁ r pos) = .run p₁' r' pos' →
      runCfg (.seq s₁ s₂) s t (.run (.inl p₁) r pos) = .run (.inl p₁') r' pos') ∧
    (∀ r' pos', runCfg s₁ s t (.run p₁ r pos) = .done r' pos' →
      ∃ t' ≤ t, runCfg s₁ s t' (.run p₁ r pos) = .done r' pos' ∧
        runCfg (.seq s₁ s₂) s t' (.run (.inl p₁) r pos) = .run (.inr (entry s₂)) r' pos') ∧
    (∀ pos', runCfg s₁ s t (.run p₁ r pos) = .accepted pos' →
      runCfg (.seq s₁ s₂) s t (.run (.inl p₁) r pos) = .accepted pos') ∧
    (∀ pos', runCfg s₁ s t (.run p₁ r pos) = .rejected pos' →
      runCfg (.seq s₁ s₂) s t (.run (.inl p₁) r pos) = .rejected pos') := by
  induction t generalizing p₁ r pos with
  | zero =>
      refine ⟨(fun _ _ _ h => by cases h; rfl), (fun _ _ h => by cases h),
              (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | succ t ih =>
      simp only [runCfg, stepCfg]
      cases hst : stepFn s₁ p₁ r (fun j => s[pos j]?) (fun j => decide (pos j = 0))
          (fun i j => decide (pos i = pos j)) with
      | accept =>
          have hacc : ∀ m (p : Fin k → ℕ), runCfg s₁ s m (.accepted p) = .accepted p := by
            intro m; induction m with | zero => intro; rfl | succ m hm => intro p; exact hm p
          have hacc2 : ∀ m (p : Fin k → ℕ), runCfg (.seq s₁ s₂) s m (.accepted p) = .accepted p := by
            intro m; induction m with | zero => intro; rfl | succ m hm => intro p; exact hm p
          simp [stepFn, hst, hacc, hacc2]
      | reject =>
          have hrej : ∀ m (p : Fin k → ℕ), runCfg s₁ s m (.rejected p) = .rejected p := by
            intro m; induction m with | zero => intro; rfl | succ m hm => intro p; exact hm p
          have hrej2 : ∀ m (p : Fin k → ℕ), runCfg (.seq s₁ s₂) s m (.rejected p) = .rejected p := by
            intro m; induction m with | zero => intro; rfl | succ m hm => intro p; exact hm p
          simp [stepFn, hst, hrej, hrej2]
      | cont p₁' r' dirs =>
          have hsub := ih p₁' r' (applyDirs s.length pos dirs)
          refine ⟨fun a b c h => ?_, fun a b h => ?_, fun a h => ?_, fun a h => ?_⟩
          · simp only [stepFn, hst]; exact hsub.1 a b c h
          · obtain ⟨t', ht', hd1, hd2⟩ := hsub.2.1 a b h
            refine ⟨t' + 1, Nat.succ_le_succ ht', ?_, ?_⟩
            · simp only [runCfg, stepCfg, hst]; exact hd1
            · simp only [runCfg, stepCfg, stepFn, hst]; exact hd2
          · simp only [stepFn, hst]; exact hsub.2.2.1 a h
          · simp only [stepFn, hst]; exact hsub.2.2.2 a h
      | exit r' dirs =>
          have hdone : ∀ m (r0 : R) (p0 : Fin k → ℕ), runCfg s₁ s m (.done r0 p0) = .done r0 p0 := by
            intro m; induction m with | zero => intro _ _; rfl | succ m hm => intro r0 p0; exact hm r0 p0
          refine ⟨(fun _ _ _ h => by rw [hdone] at h; cases h),
                  (fun a b h => ?_),
                  (fun _ h => by rw [hdone] at h; cases h),
                  (fun _ h => by rw [hdone] at h; cases h)⟩
          rw [hdone] at h; cases h
          refine ⟨1, Nat.succ_le_succ (Nat.zero_le t), ?_, ?_⟩
          · simp [runCfg, stepCfg, hst]
          · simp [runCfg, stepCfg, stepFn, hst]

private theorem seq_lift_right (s₁ s₂ : PMStmt Sym k R) (s : List Sym) (t : ℕ)
    (p₂ : PC s₂) (r : R) (pos : Fin k → ℕ) :
    (∀ p₂' r' pos', runCfg s₂ s t (.run p₂ r pos) = .run p₂' r' pos' →
      runCfg (.seq s₁ s₂) s t (.run (.inr p₂) r pos) = .run (.inr p₂') r' pos') ∧
    (∀ r' pos', runCfg s₂ s t (.run p₂ r pos) = .done r' pos' →
      runCfg (.seq s₁ s₂) s t (.run (.inr p₂) r pos) = .done r' pos') ∧
    (∀ pos', runCfg s₂ s t (.run p₂ r pos) = .accepted pos' →
      runCfg (.seq s₁ s₂) s t (.run (.inr p₂) r pos) = .accepted pos') ∧
    (∀ pos', runCfg s₂ s t (.run p₂ r pos) = .rejected pos' →
      runCfg (.seq s₁ s₂) s t (.run (.inr p₂) r pos) = .rejected pos') := by
  induction t generalizing p₂ r pos with
  | zero =>
      refine ⟨(fun _ _ _ h => by cases h; rfl), (fun _ _ h => by cases h),
              (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | succ t ih =>
      simp only [runCfg, stepCfg]
      cases hst : stepFn s₂ p₂ r (fun j => s[pos j]?) (fun j => decide (pos j = 0))
          (fun i j => decide (pos i = pos j)) with
      | accept =>
          have h1 : ∀ m p, runCfg s₂ s m (.accepted p) = .accepted p := by
            intro m; induction m with | zero => intro; rfl | succ m hm => intro p; exact hm p
          have h2 : ∀ m p, runCfg (.seq s₁ s₂) s m (.accepted p) = .accepted p := by
            intro m; induction m with | zero => intro; rfl | succ m hm => intro p; exact hm p
          simp [stepFn, hst, h1, h2]
      | reject =>
          have h1 : ∀ m p, runCfg s₂ s m (.rejected p) = .rejected p := by
            intro m; induction m with | zero => intro; rfl | succ m hm => intro p; exact hm p
          have h2 : ∀ m p, runCfg (.seq s₁ s₂) s m (.rejected p) = .rejected p := by
            intro m; induction m with | zero => intro; rfl | succ m hm => intro p; exact hm p
          simp [stepFn, hst, h1, h2]
      | cont p₂' r' dirs =>
          simpa [stepFn, hst] using ih p₂' r' (applyDirs s.length pos dirs)
      | exit r' dirs =>
          have h1 : ∀ m r0 p0, runCfg s₂ s m (.done r0 p0) = .done r0 p0 := by
            intro m; induction m with | zero => intro _ _; rfl | succ m hm => intro r0 p0; exact hm r0 p0
          have h2 : ∀ m r0 p0, runCfg (.seq s₁ s₂) s m (.done r0 p0) = .done r0 p0 := by
            intro m; induction m with | zero => intro _ _; rfl | succ m hm => intro r0 p0; exact hm r0 p0
          simp [stepFn, hst, h1, h2]

theorem runCfg_done (stmt : PMStmt Sym k R) (s : List Sym) (m : ℕ) (r : R) (pos : Fin k → ℕ) :
    runCfg stmt s m (.done r pos) = .done r pos := by
  induction m with | zero => rfl | succ m ih => exact ih

theorem runCfg_accepted (stmt : PMStmt Sym k R) (s : List Sym) (m : ℕ) (pos : Fin k → ℕ) :
    runCfg stmt s m (.accepted pos) = .accepted pos := by
  induction m with | zero => rfl | succ m ih => exact ih

theorem runCfg_rejected (stmt : PMStmt Sym k R) (s : List Sym) (m : ℕ) (pos : Fin k → ℕ) :
    runCfg stmt s m (.rejected pos) = .rejected pos := by
  induction m with | zero => rfl | succ m ih => exact ih

/-- Compositional `seq` rules (done→done, done→accept, done→reject, accept, reject). -/
theorem execs_seq_done {s₁ s₂ : PMStmt Sym k R} {s : List Sym} {r r₁ r₂ : R} {pos pos₁ pos₂ : Fin k → ℕ}
    {t₁ t₂ : ℕ} (h₁ : Execs s₁ s r pos t₁ (.done r₁ pos₁)) (h₂ : Execs s₂ s r₁ pos₁ t₂ (.done r₂ pos₂)) :
    Execs (.seq s₁ s₂) s r pos (t₁ + t₂) (.done r₂ pos₂) := by
  obtain ⟨t', ht', _, hmid⟩ := (seq_lift_left s₁ s₂ s t₁ (entry s₁) r pos).2.1 r₁ pos₁ h₁
  have h2' := (seq_lift_right s₁ s₂ s t₂ (entry s₂) r₁ pos₁).2.1 r₂ pos₂ h₂
  have hsplit : t₁ + t₂ = t' + t₂ + (t₁ - t') := by omega
  unfold Execs; rw [hsplit, runCfg_add, runCfg_add]
  change runCfg (.seq s₁ s₂) s (t₁ - t') (runCfg (.seq s₁ s₂) s t₂ (runCfg (.seq s₁ s₂) s t' (.run (.inl (entry s₁)) r pos))) = _
  rw [hmid, h2', runCfg_done]

theorem execs_seq_accept_right {s₁ s₂ : PMStmt Sym k R} {s : List Sym} {r r₁ : R} {pos pos₁ pos₂ : Fin k → ℕ}
    {t₁ t₂ : ℕ} (h₁ : Execs s₁ s r pos t₁ (.done r₁ pos₁)) (h₂ : Execs s₂ s r₁ pos₁ t₂ (.accepted pos₂)) :
    Execs (.seq s₁ s₂) s r pos (t₁ + t₂) (.accepted pos₂) := by
  obtain ⟨t', ht', _, hmid⟩ := (seq_lift_left s₁ s₂ s t₁ (entry s₁) r pos).2.1 r₁ pos₁ h₁
  have h2' := (seq_lift_right s₁ s₂ s t₂ (entry s₂) r₁ pos₁).2.2.1 pos₂ h₂
  have hsplit : t₁ + t₂ = t' + t₂ + (t₁ - t') := by omega
  unfold Execs; rw [hsplit, runCfg_add, runCfg_add]
  change runCfg (.seq s₁ s₂) s (t₁ - t') (runCfg (.seq s₁ s₂) s t₂ (runCfg (.seq s₁ s₂) s t' (.run (.inl (entry s₁)) r pos))) = _
  rw [hmid, h2', runCfg_accepted]

theorem execs_seq_reject_right {s₁ s₂ : PMStmt Sym k R} {s : List Sym} {r r₁ : R} {pos pos₁ pos₂ : Fin k → ℕ}
    {t₁ t₂ : ℕ} (h₁ : Execs s₁ s r pos t₁ (.done r₁ pos₁)) (h₂ : Execs s₂ s r₁ pos₁ t₂ (.rejected pos₂)) :
    Execs (.seq s₁ s₂) s r pos (t₁ + t₂) (.rejected pos₂) := by
  obtain ⟨t', ht', _, hmid⟩ := (seq_lift_left s₁ s₂ s t₁ (entry s₁) r pos).2.1 r₁ pos₁ h₁
  have h2' := (seq_lift_right s₁ s₂ s t₂ (entry s₂) r₁ pos₁).2.2.2 pos₂ h₂
  have hsplit : t₁ + t₂ = t' + t₂ + (t₁ - t') := by omega
  unfold Execs; rw [hsplit, runCfg_add, runCfg_add]
  change runCfg (.seq s₁ s₂) s (t₁ - t') (runCfg (.seq s₁ s₂) s t₂ (runCfg (.seq s₁ s₂) s t' (.run (.inl (entry s₁)) r pos))) = _
  rw [hmid, h2', runCfg_rejected]

theorem execs_seq_accept_left {s₁ s₂ : PMStmt Sym k R} {s : List Sym} {r : R} {pos pos₁ : Fin k → ℕ}
    {t₁ : ℕ} (h₁ : Execs s₁ s r pos t₁ (.accepted pos₁)) :
    Execs (.seq s₁ s₂) s r pos t₁ (.accepted pos₁) :=
  (seq_lift_left s₁ s₂ s t₁ (entry s₁) r pos).2.2.1 pos₁ h₁

theorem execs_seq_reject_left {s₁ s₂ : PMStmt Sym k R} {s : List Sym} {r : R} {pos pos₁ : Fin k → ℕ}
    {t₁ : ℕ} (h₁ : Execs s₁ s r pos t₁ (.rejected pos₁)) :
    Execs (.seq s₁ s₂) s r pos t₁ (.rejected pos₁) :=
  (seq_lift_left s₁ s₂ s t₁ (entry s₁) r pos).2.2.2 pos₁ h₁

-- ite lifting
private theorem ite_lift_true (cond : R → (Fin k → Option Sym) → (Fin k → Bool) → (Fin k → Fin k → Bool) → Bool)
    (s₁ s₂ : PMStmt Sym k R) (s : List Sym) (t : ℕ) (p₁ : PC s₁) (r : R) (pos : Fin k → ℕ) :
    (∀ r' pos', runCfg s₁ s t (.run p₁ r pos) = .done r' pos' →
      runCfg (.ite cond s₁ s₂) s t (.run (some (.inl p₁)) r pos) = .done r' pos') ∧
    (∀ pos', runCfg s₁ s t (.run p₁ r pos) = .accepted pos' →
      runCfg (.ite cond s₁ s₂) s t (.run (some (.inl p₁)) r pos) = .accepted pos') ∧
    (∀ pos', runCfg s₁ s t (.run p₁ r pos) = .rejected pos' →
      runCfg (.ite cond s₁ s₂) s t (.run (some (.inl p₁)) r pos) = .rejected pos') := by
  induction t generalizing p₁ r pos with
  | zero => exact ⟨(fun _ _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | succ t ih =>
      simp only [runCfg, stepCfg]
      cases hst : stepFn s₁ p₁ r (fun j => s[pos j]?) (fun j => decide (pos j = 0))
          (fun i j => decide (pos i = pos j)) with
      | accept => simp [stepFn, hst, runCfg_accepted]
      | reject => simp [stepFn, hst, runCfg_rejected]
      | cont p₁' r' dirs => simpa [stepFn, hst] using ih p₁' r' (applyDirs s.length pos dirs)
      | exit r' dirs => simp [stepFn, hst, runCfg_done]

private theorem ite_lift_false (cond : R → (Fin k → Option Sym) → (Fin k → Bool) → (Fin k → Fin k → Bool) → Bool)
    (s₁ s₂ : PMStmt Sym k R) (s : List Sym) (t : ℕ) (p₂ : PC s₂) (r : R) (pos : Fin k → ℕ) :
    (∀ r' pos', runCfg s₂ s t (.run p₂ r pos) = .done r' pos' →
      runCfg (.ite cond s₁ s₂) s t (.run (some (.inr p₂)) r pos) = .done r' pos') ∧
    (∀ pos', runCfg s₂ s t (.run p₂ r pos) = .accepted pos' →
      runCfg (.ite cond s₁ s₂) s t (.run (some (.inr p₂)) r pos) = .accepted pos') ∧
    (∀ pos', runCfg s₂ s t (.run p₂ r pos) = .rejected pos' →
      runCfg (.ite cond s₁ s₂) s t (.run (some (.inr p₂)) r pos) = .rejected pos') := by
  induction t generalizing p₂ r pos with
  | zero => exact ⟨(fun _ _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | succ t ih =>
      simp only [runCfg, stepCfg]
      cases hst : stepFn s₂ p₂ r (fun j => s[pos j]?) (fun j => decide (pos j = 0))
          (fun i j => decide (pos i = pos j)) with
      | accept => simp [stepFn, hst, runCfg_accepted]
      | reject => simp [stepFn, hst, runCfg_rejected]
      | cont p₂' r' dirs => simpa [stepFn, hst] using ih p₂' r' (applyDirs s.length pos dirs)
      | exit r' dirs => simp [stepFn, hst, runCfg_done]

theorem execs_ite_true {cond : R → (Fin k → Option Sym) → (Fin k → Bool) → (Fin k → Fin k → Bool) → Bool}
    {s₁ s₂ : PMStmt Sym k R} {s : List Sym} {r : R} {pos : Fin k → ℕ}
    (hc : cond r (fun j => s[pos j]?) (fun j => decide (pos j = 0)) (fun i j => decide (pos i = pos j)) = true)
    {t : ℕ} :
    (∀ r' pos', Execs s₁ s r pos t (.done r' pos') → Execs (.ite cond s₁ s₂) s r pos (t + 1) (.done r' pos')) ∧
    (∀ pos', Execs s₁ s r pos t (.accepted pos') → Execs (.ite cond s₁ s₂) s r pos (t + 1) (.accepted pos')) ∧
    (∀ pos', Execs s₁ s r pos t (.rejected pos') → Execs (.ite cond s₁ s₂) s r pos (t + 1) (.rejected pos')) := by
  have h1 : stepCfg (.ite cond s₁ s₂) s (.run none r pos) = .run (some (.inl (entry s₁))) r pos := by
    simp [stepCfg, stepFn, hc, applyDirs_stay]
  have hsub := ite_lift_true cond s₁ s₂ s t (entry s₁) r pos
  refine ⟨fun r' pos' h => ?_, fun pos' h => ?_, fun pos' h => ?_⟩
  · unfold Execs; rw [show t + 1 = 1 + t by omega, runCfg_add]
    change runCfg (.ite cond s₁ s₂) s t (stepCfg (.ite cond s₁ s₂) s (.run none r pos)) = _
    rw [h1]; exact hsub.1 r' pos' h
  · unfold Execs; rw [show t + 1 = 1 + t by omega, runCfg_add]
    change runCfg (.ite cond s₁ s₂) s t (stepCfg (.ite cond s₁ s₂) s (.run none r pos)) = _
    rw [h1]; exact hsub.2.1 pos' h
  · unfold Execs; rw [show t + 1 = 1 + t by omega, runCfg_add]
    change runCfg (.ite cond s₁ s₂) s t (stepCfg (.ite cond s₁ s₂) s (.run none r pos)) = _
    rw [h1]; exact hsub.2.2 pos' h

theorem execs_ite_false {cond : R → (Fin k → Option Sym) → (Fin k → Bool) → (Fin k → Fin k → Bool) → Bool}
    {s₁ s₂ : PMStmt Sym k R} {s : List Sym} {r : R} {pos : Fin k → ℕ}
    (hc : cond r (fun j => s[pos j]?) (fun j => decide (pos j = 0)) (fun i j => decide (pos i = pos j)) = false)
    {t : ℕ} :
    (∀ r' pos', Execs s₂ s r pos t (.done r' pos') → Execs (.ite cond s₁ s₂) s r pos (t + 1) (.done r' pos')) ∧
    (∀ pos', Execs s₂ s r pos t (.accepted pos') → Execs (.ite cond s₁ s₂) s r pos (t + 1) (.accepted pos')) ∧
    (∀ pos', Execs s₂ s r pos t (.rejected pos') → Execs (.ite cond s₁ s₂) s r pos (t + 1) (.rejected pos')) := by
  have h1 : stepCfg (.ite cond s₁ s₂) s (.run none r pos) = .run (some (.inr (entry s₂))) r pos := by
    simp [stepCfg, stepFn, hc, applyDirs_stay]
  have hsub := ite_lift_false cond s₁ s₂ s t (entry s₂) r pos
  refine ⟨fun r' pos' h => ?_, fun pos' h => ?_, fun pos' h => ?_⟩
  · unfold Execs; rw [show t + 1 = 1 + t by omega, runCfg_add]
    change runCfg (.ite cond s₁ s₂) s t (stepCfg (.ite cond s₁ s₂) s (.run none r pos)) = _
    rw [h1]; exact hsub.1 r' pos' h
  · unfold Execs; rw [show t + 1 = 1 + t by omega, runCfg_add]
    change runCfg (.ite cond s₁ s₂) s t (stepCfg (.ite cond s₁ s₂) s (.run none r pos)) = _
    rw [h1]; exact hsub.2.1 pos' h
  · unfold Execs; rw [show t + 1 = 1 + t by omega, runCfg_add]
    change runCfg (.ite cond s₁ s₂) s t (stepCfg (.ite cond s₁ s₂) s (.run none r pos)) = _
    rw [h1]; exact hsub.2.2 pos' h

-- whileLoop lifting
private theorem while_lift_body (cond : R → (Fin k → Option Sym) → (Fin k → Bool) → (Fin k → Fin k → Bool) → Bool)
    (body : PMStmt Sym k R) (s : List Sym) (t : ℕ) (pb : PC body) (r : R) (pos : Fin k → ℕ) :
    (∀ r' pos', runCfg body s t (.run pb r pos) = .done r' pos' →
      ∃ t' ≤ t, runCfg (.whileLoop cond body) s t' (.run (some pb) r pos) = .run none r' pos') ∧
    (∀ pos', runCfg body s t (.run pb r pos) = .accepted pos' →
      runCfg (.whileLoop cond body) s t (.run (some pb) r pos) = .accepted pos') ∧
    (∀ pos', runCfg body s t (.run pb r pos) = .rejected pos' →
      runCfg (.whileLoop cond body) s t (.run (some pb) r pos) = .rejected pos') := by
  induction t generalizing pb r pos with
  | zero => exact ⟨(fun _ _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | succ t ih =>
      simp only [runCfg, stepCfg]
      cases hst : stepFn body pb r (fun j => s[pos j]?) (fun j => decide (pos j = 0))
          (fun i j => decide (pos i = pos j)) with
      | accept => simp [stepFn, hst, runCfg_accepted]
      | reject => simp [stepFn, hst, runCfg_rejected]
      | cont pb' r' dirs =>
          have hsub := ih pb' r' (applyDirs s.length pos dirs)
          refine ⟨fun a b h => ?_, fun a h => ?_, fun a h => ?_⟩
          · obtain ⟨t', ht', hd⟩ := hsub.1 a b h
            refine ⟨t' + 1, Nat.succ_le_succ ht', ?_⟩
            simp only [runCfg, stepCfg, stepFn, hst]; exact hd
          · simp only [stepFn, hst]; exact hsub.2.1 a h
          · simp only [stepFn, hst]; exact hsub.2.2 a h
      | exit r' dirs =>
          refine ⟨(fun a b h => ?_),
                  (fun _ h => by rw [runCfg_done] at h; cases h),
                  (fun _ h => by rw [runCfg_done] at h; cases h)⟩
          rw [runCfg_done] at h; cases h
          exact ⟨1, Nat.succ_le_succ (Nat.zero_le t), by simp [runCfg, stepCfg, stepFn, hst]⟩

theorem execs_while_false {cond : R → (Fin k → Option Sym) → (Fin k → Bool) → (Fin k → Fin k → Bool) → Bool}
    {body : PMStmt Sym k R} {s : List Sym} {r : R} {pos : Fin k → ℕ}
    (hc : cond r (fun j => s[pos j]?) (fun j => decide (pos j = 0)) (fun i j => decide (pos i = pos j)) = false) :
    Execs (.whileLoop cond body) s r pos 1 (.done r pos) := by
  simp [Execs, entry, runCfg, stepCfg, stepFn, hc, applyDirs_stay]

theorem execs_while_step {cond : R → (Fin k → Option Sym) → (Fin k → Bool) → (Fin k → Fin k → Bool) → Bool}
    {body : PMStmt Sym k R} {s : List Sym} {r r₁ : R} {pos pos₁ : Fin k → ℕ}
    (hc : cond r (fun j => s[pos j]?) (fun j => decide (pos j = 0)) (fun i j => decide (pos i = pos j)) = true)
    {t₁ t₂ : ℕ} {out : Cfg (PC (.whileLoop cond body)) R k}
    (hbody : Execs body s r pos t₁ (.done r₁ pos₁))
    (hrest : Execs (.whileLoop cond body) s r₁ pos₁ t₂ out)
    (hterm : ∀ m, runCfg (.whileLoop cond body) s m out = out) :
    Execs (.whileLoop cond body) s r pos (1 + t₁ + t₂) out := by
  obtain ⟨t', ht', hmid⟩ := (while_lift_body cond body s t₁ (entry body) r pos).1 r₁ pos₁ hbody
  have h1 : stepCfg (.whileLoop cond body) s (.run none r pos) = .run (some (entry body)) r pos := by
    simp [stepCfg, stepFn, hc, applyDirs_stay]
  have hsplit : 1 + t₁ + t₂ = 1 + t' + t₂ + (t₁ - t') := by omega
  unfold Execs; rw [hsplit, runCfg_add, runCfg_add, runCfg_add]
  change runCfg (.whileLoop cond body) s (t₁ - t')
    (runCfg (.whileLoop cond body) s t₂
      (runCfg (.whileLoop cond body) s t'
        (stepCfg (.whileLoop cond body) s (.run (none : PC (.whileLoop cond body)) r pos)))) = out
  rw [h1, hmid]
  unfold Execs at hrest
  change runCfg (.whileLoop cond body) s t₂ (.run (none : PC (.whileLoop cond body)) r₁ pos₁) = out at hrest
  rw [hrest, hterm]

theorem execs_while_body_accept {cond : R → (Fin k → Option Sym) → (Fin k → Bool) → (Fin k → Fin k → Bool) → Bool}
    {body : PMStmt Sym k R} {s : List Sym} {r : R} {pos pos₁ : Fin k → ℕ}
    (hc : cond r (fun j => s[pos j]?) (fun j => decide (pos j = 0)) (fun i j => decide (pos i = pos j)) = true)
    {t₁ : ℕ} (hbody : Execs body s r pos t₁ (.accepted pos₁)) :
    Execs (.whileLoop cond body) s r pos (1 + t₁) (.accepted pos₁) := by
  have h1 : stepCfg (.whileLoop cond body) s (.run none r pos) = .run (some (entry body)) r pos := by
    simp [stepCfg, stepFn, hc, applyDirs_stay]
  unfold Execs; rw [runCfg_add]
  change runCfg (.whileLoop cond body) s t₁
    (stepCfg (.whileLoop cond body) s (.run (none : PC (.whileLoop cond body)) r pos)) = _
  rw [h1]; exact (while_lift_body cond body s t₁ (entry body) r pos).2.1 pos₁ hbody

theorem execs_while_body_reject {cond : R → (Fin k → Option Sym) → (Fin k → Bool) → (Fin k → Fin k → Bool) → Bool}
    {body : PMStmt Sym k R} {s : List Sym} {r : R} {pos pos₁ : Fin k → ℕ}
    (hc : cond r (fun j => s[pos j]?) (fun j => decide (pos j = 0)) (fun i j => decide (pos i = pos j)) = true)
    {t₁ : ℕ} (hbody : Execs body s r pos t₁ (.rejected pos₁)) :
    Execs (.whileLoop cond body) s r pos (1 + t₁) (.rejected pos₁) := by
  have h1 : stepCfg (.whileLoop cond body) s (.run none r pos) = .run (some (entry body)) r pos := by
    simp [stepCfg, stepFn, hc, applyDirs_stay]
  unfold Execs; rw [runCfg_add]
  change runCfg (.whileLoop cond body) s t₁
    (stepCfg (.whileLoop cond body) s (.run (none : PC (.whileLoop cond body)) r pos)) = _
  rw [h1]; exact (while_lift_body cond body s t₁ (entry body) r pos).2.2 pos₁ hbody

-- =========================================================================
-- Compilation of a top-level PMStmt to a PointerMachine Sym k
-- =========================================================================

/-- Compile a `PMStmt` (with initial register `r₀`; falling off the end rejects) into a `PointerMachine Sym k`. -/
def toPM [Fintype R] [DecidableEq R] (stmt : PMStmt Sym k R) (r₀ : R) : PointerMachine Sym k where
  Q := Option (Option (PC stmt × R))
  q₀ := some (some (entry stmt, r₀))
  qaccept := none
  qreject := some none
  accept_ne_reject := by simp
  δ q syms zeros sames :=
    match q with
    | none => (none, stayDirs)
    | some none => (some none, stayDirs)
    | some (some (pc, r)) =>
        match stepFn stmt pc r syms zeros sames with
        | .accept => (none, stayDirs)
        | .reject => (some none, stayDirs)
        | .cont pc' r' dirs => (some (some (pc', r')), dirs)
        | .exit _ dirs => (some none, dirs)

private def cfgToPM [Fintype R] [DecidableEq R] {stmt : PMStmt Sym k R} {r₀ : R} :
    Cfg (PC stmt) R k → (stmt.toPM r₀).Q × (Fin k → ℕ)
  | .run pc r pos => (some (some (pc, r)), pos)
  | .done _ pos => (some none, pos)
  | .accepted pos => (none, pos)
  | .rejected pos => (some none, pos)

private theorem toPM_step_eq [Fintype R] [DecidableEq R] (stmt : PMStmt Sym k R) (r₀ : R)
    (s : List Sym) (c : Cfg (PC stmt) R k) :
    (stmt.toPM r₀).step s (cfgToPM c) = cfgToPM (stepCfg stmt s c) := by
  cases c with
  | done r pos => simp [cfgToPM, PointerMachine.step, PointerMachine.IsHalting, toPM, stepCfg]
  | accepted pos => simp [cfgToPM, PointerMachine.step, PointerMachine.IsHalting, toPM, stepCfg]
  | rejected pos => simp [cfgToPM, PointerMachine.step, PointerMachine.IsHalting, toPM, stepCfg]
  | run pc r pos =>
      have hnotH : ¬ (stmt.toPM r₀).IsHalting (some (some (pc, r))) := by
        simp [PointerMachine.IsHalting, toPM]
      rw [cfgToPM, PointerMachine.step, if_neg hnotH]
      dsimp only [toPM, stepCfg]
      cases hst : stepFn stmt pc r (fun j => s[pos j]?) (fun j => decide (pos j = 0))
          (fun i j => decide (pos i = pos j)) with
      | accept => simp [cfgToPM, stayDirs, Dir.apply]; rfl
      | reject => simp [cfgToPM, stayDirs, Dir.apply]; rfl
      | cont pc' r' dirs => rfl
      | exit r' dirs => rfl

theorem toPM_run [Fintype R] [DecidableEq R] (stmt : PMStmt Sym k R) (r₀ : R)
    (s : List Sym) (t : ℕ) :
    (stmt.toPM r₀).run s t = cfgToPM (runCfg stmt s t (.run (entry stmt) r₀ (fun _ => 0))) := by
  have hgen : ∀ (n : ℕ) (c : Cfg (PC stmt) R k),
      ((stmt.toPM r₀).step s)^[n] (cfgToPM c) = cfgToPM (runCfg stmt s n c) := by
    intro n
    induction n with
    | zero => intro c; rfl
    | succ n ih =>
        intro c
        rw [Function.iterate_succ_apply, toPM_step_eq, ih]
        rfl
  exact hgen t (.run (entry stmt) r₀ (fun _ => 0))

theorem toPM_of_execs_accept [Fintype R] [DecidableEq R] (stmt : PMStmt Sym k R) (r₀ : R)
    (s : List Sym) {t : ℕ} {pos : Fin k → ℕ}
    (h : Execs stmt s r₀ (fun _ => 0) t (.accepted pos)) :
    (stmt.toPM r₀).HaltsWithin t s ∧ (stmt.toPM r₀).Accepts s := by
  have hr : ((stmt.toPM r₀).run s t).1 = (stmt.toPM r₀).qaccept := by
    rw [toPM_run, h]; rfl
  exact ⟨Or.inl hr, ⟨t, hr⟩⟩

theorem toPM_of_execs_reject [Fintype R] [DecidableEq R] (stmt : PMStmt Sym k R) (r₀ : R)
    (s : List Sym) {t : ℕ} {pos : Fin k → ℕ}
    (h : Execs stmt s r₀ (fun _ => 0) t (.rejected pos)) :
    (stmt.toPM r₀).HaltsWithin t s ∧ ¬ (stmt.toPM r₀).Accepts s := by
  have hr : ((stmt.toPM r₀).run s t).1 = (stmt.toPM r₀).qreject := by
    rw [toPM_run, h]; rfl
  refine ⟨Or.inr hr, ?_⟩
  rintro ⟨n, hn⟩
  have hfix : ∀ (a : ℕ), (stmt.toPM r₀).IsHalting ((stmt.toPM r₀).run s a).1 →
      ∀ b, ((stmt.toPM r₀).run s (a + b)).1 = ((stmt.toPM r₀).run s a).1 := by
    intro a ha b
    induction b with
    | zero => simp
    | succ b ih =>
        rw [← Nat.add_assoc]
        have hstep : (stmt.toPM r₀).run s (a + b + 1) = (stmt.toPM r₀).step s ((stmt.toPM r₀).run s (a + b)) :=
          Function.iterate_succ_apply' _ _ _
        rw [hstep]
        have hh : (stmt.toPM r₀).IsHalting ((stmt.toPM r₀).run s (a + b)).1 := by rw [ih]; exact ha
        rw [PointerMachine.step, if_pos hh, ih]
  by_cases hle : n ≤ t
  · have := hfix n (Or.inl hn) (t - n)
    rw [show n + (t - n) = t by omega] at this
    exact (stmt.toPM r₀).accept_ne_reject (hn.symm.trans (this.symm.trans hr))
  · have := hfix t (Or.inr hr) (n - t)
    rw [show t + (n - t) = n by omega] at this
    exact (stmt.toPM r₀).accept_ne_reject (hn.symm.trans (this.trans hr))

end PMStmt


-- =========================================================================
-- Reusable PMStmt subroutines & exact Hoare-style big-step lemmas
-- =========================================================================

namespace PMStmt

variable {Sym : Type} {k : ℕ} {R : Type}

/-- Move head `h` left until `pos h = 0`. -/
def resetHead (h : Fin k) : PMStmt Sym k R :=
  .whileLoop (fun _ _ zeros _ => !zeros h) (.move h .left)

theorem execs_resetHead (s : List Sym) (h : Fin k) (r : R) (pos : Fin k → ℕ) :
    Execs (resetHead h : PMStmt Sym k R) s r pos (2 * pos h + 1)
      (.done r (Function.update pos h 0)) := by
  generalize hn : pos h = n
  induction n generalizing pos with
  | zero =>
      have hc : (!(decide (pos h = 0))) = false := by simp [hn]
      have hup : Function.update pos h 0 = pos := by
        funext j; by_cases hj : j = h
        · subst hj; simp [hn]
        · simp [hj]
      rw [hup]
      exact execs_while_false (body := (.move h .left : PMStmt Sym k R)) (s := s) (r := r) (pos := pos) hc
  | succ n ih =>
      have hc : (!(decide (pos h = 0))) = true := by simp [hn]
      have hbody := execs_move (R := R) s h .left r pos
      have hpos1 : Function.update pos h (Dir.left.apply s.length (pos h)) h = n := by
        simp [Dir.apply, hn]
      have hrest := ih (Function.update pos h (Dir.left.apply s.length (pos h))) hpos1
      have hup : Function.update (Function.update pos h (Dir.left.apply s.length (pos h))) h 0 =
          Function.update pos h 0 := Function.update_idem ..
      rw [hup] at hrest
      have hstep := execs_while_step hc hbody hrest (fun m => runCfg_done _ s m r _)
      have ht : 1 + 1 + (2 * n + 1) = 2 * (n + 1) + 1 := by omega
      rwa [ht] at hstep

/-- Move head `dst` right until `pos dst = pos src`, starting from `pos dst ≤ pos src ≤ s.length`. -/
def moveRightTo (dst src : Fin k) : PMStmt Sym k R :=
  .whileLoop (fun _ _ _ sames => !sames dst src) (.move dst .right)

theorem execs_moveRightTo (s : List Sym) {dst src : Fin k} (hne : dst ≠ src) (r : R) (pos : Fin k → ℕ)
    (hle : pos dst ≤ pos src) (hbound : pos src ≤ s.length) :
    Execs (moveRightTo dst src : PMStmt Sym k R) s r pos (2 * (pos src - pos dst) + 1)
      (.done r (Function.update pos dst (pos src))) := by
  generalize hd : pos src - pos dst = d
  induction d generalizing pos with
  | zero =>
      have heq : pos dst = pos src := by omega
      have hc : (!(decide (pos dst = pos src))) = false := by simp [heq]
      have hup : Function.update pos dst (pos src) = pos := by
        funext j; by_cases hj : j = dst
        · subst hj; simp [heq]
        · simp [hj]
      rw [hup]
      exact execs_while_false (body := (.move dst .right : PMStmt Sym k R)) (s := s) (r := r) (pos := pos) hc
  | succ d ih =>
      have hlt : pos dst < pos src := by omega
      have hc : (!(decide (pos dst = pos src))) = true := by
        simp [Nat.ne_of_lt hlt]
      have hbody := execs_move (R := R) s dst .right r pos
      set pos1 := Function.update pos dst (Dir.right.apply s.length (pos dst))
      have hpos1_dst : pos1 dst = pos dst + 1 := by
        simp [pos1, Dir.apply, show pos dst < s.length by omega]
      have hpos1_src : pos1 src = pos src := by simp [pos1, hne.symm]
      have hrest := ih pos1 (by omega) (by omega) (by omega)
      have hup : Function.update pos1 dst (pos1 src) = Function.update pos dst (pos src) := by
        rw [hpos1_src]; exact Function.update_idem ..
      rw [hup] at hrest
      have hstep := execs_while_step hc hbody hrest (fun m => runCfg_done _ s m r _)
      have ht : 1 + 1 + (2 * d + 1) = 2 * (d + 1) + 1 := by omega
      rwa [ht] at hstep

/-- Copy head `src` to head `dst` (`dst ≠ src`, `pos src ≤ s.length`). -/
def copyHead (src dst : Fin k) : PMStmt Sym k R :=
  .seq (resetHead dst) (moveRightTo dst src)

theorem execs_copyHead (s : List Sym) {src dst : Fin k} (hne : dst ≠ src) (r : R) (pos : Fin k → ℕ)
    (hbound : pos src ≤ s.length) :
    Execs (copyHead src dst : PMStmt Sym k R) s r pos (2 * pos dst + 2 * pos src + 2)
      (.done r (Function.update pos dst (pos src))) := by
  have h1 := execs_resetHead (R := R) s dst r pos
  set pos1 := Function.update pos dst 0
  have hpos1_dst : pos1 dst = 0 := by simp [pos1]
  have hpos1_src : pos1 src = pos src := by simp [pos1, hne.symm]
  have h2 := execs_moveRightTo (R := R) s hne r pos1 (by omega) (by omega)
  have hup : Function.update pos1 dst (pos1 src) = Function.update pos dst (pos src) := by
    rw [hpos1_src]; exact Function.update_idem ..
  rw [hup, hpos1_dst, hpos1_src, Nat.sub_zero] at h2
  have hseq := execs_seq_done h1 h2
  have ht : (2 * pos dst + 1) + (2 * pos src + 1) = 2 * pos dst + 2 * pos src + 2 := by omega
  rwa [ht] at hseq

/-- Advance `dst` right by `pos b - pos a` using scratch head `tmp` (leaving `tmp` at `pos b`). -/
def advanceBy (dst a b tmp : Fin k) : PMStmt Sym k R :=
  .seq (copyHead a tmp)
    (.whileLoop (fun _ _ _ sames => !sames tmp b)
      (.seq (.move tmp .right) (.move dst .right)))

theorem execs_advanceBy (s : List Sym) {dst a b tmp : Fin k}
    (htmp_a : tmp ≠ a) (htmp_b : tmp ≠ b) (htmp_dst : tmp ≠ dst)
    (hdst_b : dst ≠ b)
    (r : R) (pos : Fin k → ℕ)
    (hab : pos a ≤ pos b) (hb : pos b ≤ s.length)
    (hdst_fit : pos dst + (pos b - pos a) ≤ s.length) :
    ∃ t ≤ 2 * pos tmp + 2 * pos a + 3 * (pos b - pos a) + 3,
      Execs (advanceBy dst a b tmp : PMStmt Sym k R) s r pos t
        (.done r (Function.update (Function.update pos tmp (pos b)) dst (pos dst + (pos b - pos a)))) := by
  have h1 := execs_copyHead (R := R) s htmp_a r pos (by omega)
  set pos1 := Function.update pos tmp (pos a)
  -- Loop invariant by induction on d = pos b - pos tmp
  have hloop : ∀ (d : ℕ) (p : Fin k → ℕ),
      p b - p tmp = d → p tmp ≤ p b → p b ≤ s.length → p dst + d ≤ s.length →
      Execs (.whileLoop (fun _ _ _ sames => !sames tmp b) (.seq (.move tmp .right) (.move dst .right)) : PMStmt Sym k R)
        s r p (3 * d + 1)
        (.done r (Function.update (Function.update p tmp (p b)) dst (p dst + d))) := by
    intro d
    induction d with
    | zero =>
        intro p hd hle hbl _
        have heq : p tmp = p b := by omega
        have hc : (!(decide (p tmp = p b))) = false := by simp [heq]
        have hup : Function.update (Function.update p tmp (p b)) dst (p dst + 0) = p := by
          funext j
          by_cases hjd : j = dst
          · subst hjd; simp
          · by_cases hjt : j = tmp
            · subst hjt; simp [hjd, heq]
            · simp [hjd, hjt]
        rw [hup]
        simpa using execs_while_false (body := (.seq (.move tmp .right) (.move dst .right) : PMStmt Sym k R))
          (s := s) (r := r) (pos := p) hc
    | succ d ih =>
        intro p hd hle hbl hfit
        have hlt : p tmp < p b := by omega
        have hc : (!(decide (p tmp = p b))) = true := by simp [Nat.ne_of_lt hlt]
        have hm1 := execs_move (R := R) s tmp .right r p
        set p1 := Function.update p tmp (Dir.right.apply s.length (p tmp))
        have hm2 := execs_move (R := R) s dst .right r p1
        set p2 := Function.update p1 dst (Dir.right.apply s.length (p1 dst))
        have hbody := execs_seq_done hm1 hm2
        have hp2_tmp : p2 tmp = p tmp + 1 := by
          simp [p2, p1, htmp_dst, Dir.apply, show p tmp < s.length by omega]
        have hp2_b : p2 b = p b := by simp [p2, p1, hdst_b.symm, htmp_b.symm]
        have hp2_dst : p2 dst = p dst + 1 := by
          simp [p2, p1, htmp_dst.symm, Dir.apply, show p dst < s.length by omega]
        have hrest := ih p2 (by omega) (by omega) (by omega) (by omega)
        have hup : Function.update (Function.update p2 tmp (p2 b)) dst (p2 dst + d) =
            Function.update (Function.update p tmp (p b)) dst (p dst + (d + 1)) := by
          funext j
          by_cases hjd : j = dst
          · subst hjd; simp [hp2_dst]; omega
          · by_cases hjt : j = tmp
            · subst hjt; simp [hjd, hp2_b]
            · simp [p2, p1, hjd, hjt]
        rw [hup] at hrest
        have hstep := execs_while_step hc hbody hrest (fun m => runCfg_done _ s m r _)
        have ht : 1 + (1 + 1) + (3 * d + 1) = 3 * (d + 1) + 1 := by omega
        rwa [ht] at hstep
  have h2 := hloop (pos b - pos a) pos1
    (by simp [pos1, htmp_b.symm]) (by simp [pos1, htmp_b.symm, hab])
    (by simp [pos1, htmp_b.symm, hb]) (by simp [pos1, htmp_dst.symm, hdst_fit])
  have hup2 : Function.update (Function.update pos1 tmp (pos1 b)) dst (pos1 dst + (pos b - pos a)) =
      Function.update (Function.update pos tmp (pos b)) dst (pos dst + (pos b - pos a)) := by
    funext j
    by_cases hjd : j = dst
    · subst hjd; simp [pos1, htmp_dst.symm]
    · by_cases hjt : j = tmp
      · subst hjt; simp [pos1, hjd, htmp_b.symm]
      · simp [pos1, hjd, hjt]
  rw [hup2] at h2
  exact ⟨_, by omega, execs_seq_done h1 h2⟩

/-- Advance head `h` right while `pred (s[pos h]?) = true`. -/
def advanceWhile (h : Fin k) (pred : Option Sym → Bool) : PMStmt Sym k R :=
  .whileLoop (fun _ syms _ _ => pred (syms h)) (.move h .right)

theorem execs_advanceWhile (s : List Sym) (h : Fin k) (pred : Option Sym → Bool)
    (hnone : pred none = false) (r : R) (pos : Fin k → ℕ)
    (q : ℕ) (hpq : pos h ≤ q) (hq : q ≤ s.length)
    (hmid : ∀ i, pos h ≤ i → i < q → pred s[i]? = true)
    (hend : pred s[q]? = false) :
    Execs (advanceWhile h pred : PMStmt Sym k R) s r pos (2 * (q - pos h) + 1)
      (.done r (Function.update pos h q)) := by
  generalize hd : q - pos h = d
  induction d generalizing pos with
  | zero =>
      have heq : pos h = q := by omega
      have hc : pred s[pos h]? = false := by rw [heq]; exact hend
      have hup : Function.update pos h q = pos := by
        funext j; by_cases hj : j = h
        · subst hj; simp [heq]
        · simp [hj]
      rw [hup]
      exact execs_while_false (body := (.move h .right : PMStmt Sym k R)) (s := s) (r := r) (pos := pos) hc
  | succ d ih =>
      have hlt : pos h < q := by omega
      have hc : pred s[pos h]? = true := hmid (pos h) (le_refl _) hlt
      have hbody := execs_move (R := R) s h .right r pos
      set pos1 := Function.update pos h (Dir.right.apply s.length (pos h))
      have hpos1 : pos1 h = pos h + 1 := by
        simp [pos1, Dir.apply, show pos h < s.length by omega]
      have hrest := ih pos1 (by omega) (fun i hi1 hi2 => hmid i (by omega) hi2) (by omega)
      have hup : Function.update pos1 h q = Function.update pos h q := Function.update_idem ..
      rw [hup] at hrest
      have hstep := execs_while_step hc hbody hrest (fun m => runCfg_done _ s m r _)
      have ht : 1 + 1 + (2 * d + 1) = 2 * (d + 1) + 1 := by omega
      rwa [ht] at hstep

/-- Compute `pos out = pos segStart + (pos rCur - pos rStart) * (pos cEnd - pos cStart) + (pos cCur - pos cStart)`. -/
def seekMatPos (out segStart rStart rCur cStart cEnd cCur tmp1 tmp2 : Fin k) : PMStmt Sym k R :=
  .seq (copyHead segStart out)
    (.seq (copyHead rStart tmp1)
      (.seq
        (.whileLoop (fun _ _ _ sames => !sames tmp1 rCur)
          (.seq (advanceBy out cStart cEnd tmp2) (.move tmp1 .right)))
        (advanceBy out cStart cCur tmp2)))

theorem execs_seekMatPos (s : List Sym)
    {out segStart rStart rCur cStart cEnd cCur tmp1 tmp2 : Fin k}
    (hout_seg : out ≠ segStart) (hout_rS : out ≠ rStart) (hout_rC : out ≠ rCur) (hout_cS : out ≠ cStart)
    (hout_cE : out ≠ cEnd) (hout_cC : out ≠ cCur) (hout_t1 : out ≠ tmp1) (hout_t2 : out ≠ tmp2)
    (ht1_rS : tmp1 ≠ rStart) (ht1_rC : tmp1 ≠ rCur) (ht1_cS : tmp1 ≠ cStart)
    (ht1_cE : tmp1 ≠ cEnd) (ht1_cC : tmp1 ≠ cCur) (ht1_t2 : tmp1 ≠ tmp2)
    (ht2_rC : tmp2 ≠ rCur) (ht2_cS : tmp2 ≠ cStart) (ht2_cE : tmp2 ≠ cEnd) (ht2_cC : tmp2 ≠ cCur)
    (r : R) (pos : Fin k → ℕ)
    (hseg : pos segStart ≤ s.length)
    (hr : pos rStart ≤ pos rCur) (hrC : pos rCur ≤ s.length)
    (hcE : pos cStart ≤ pos cEnd) (hcEL : pos cEnd ≤ s.length)
    (hcC : pos cStart ≤ pos cCur) (hcCL : pos cCur ≤ s.length)
    (hbound : pos segStart + (pos rCur - pos rStart) * (pos cEnd - pos cStart) + (pos cCur - pos cStart) ≤ s.length)
    (hpos_le : ∀ j, pos j ≤ s.length) :
    ∃ (t : ℕ) (p1 p2 : ℕ),
      t ≤ 15 * (s.length + 1) ^ 2 ∧
      p1 ≤ s.length ∧ p2 ≤ s.length ∧
      Execs (seekMatPos out segStart rStart rCur cStart cEnd cCur tmp1 tmp2 : PMStmt Sym k R) s r pos t
        (.done r (Function.update (Function.update (Function.update pos tmp2 p2) tmp1 p1) out
          (pos segStart + (pos rCur - pos rStart) * (pos cEnd - pos cStart) + (pos cCur - pos cStart)))) := by
  have h1 := execs_copyHead (R := R) s hout_seg r pos hseg
  set pos1 := Function.update pos out (pos segStart)
  have h2 := execs_copyHead (R := R) s ht1_rS r pos1 (by simp [pos1, hout_rS.symm]; omega)
  set pos2 := Function.update pos1 tmp1 (pos1 rStart)
  -- compose right-associated to match seekMatPos
  -- Inner while loop: advances out by (rCur - tmp1) * (cEnd - cStart)
  have hloop : ∀ (d : ℕ) (p : Fin k → ℕ),
      p rCur - p tmp1 = d → p tmp1 ≤ p rCur → p rCur ≤ s.length →
      p cStart ≤ p cEnd → p cEnd ≤ s.length →
      p out + d * (p cEnd - p cStart) ≤ s.length →
      (∀ j, p j ≤ s.length) →
      ∃ (tL : ℕ) (p2 : ℕ),
        tL ≤ d * (7 * s.length + 6) + 1 ∧ p2 ≤ s.length ∧
        Execs (.whileLoop (fun _ _ _ sames => !sames tmp1 rCur)
                (.seq (advanceBy out cStart cEnd tmp2) (.move tmp1 .right)) : PMStmt Sym k R)
          s r p tL
          (.done r (Function.update (Function.update (Function.update p tmp2 p2) tmp1 (p rCur)) out
            (p out + d * (p cEnd - p cStart)))) := by
    intro d
    induction d with
    | zero =>
        intro p hd hle _ _ _ _ hpL
        have heq : p tmp1 = p rCur := by omega
        have hc : (!(decide (p tmp1 = p rCur))) = false := by simp [heq]
        have hup : Function.update (Function.update (Function.update p tmp2 (p tmp2)) tmp1 (p rCur)) out (p out + 0 * (p cEnd - p cStart)) = p := by
          funext j
          by_cases hjo : j = out
          · subst hjo; simp
          · by_cases hjt1 : j = tmp1
            · subst hjt1; simp [hjo, heq]
            · by_cases hjt2 : j = tmp2
              · subst hjt2; simp [hjo, hjt1]
              · simp [hjo, hjt1, hjt2]
        refine ⟨1, p tmp2, by omega, hpL tmp2, ?_⟩
        rw [hup]
        exact execs_while_false (body := (.seq (advanceBy out cStart cEnd tmp2) (.move tmp1 .right) : PMStmt Sym k R)) hc
    | succ d ih =>
        intro p hd hle hrL hc1 hc2 hfit hpL
        have hlt : p tmp1 < p rCur := by omega
        have hc : (!(decide (p tmp1 = p rCur))) = true := by simp [Nat.ne_of_lt hlt]
        have hfit1 : p out + (p cEnd - p cStart) ≤ s.length := by
          have : (d + 1) * (p cEnd - p cStart) = d * (p cEnd - p cStart) + (p cEnd - p cStart) := by ring
          omega
        obtain ⟨ta, hta, hadv⟩ := execs_advanceBy (R := R) s ht2_cS ht2_cE hout_t2.symm hout_cE r p hc1 hc2 hfit1
        set q1 := Function.update (Function.update p tmp2 (p cEnd)) out (p out + (p cEnd - p cStart))
        have hm := execs_move (R := R) s tmp1 .right r q1
        set q2 := Function.update q1 tmp1 (Dir.right.apply s.length (q1 tmp1))
        have hbody := execs_seq_done hadv hm
        have hq2_t1 : q2 tmp1 = p tmp1 + 1 := by
          simp [q2, q1, hout_t1.symm, ht1_t2, Dir.apply, show p tmp1 < s.length by omega]
        have hq2_rC : q2 rCur = p rCur := by simp [q2, q1, ht1_rC.symm, hout_rC.symm, ht1_t2, ht2_rC.symm]
        have hq2_cS : q2 cStart = p cStart := by simp [q2, q1, ht1_cS.symm, hout_cS.symm, ht2_cS.symm]
        have hq2_cE : q2 cEnd = p cEnd := by simp [q2, q1, ht1_cE.symm, hout_cE.symm, ht2_cE.symm]
        have hq2_out : q2 out = p out + (p cEnd - p cStart) := by simp [q2, q1, hout_t1]
        have hq2_le : ∀ j, q2 j ≤ s.length := by
          intro j
          by_cases hj1 : j = tmp1
          · subst hj1; omega
          · by_cases hjo : j = out
            · subst hjo; omega
            · by_cases hj2 : j = tmp2
              · subst hj2; simp [q2, q1, hj1, hjo, hc2]
              · simp [q2, q1, hj1, hjo, hj2, hpL j]
        have hfit_next : q2 out + d * (q2 cEnd - q2 cStart) ≤ s.length := by
          rw [hq2_out, hq2_cE, hq2_cS]
          have : (d + 1) * (p cEnd - p cStart) = (p cEnd - p cStart) + d * (p cEnd - p cStart) := by ring
          omega
        obtain ⟨tR, p2, htR, hp2L, hrest⟩ := ih q2 (by omega) (by omega) (by omega) (by omega) (by omega) hfit_next hq2_le
        have hup : Function.update (Function.update (Function.update q2 tmp2 p2) tmp1 (q2 rCur)) out (q2 out + d * (q2 cEnd - q2 cStart)) =
            Function.update (Function.update (Function.update p tmp2 p2) tmp1 (p rCur)) out (p out + (d + 1) * (p cEnd - p cStart)) := by
          funext j
          by_cases hjo : j = out
          · subst hjo; simp [hq2_out, hq2_cE, hq2_cS]; ring
          · by_cases hj1 : j = tmp1
            · subst hj1; simp [hjo, hq2_rC]
            · by_cases hj2 : j = tmp2
              · subst hj2; simp [hjo, hj1]
              · simp [q2, q1, hjo, hj1, hj2]
        rw [hup] at hrest
        have hstep := execs_while_step hc hbody hrest (fun m => runCfg_done _ s m r _)
        have hta_le : ta ≤ 7 * s.length + 3 := by
          have := hpL tmp2; have := hpL cStart; have := hpL cEnd; omega
        refine ⟨1 + (ta + 1) + tR, p2, ?_, hp2L, hstep⟩
        have : (d + 1) * (7 * s.length + 6) + 1 = d * (7 * s.length + 6) + 1 + (7 * s.length + 6) := by ring
        omega
  have hpos2_rS : pos2 tmp1 = pos rStart := by
    simp [pos2, pos1, hout_rS.symm]
  have hpos2_le : ∀ j, pos2 j ≤ s.length := by
    intro j
    by_cases hj1 : j = tmp1
    · subst hj1; simp [pos2, pos1, hout_rS.symm]; omega
    · by_cases hjo : j = out
      · subst hjo; simp [pos2, pos1, hj1, hseg]
      · simp [pos2, pos1, hj1, hjo, hpos_le j]
  have hpos2_rC : pos2 rCur = pos rCur := by simp [pos2, pos1, ht1_rC.symm, hout_rC.symm]
  have hpos2_cS : pos2 cStart = pos cStart := by simp [pos2, pos1, ht1_cS.symm, hout_cS.symm]
  have hpos2_cE : pos2 cEnd = pos cEnd := by simp [pos2, pos1, ht1_cE.symm, hout_cE.symm]
  have hpos2_cC : pos2 cCur = pos cCur := by simp [pos2, pos1, ht1_cC.symm, hout_cC.symm]
  have hpos2_out : pos2 out = pos segStart := by simp [pos2, pos1, hout_t1]
  have hfitL : pos2 out + (pos rCur - pos rStart) * (pos2 cEnd - pos2 cStart) ≤ s.length := by
    rw [hpos2_out, hpos2_cE, hpos2_cS]; omega
  obtain ⟨tL, p2a, htL, hp2aL, hL⟩ := hloop (pos rCur - pos rStart) pos2
    (by omega) (by omega) (by omega) (by omega) (by omega) hfitL hpos2_le
  set pos3 := Function.update (Function.update (Function.update pos2 tmp2 p2a) tmp1 (pos2 rCur)) out
    (pos2 out + (pos rCur - pos rStart) * (pos2 cEnd - pos2 cStart))
  have hpos3_cS : pos3 cStart = pos cStart := by simp [pos3, hout_cS.symm, ht1_cS.symm, ht2_cS.symm, hpos2_cS]
  have hpos3_cC : pos3 cCur = pos cCur := by simp [pos3, hout_cC.symm, ht1_cC.symm, ht2_cC.symm, hpos2_cC]
  have hpos3_out : pos3 out = pos segStart + (pos rCur - pos rStart) * (pos cEnd - pos cStart) := by
    simp [pos3, hpos2_out, hpos2_cE, hpos2_cS]
  have hpos3_t2 : pos3 tmp2 = p2a := by simp [pos3, hout_t2.symm, ht1_t2.symm]
  obtain ⟨tC, htC, hC⟩ := execs_advanceBy (R := R) s ht2_cS ht2_cC hout_t2.symm hout_cC r pos3
    (by omega) (by omega) (by omega)
  have hseq := execs_seq_done h1 (execs_seq_done h2 (execs_seq_done hL hC))
  have hfinal : Function.update (Function.update pos3 tmp2 (pos3 cCur)) out (pos3 out + (pos3 cCur - pos3 cStart)) =
      Function.update (Function.update (Function.update pos tmp2 (pos cCur)) tmp1 (pos rCur)) out
        (pos segStart + (pos rCur - pos rStart) * (pos cEnd - pos cStart) + (pos cCur - pos cStart)) := by
    funext j
    by_cases hjo : j = out
    · subst hjo; simp [hpos3_out, hpos3_cC, hpos3_cS]
    · by_cases hj1 : j = tmp1
      · subst hj1; simp [pos3, hjo, ht1_t2, hpos2_rC]
      · by_cases hj2 : j = tmp2
        · subst hj2; simp [hjo, hj1, hpos3_cC]
        · simp [pos3, pos2, pos1, hjo, hj1, hj2]
  rw [hfinal] at hseq
  refine ⟨_, pos rCur, pos cCur, ?_, hrC, hcCL, hseq⟩
  have hle_out := hpos_le out
  have hle_t1 := hpos_le tmp1
  have hle_rS := hpos_le rStart
  have hL_bound : (pos rCur - pos rStart) * (7 * s.length + 6) ≤ s.length * (7 * s.length + 6) :=
    Nat.mul_le_mul_right _ (by omega)
  have hsq : s.length * (7 * s.length + 6) + 15 * s.length + 10 ≤ 15 * (s.length + 1) ^ 2 := by nlinarith
  have hpos1_t1 : pos1 tmp1 = pos tmp1 := by simp [pos1, hout_t1.symm]
  have hpos1_rS : pos1 rStart ≤ s.length := by simp [pos1, hout_rS.symm]; omega
  omega

end PMStmt

end SchaeferGraphRamseyPM

/-! ==================== ArrowingPi2P.lean ==================== -/


namespace SchaeferGraphRamseyPi2P

open CookPvsNP BudgetCoreExchange SchaeferGraphRamsey SchaeferGraphRamseyPM

/-! ## Part 1: Exact combinatorial `Σ₂ᵖ` characterization of `arrowingLanguageᶜ` and `strongArrowingLanguageᶜ` -/

abbrev EncSym := Option (GraphSymbol ⊕ Bool)

/-- Row-major indexing into a `List Bool` of length `r * c`. -/
def matGet (bits : List Bool) (c u v : ℕ) : Bool :=
  bits.getD (u * c + v) false

/-- Predicate that a `GraphSymbol` is a matrix bit (`edge` or `noEdge`). -/
def isBitSym : GraphSymbol → Bool
  | .edge => true
  | .noEdge => true
  | _ => false

/-- Bit value of a `GraphSymbol` (`edge` ↦ `true`, else `false`). -/
def symToBit : GraphSymbol → Bool
  | .edge => true
  | _ => false

/-- A single graph block `V^n ; M` is valid iff `|M| = n * n`, every symbol of `M` is a bit,
and `M` is irreflexive and symmetric. -/
def ValidGraphBlock (n : ℕ) (m : List GraphSymbol) : Prop :=
  m.length = n * n ∧
  (∀ b ∈ m, isBitSym b = true) ∧
  (∀ u < n, symToBit (m.getD (u * n + u) .noEdge) = false) ∧
  (∀ u < n, ∀ v < n, symToBit (m.getD (u * n + v) .noEdge) =
                     symToBit (m.getD (v * n + u) .noEdge))

/-- Build a `FiniteSimpleGraph` from a valid block `(n, m)`. -/
def graphOfBlock (n : ℕ) (m : List GraphSymbol) (h : ValidGraphBlock n m) : FiniteSimpleGraph where
  order := n
  edge := fun u v => symToBit (m.getD (u.val * n + v.val) .noEdge)
  edge_irrefl := fun u => h.2.2.1 u.val u.isLt
  edge_symm := fun u v => h.2.2.2 u.val u.isLt v.val v.isLt

theorem matrixCode_length (G : FiniteSimpleGraph) : (matrixCode G).length = G.order * G.order := by
  unfold matrixCode
  rw [List.length_flatten]
  simp only [List.map_ofFn, Function.comp_def, List.length_ofFn, List.sum_ofFn, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private theorem flatten_length_of_eq_len {α : Type} (L : List (List α)) (m : ℕ)
    (hL : ∀ l ∈ L, l.length = m) : L.flatten.length = L.length * m := by
  rw [List.length_flatten]
  induction L with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [ih (fun l hl => hL l (List.mem_cons_of_mem _ hl)), hL hd (List.mem_cons_self ..)]
    ring

private theorem flatten_getElem_of_eq_len {α : Type} (L : List (List α)) (m r c : ℕ)
    (hL : ∀ l ∈ L, l.length = m) (hr : r < L.length) (hc : c < m) :
    L.flatten[r * m + c]'(by rw [flatten_length_of_eq_len L m hL]; nlinarith) =
    (L[r]'hr)[c]'(by rw [hL _ (List.getElem_mem hr)]; exact hc) := by
  induction L generalizing r with
  | nil => simp at hr
  | cons hd tl ih =>
    have hhd : hd.length = m := hL hd (List.mem_cons_self ..)
    have htl : ∀ l ∈ tl, l.length = m := fun l hl => hL l (List.mem_cons_of_mem _ hl)
    cases r with
    | zero =>
      simp only [List.flatten_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      rw [List.getElem_append_left (by omega)]
    | succ r' =>
      simp only [List.flatten_cons, List.getElem_cons_succ]
      have hge : hd.length ≤ (r' + 1) * m + c := by rw [hhd, Nat.succ_mul]; omega
      rw [List.getElem_append_right hge]
      have hsub : (r' + 1) * m + c - hd.length = r' * m + c := by rw [hhd, Nat.succ_mul]; omega
      simp only [hsub]
      exact ih r' htl (by simpa using hr)

theorem matrixCode_getElem (G : FiniteSimpleGraph) (u v : Fin G.order) :
    (matrixCode G)[u.val * G.order + v.val]'(by rw [matrixCode_length]; nlinarith [u.isLt, v.isLt]) =
      if G.edge u v = true then GraphSymbol.edge else GraphSymbol.noEdge := by
  unfold matrixCode
  have hlen_all : ∀ l ∈ (List.ofFn fun r : Fin G.order =>
      List.ofFn fun c : Fin G.order =>
        if G.edge r c = true then GraphSymbol.edge else GraphSymbol.noEdge), l.length = G.order := by
    intro l hl; rw [List.mem_ofFn] at hl; obtain ⟨r, rfl⟩ := hl; simp
  have hres := flatten_getElem_of_eq_len _ G.order u.val v.val hlen_all (by simp [u.isLt]) v.isLt
  simpa using hres

theorem matrixCode_valid (G : FiniteSimpleGraph) : ValidGraphBlock G.order (matrixCode G) := by
  refine ⟨matrixCode_length G, ?_, ?_, ?_⟩
  · intro b hb
    unfold matrixCode at hb
    rw [List.mem_flatten] at hb
    obtain ⟨row, hrow, hbrow⟩ := hb
    rw [List.mem_ofFn] at hrow
    obtain ⟨u, rfl⟩ := hrow
    rw [List.mem_ofFn] at hbrow
    obtain ⟨v, rfl⟩ := hbrow
    split_ifs <;> rfl
  · intro u hu
    have hlt : u * G.order + u < (matrixCode G).length := by rw [matrixCode_length]; nlinarith
    rw [List.getD_eq_getElem _ _ hlt, matrixCode_getElem G ⟨u, hu⟩ ⟨u, hu⟩, G.edge_irrefl]
    rfl
  · intro u hu v hv
    have hlt1 : u * G.order + v < (matrixCode G).length := by rw [matrixCode_length]; nlinarith
    have hlt2 : v * G.order + u < (matrixCode G).length := by rw [matrixCode_length]; nlinarith
    rw [List.getD_eq_getElem _ _ hlt1, List.getD_eq_getElem _ _ hlt2,
        matrixCode_getElem G ⟨u, hu⟩ ⟨v, hv⟩, matrixCode_getElem G ⟨v, hv⟩ ⟨u, hu⟩, G.edge_symm]

theorem matrixCode_graphOfBlock (n : ℕ) (m : List GraphSymbol) (h : ValidGraphBlock n m) :
    matrixCode (graphOfBlock n m h) = m := by
  apply List.ext_getElem
  · rw [matrixCode_length, h.1]; rfl
  · intro idx hi1 hi2
    have hlen : (graphOfBlock n m h).order = n := rfl
    have hn : 0 < n := by
      by_contra h0; push Not at h0
      have : n = 0 := by omega
      subst this; simp [h.1] at hi2
    have hidx_lt : idx < n * n := by rw [← h.1]; exact hi2
    let u : Fin n := ⟨idx / n, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hidx_lt)⟩
    let v : Fin n := ⟨idx % n, Nat.mod_lt idx hn⟩
    have hidx : u.val * n + v.val = idx := by
      dsimp [u, v]; rw [mul_comm]; exact Nat.div_add_mod idx n
    have hget := matrixCode_getElem (graphOfBlock n m h) u v
    have hidx' : u.val * (graphOfBlock n m h).order + v.val = idx := hidx
    simp only [hidx'] at hget
    rw [hget]
    dsimp only [graphOfBlock]
    simp only [hidx, List.getD_eq_getElem _ _ hi2]
    have hbit := h.2.1 (m[idx]'hi2) (List.getElem_mem hi2)
    cases hm : m[idx]'hi2 <;> simp [hm, isBitSym, symToBit] at hbit ⊢

/-- A string `w` has valid triple syntax and blocks iff it equals `tripleCode I` for some `I`. -/
def ValidTripleDecomp (w : List GraphSymbol)
    (n0 : ℕ) (m0 : List GraphSymbol)
    (n1 : ℕ) (m1 : List GraphSymbol)
    (n2 : ℕ) (m2 : List GraphSymbol) : Prop :=
  w = (List.replicate n0 .vertex ++ .matrixSep :: m0) ++ [.itemSep] ++
      (List.replicate n1 .vertex ++ .matrixSep :: m1) ++ [.itemSep] ++
      (List.replicate n2 .vertex ++ .matrixSep :: m2) ∧
  ValidGraphBlock n0 m0 ∧ ValidGraphBlock n1 m1 ∧ ValidGraphBlock n2 m2

/-- Helper: splitting a list uniquely at the first non-vertex symbol. -/
private theorem replicate_vertex_matrixSep_inj {n₁ n₂ : ℕ} {r₁ r₂ : List GraphSymbol}
    (h : List.replicate n₁ .vertex ++ .matrixSep :: r₁ = List.replicate n₂ .vertex ++ .matrixSep :: r₂) :
    n₁ = n₂ ∧ r₁ = r₂ := by
  induction n₁ generalizing n₂ with
  | zero =>
    cases n₂ with
    | zero => simpa using h
    | succ n₂ => simp [List.replicate_succ] at h
  | succ n₁ ih =>
    cases n₂ with
    | zero => simp [List.replicate_succ] at h
    | succ n₂ =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨hn, hr⟩ := ih h
      exact ⟨by omega, hr⟩

/-- Helper: splitting a list uniquely at the first `itemSep` when prefix has only bit symbols. -/
private theorem bits_itemSep_inj {a₁ a₂ b₁ b₂ : List GraphSymbol}
    (ha₁ : ∀ x ∈ a₁, isBitSym x = true) (ha₂ : ∀ x ∈ a₂, isBitSym x = true)
    (h : a₁ ++ .itemSep :: b₁ = a₂ ++ .itemSep :: b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  induction a₁ generalizing a₂ with
  | nil =>
    cases a₂ with
    | nil => simpa using h
    | cons x xs =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      have hx := ha₂ x (List.mem_cons_self ..)
      rw [← h.1] at hx; simp [isBitSym] at hx
  | cons x xs ih =>
    cases a₂ with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      have hx := ha₁ x (List.mem_cons_self ..)
      rw [h.1] at hx; simp [isBitSym] at hx
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨hxs, hbs⟩ := ih (fun z hz => ha₁ z (List.mem_cons_of_mem _ hz))
        (fun z hz => ha₂ z (List.mem_cons_of_mem _ hz)) h.2
      exact ⟨by rw [h.1, hxs], hbs⟩

theorem validTripleDecomp_unique {w : List GraphSymbol}
    {n0 n1 n2 n0' n1' n2' : ℕ} {m0 m1 m2 m0' m1' m2' : List GraphSymbol}
    (h1 : ValidTripleDecomp w n0 m0 n1 m1 n2 m2)
    (h2 : ValidTripleDecomp w n0' m0' n1' m1' n2' m2') :
    n0 = n0' ∧ m0 = m0' ∧ n1 = n1' ∧ m1 = m1' ∧ n2 = n2' ∧ m2 = m2' := by
  have heq := h1.1.symm.trans h2.1
  simp only [List.append_assoc, List.cons_append, List.nil_append] at heq
  obtain ⟨hn0, hr0⟩ := replicate_vertex_matrixSep_inj heq
  obtain ⟨hm0, hr1⟩ := bits_itemSep_inj h1.2.1.2.1 h2.2.1.2.1 hr0
  obtain ⟨hn1, hr2⟩ := replicate_vertex_matrixSep_inj hr1
  obtain ⟨hm1, hr3⟩ := bits_itemSep_inj h1.2.2.1.2.1 h2.2.2.1.2.1 hr2
  obtain ⟨hn2, hm2⟩ := replicate_vertex_matrixSep_inj hr3
  exact ⟨hn0, hm0, hn1, hm1, hn2, hm2⟩

theorem tripleCode_decomp (I : RamseyInstance) :
    ValidTripleDecomp (tripleCode I)
      I.host.order (matrixCode I.host)
      I.redPattern.order (matrixCode I.redPattern)
      I.bluePattern.order (matrixCode I.bluePattern) :=
  ⟨rfl, matrixCode_valid I.host, matrixCode_valid I.redPattern, matrixCode_valid I.bluePattern⟩

theorem validTripleDecomp_length {w : List GraphSymbol}
    {n0 n1 n2 : ℕ} {m0 m1 m2 : List GraphSymbol}
    (h : ValidTripleDecomp w n0 m0 n1 m1 n2 m2) :
    w.length = n0 + 1 + n0 * n0 + 1 + n1 + 1 + n1 * n1 + 1 + n2 + 1 + n2 * n2 := by
  rw [h.1]
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil,
    h.2.1.1, h.2.2.1.1, h.2.2.2.1]
  omega

/-- Valid symmetric coloring `y` for host order `n0`. -/
def ValidColoring (n0 : ℕ) (y : List Bool) : Prop :=
  y.length = n0 * n0 ∧
  ∀ u < n0, ∀ v < n0, matGet y n0 u v = matGet y n0 v u

/-- Valid injection indicator matrix `z'` of size `np * n0` encoding `f : Fin np → Fin n0`,
which is a monochromatic (induced if `strong`) copy of pattern `(np, mp)` in `(n0, m0, y)` of color `col`. -/
def ZIsCopy (strong : Bool) (n0 : ℕ) (m0 : List GraphSymbol) (np : ℕ) (mp : List GraphSymbol)
    (y : List Bool) (col : Bool) (z : List Bool) : Prop :=
  ∃ z' : List Bool,
    z = col :: z' ∧
    z'.length = np * n0 ∧
    (∀ u < np, ∃! v, v < n0 ∧ matGet z' n0 u v = true) ∧
    (∀ v < n0, ∀ u₁ < np, ∀ u₂ < np, matGet z' n0 u₁ v = true → matGet z' n0 u₂ v = true → u₁ = u₂) ∧
    (∀ u₁ < np, ∀ u₂ < np, ∀ v₁ < n0, ∀ v₂ < n0,
      matGet z' n0 u₁ v₁ = true → matGet z' n0 u₂ v₂ = true →
      (symToBit (mp.getD (u₁ * np + u₂) .noEdge) = true →
        symToBit (m0.getD (v₁ * n0 + v₂) .noEdge) = true ∧ matGet y n0 v₁ v₂ = col) ∧
      (strong = true → symToBit (mp.getD (u₁ * np + u₂) .noEdge) = false →
        symToBit (m0.getD (v₁ * n0 + v₂) .noEdge) = false))

/-- The exact `Σ₂ᵖ` checking relation `CheckRel strong w y z`. -/
def CheckRel (strong : Bool) (w : List GraphSymbol) (y z : List Bool) : Prop :=
  ∀ n0 m0 n1 m1 n2 m2,
    ValidTripleDecomp w n0 m0 n1 m1 n2 m2 →
    ValidColoring n0 y ∧
    ¬ ZIsCopy strong n0 m0 n1 m1 y true z ∧
    ¬ ZIsCopy strong n0 m0 n2 m2 y false z

/-- Encoding a symmetric coloring as a row-major `List Bool` of length `n0 * n0`. -/
def encodeColoring (F : FiniteSimpleGraph) (c : Fin F.order → Fin F.order → Bool) : List Bool :=
  (List.ofFn fun u : Fin F.order => List.ofFn fun v : Fin F.order => c u v).flatten

/-- Encoding an injection `f : Fin P.order → Fin F.order` as a `col :: (P.order * F.order)` indicator list. -/
def encodeInjection (F P : FiniteSimpleGraph) (f : Fin P.order → Fin F.order) (col : Bool) : List Bool :=
  col :: (List.ofFn fun u : Fin P.order => List.ofFn fun v : Fin F.order => decide (f u = v)).flatten

private theorem flatten_ofFn_length {r c : ℕ} (g : Fin r → Fin c → Bool) :
    ((List.ofFn fun u : Fin r => List.ofFn fun v : Fin c => g u v).flatten).length = r * c := by
  rw [List.length_flatten]
  simp only [List.map_ofFn, Function.comp_def, List.length_ofFn, List.sum_ofFn, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private theorem flatten_ofFn_getD {r c : ℕ} (g : Fin r → Fin c → Bool) (u : Fin r) (v : Fin c) :
    matGet ((List.ofFn fun i : Fin r => List.ofFn fun j : Fin c => g i j).flatten) c u.val v.val = g u v := by
  unfold matGet
  have hlt : u.val * c + v.val < ((List.ofFn fun i : Fin r => List.ofFn fun j : Fin c => g i j).flatten).length := by
    rw [flatten_ofFn_length]; nlinarith [u.isLt, v.isLt]
  rw [List.getD_eq_getElem _ _ hlt]
  have hL : ∀ l ∈ (List.ofFn fun i : Fin r => List.ofFn fun j : Fin c => g i j), l.length = c := by
    intro l hl; rw [List.mem_ofFn] at hl; obtain ⟨i, rfl⟩ := hl; simp
  have hres := flatten_getElem_of_eq_len _ c u.val v.val hL (by simp [u.isLt]) v.isLt
  simpa using hres

private theorem zIsCopy_iff_hasCopy (strong : Bool) (F P : FiniteSimpleGraph)
    (c : Fin F.order → Fin F.order → Bool) (y : List Bool)
    (hy : ∀ u v : Fin F.order, matGet y F.order u.val v.val = c u v)
    (col : Bool) :
    (∃ z : List Bool, z.length ≤ 1 + P.order * F.order ∧
      ZIsCopy strong F.order (matrixCode F) P.order (matrixCode P) y col z) ↔
    (if strong then HasInducedColorCopy F P c col else HasColorCopy F P c col) := by
  have hFedge : ∀ u v : Fin F.order,
      symToBit ((matrixCode F).getD (u.val * F.order + v.val) .noEdge) = F.edge u v := by
    intro u v
    have hlt : u.val * F.order + v.val < (matrixCode F).length := by
      rw [matrixCode_length]; nlinarith [u.isLt, v.isLt]
    rw [List.getD_eq_getElem _ _ hlt, matrixCode_getElem F u v]
    cases F.edge u v <;> rfl
  have hPedge : ∀ u v : Fin P.order,
      symToBit ((matrixCode P).getD (u.val * P.order + v.val) .noEdge) = P.edge u v := by
    intro u v
    have hlt : u.val * P.order + v.val < (matrixCode P).length := by
      rw [matrixCode_length]; nlinarith [u.isLt, v.isLt]
    rw [List.getD_eq_getElem _ _ hlt, matrixCode_getElem P u v]
    cases P.edge u v <;> rfl
  constructor
  · rintro ⟨z, _, z', rfl, hzlen, hrow, hcol, hpres⟩
    classical
    let f : Fin P.order → Fin F.order := fun u =>
      ⟨Classical.choose (hrow u.val u.isLt), (Classical.choose_spec (hrow u.val u.isLt)).1.1⟩
    have hf_true : ∀ u : Fin P.order, matGet z' F.order u.val (f u).val = true := fun u =>
      (Classical.choose_spec (hrow u.val u.isLt)).1.2
    have hfinj : Function.Injective f := by
      intro u₁ u₂ heq
      have h1 := hf_true u₁
      have h2 := hf_true u₂
      rw [heq] at h1
      exact Fin.ext (hcol (f u₂).val (f u₂).isLt u₁.val u₁.isLt u₂.val u₂.isLt h1 h2)
    cases strong
    · refine ⟨f, hfinj, fun u v huv => ?_⟩
      have hp := (hpres u.val u.isLt v.val v.isLt (f u).val (f u).isLt (f v).val (f v).isLt
        (hf_true u) (hf_true v)).1
      rw [hPedge u v, hFedge (f u) (f v), hy (f u) (f v)] at hp
      exact hp huv
    · refine ⟨f, hfinj, fun u v => ?_⟩
      have hp := hpres u.val u.isLt v.val v.isLt (f u).val (f u).isLt (f v).val (f v).isLt
        (hf_true u) (hf_true v)
      rw [hPedge u v, hFedge (f u) (f v), hy (f u) (f v)] at hp
      refine ⟨⟨fun h1 => (hp.1 h1).1, fun h2 => ?_⟩, fun h1 => (hp.1 h1).2⟩
      cases hpe : P.edge u v
      · have := hp.2 rfl hpe; rw [this] at h2; cases h2
      · rfl
  · intro hcopy
    have hex : ∃ f : Fin P.order → Fin F.order, Function.Injective f ∧
        ∀ u v, (P.edge u v = true → F.edge (f u) (f v) = true ∧ c (f u) (f v) = col) ∧
          (strong = true → P.edge u v = false → F.edge (f u) (f v) = false) := by
      cases strong
      · rcases hcopy with ⟨f, hfinj, hfe⟩
        exact ⟨f, hfinj, fun u v => ⟨hfe u v, fun h => by cases h⟩⟩
      · rcases hcopy with ⟨f, hfinj, hfe⟩
        refine ⟨f, hfinj, fun u v => ⟨fun h1 => ⟨(hfe u v).1.mp h1, (hfe u v).2 h1⟩, fun _ h0 => ?_⟩⟩
        cases hfv : F.edge (f u) (f v)
        · rfl
        · have := (hfe u v).1.mpr hfv; rw [this] at h0; cases h0
    rcases hex with ⟨f, hfinj, hfe⟩
    refine ⟨encodeInjection F P f col, ?_, ?_⟩
    · simp only [encodeInjection, List.length_cons, flatten_ofFn_length]; omega
    · refine ⟨(List.ofFn fun u : Fin P.order => List.ofFn fun v : Fin F.order => decide (f u = v)).flatten,
        rfl, flatten_ofFn_length _, ?_, ?_, ?_⟩
      · intro u hu
        refine ⟨(f ⟨u, hu⟩).val, ⟨(f ⟨u, hu⟩).isLt, ?_⟩, ?_⟩
        · rw [flatten_ofFn_getD (fun i j => decide (f i = j)) ⟨u, hu⟩ (f ⟨u, hu⟩)]; simp
        · rintro v ⟨hv, htv⟩
          rw [flatten_ofFn_getD (fun i j => decide (f i = j)) ⟨u, hu⟩ ⟨v, hv⟩] at htv
          simp only [decide_eq_true_eq] at htv
          exact (congrArg Fin.val htv).symm
      · intro v hv u₁ hu₁ u₂ hu₂ h1 h2
        rw [flatten_ofFn_getD (fun i j => decide (f i = j)) ⟨u₁, hu₁⟩ ⟨v, hv⟩] at h1
        rw [flatten_ofFn_getD (fun i j => decide (f i = j)) ⟨u₂, hu₂⟩ ⟨v, hv⟩] at h2
        simp only [decide_eq_true_eq] at h1 h2
        exact congrArg Fin.val (hfinj (h1.trans h2.symm))
      · intro u₁ hu₁ u₂ hu₂ v₁ hv₁ v₂ hv₂ h1 h2
        rw [flatten_ofFn_getD (fun i j => decide (f i = j)) ⟨u₁, hu₁⟩ ⟨v₁, hv₁⟩] at h1
        rw [flatten_ofFn_getD (fun i j => decide (f i = j)) ⟨u₂, hu₂⟩ ⟨v₂, hv₂⟩] at h2
        simp only [decide_eq_true_eq] at h1 h2
        have eq1 : f ⟨u₁, hu₁⟩ = ⟨v₁, hv₁⟩ := h1
        have eq2 : f ⟨u₂, hu₂⟩ = ⟨v₂, hv₂⟩ := h2
        rw [hPedge ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩, hFedge ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩, hy ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩, ← eq1, ← eq2]
        exact hfe ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩

theorem lang_compl_iff_sigma2 (strong : Bool) (w : List GraphSymbol) :
    w ∈ (if strong then strongArrowingLanguage else arrowingLanguage)ᶜ ↔
    ∃ y : List Bool, y.length ≤ w.length ^ 1 ∧
      ∀ z : List Bool, z.length ≤ w.length ^ 1 → CheckRel strong w y z := by
  by_cases hvalid : ∃ I : RamseyInstance, w = tripleCode I
  · obtain ⟨I, rfl⟩ := hvalid
    have hdecomp := tripleCode_decomp I
    have hwlen := validTripleDecomp_length hdecomp
    have hF2 : I.host.order * I.host.order ≤ (tripleCode I).length := by omega
    have hGF : 1 + I.redPattern.order * I.host.order ≤ (tripleCode I).length := by
      have : 2 * (I.redPattern.order * I.host.order) ≤
          I.redPattern.order * I.redPattern.order + I.host.order * I.host.order := by
        zify; nlinarith [sq_nonneg ((I.redPattern.order : ℤ) - (I.host.order : ℤ))]
      omega
    have hHF : 1 + I.bluePattern.order * I.host.order ≤ (tripleCode I).length := by
      have : 2 * (I.bluePattern.order * I.host.order) ≤
          I.bluePattern.order * I.bluePattern.order + I.host.order * I.host.order := by
        zify; nlinarith [sq_nonneg ((I.bluePattern.order : ℤ) - (I.host.order : ℤ))]
      omega
    -- Unfold membership in complement
    have hmem_iff : tripleCode I ∈ (if strong then strongArrowingLanguage else arrowingLanguage)ᶜ ↔
        ∃ c, IsTwoColoring I.host c ∧
          ¬ (if strong then HasInducedColorCopy I.host I.redPattern c true else HasColorCopy I.host I.redPattern c true) ∧
          ¬ (if strong then HasInducedColorCopy I.host I.bluePattern c false else HasColorCopy I.host I.bluePattern c false) := by
      have huniq : ∀ I' : RamseyInstance, tripleCode I = tripleCode I' →
          I'.host = I.host ∧ I'.redPattern = I.redPattern ∧ I'.bluePattern = I.bluePattern := by
        intro I' heq
        have hd' : ValidTripleDecomp (tripleCode I)
            I'.host.order (matrixCode I'.host)
            I'.redPattern.order (matrixCode I'.redPattern)
            I'.bluePattern.order (matrixCode I'.bluePattern) := by rw [heq]; exact tripleCode_decomp I'
        obtain ⟨hn0, hm0, hn1, hm1, hn2, hm2⟩ := validTripleDecomp_unique hdecomp hd'
        have hgeq : ∀ G₁ G₂ : FiniteSimpleGraph, G₁.order = G₂.order → matrixCode G₁ = matrixCode G₂ → G₁ = G₂ := by
          intro G₁ G₂ ho hm
          cases G₁ with | mk o1 e1 i1 s1 =>
          cases G₂ with | mk o2 e2 i2 s2 =>
          dsimp at ho; subst ho
          congr 1; funext u v
          have h1 := matrixCode_getElem ⟨o1, e1, i1, s1⟩ u v
          have h2 := matrixCode_getElem ⟨o1, e2, i2, s2⟩ u v
          have hget : (matrixCode ⟨o1, e1, i1, s1⟩)[u.val * o1 + v.val]'(by rw [matrixCode_length]; nlinarith [u.isLt, v.isLt]) =
                      (matrixCode ⟨o1, e2, i2, s2⟩)[u.val * o1 + v.val]'(by rw [matrixCode_length]; nlinarith [u.isLt, v.isLt]) := by
            simp [hm]
          rw [h1, h2] at hget
          cases he1 : e1 u v <;> cases he2 : e2 u v <;> simp [he1, he2] at hget ⊢
        exact ⟨(hgeq _ _ hn0 hm0).symm, (hgeq _ _ hn1 hm1).symm, (hgeq _ _ hn2 hm2).symm⟩
      cases strong
      · simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_compl_iff, arrowingLanguage, Set.mem_ofPred_eq]
        constructor
        · intro hnot
          have hnotA : ¬ Arrows I.host I.redPattern I.bluePattern := fun hA => hnot ⟨I, rfl, hA⟩
          unfold Arrows at hnotA; push Not at hnotA
          obtain ⟨c, hc, h1, h2⟩ := hnotA
          exact ⟨c, hc, h1, h2⟩
        · rintro ⟨c, hc, h1, h2⟩ ⟨I', heq, hA⟩
          obtain ⟨hF, hG, hH⟩ := huniq I' heq
          rw [hF, hG, hH] at hA
          rcases hA c hc with hr | hb
          · exact h1 hr
          · exact h2 hb
      · simp only [↓reduceIte, Set.mem_compl_iff, strongArrowingLanguage, Set.mem_ofPred_eq]
        constructor
        · intro hnot
          have hnotA : ¬ StronglyArrows I.host I.redPattern I.bluePattern := fun hA => hnot ⟨I, rfl, hA⟩
          unfold StronglyArrows at hnotA; push Not at hnotA
          obtain ⟨c, hc, h1, h2⟩ := hnotA
          exact ⟨c, hc, h1, h2⟩
        · rintro ⟨c, hc, h1, h2⟩ ⟨I', heq, hA⟩
          obtain ⟨hF, hG, hH⟩ := huniq I' heq
          rw [hF, hG, hH] at hA
          rcases hA c hc with hr | hb
          · exact h1 hr
          · exact h2 hb
    rw [hmem_iff]
    constructor
    · rintro ⟨c, hc, hnoR, hnoB⟩
      let y := encodeColoring I.host c
      have hylen : y.length = I.host.order * I.host.order := flatten_ofFn_length _
      have hyget : ∀ u v : Fin I.host.order, matGet y I.host.order u.val v.val = c u v :=
        fun u v => flatten_ofFn_getD c u v
      refine ⟨y, by rw [pow_one, hylen]; exact hF2, ?_⟩
      intro z hz n0 m0 n1 m1 n2 m2 hd
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := validTripleDecomp_unique hdecomp hd
      refine ⟨⟨hylen, fun u hu v hv => by
        rw [hyget ⟨u, hu⟩ ⟨v, hv⟩, hyget ⟨v, hv⟩ ⟨u, hu⟩, hc]⟩, ?_, ?_⟩
      · intro hcopy
        have hzl : z.length ≤ 1 + I.redPattern.order * I.host.order := by
          rcases hcopy with ⟨z', rfl, hz'l, _⟩; simp [hz'l]
        exact hnoR ((zIsCopy_iff_hasCopy strong I.host I.redPattern c y hyget true).mp ⟨z, hzl, hcopy⟩)
      · intro hcopy
        have hzl : z.length ≤ 1 + I.bluePattern.order * I.host.order := by
          rcases hcopy with ⟨z', rfl, hz'l, _⟩; simp [hz'l]
        exact hnoB ((zIsCopy_iff_hasCopy strong I.host I.bluePattern c y hyget false).mp ⟨z, hzl, hcopy⟩)
    · rintro ⟨y, _, hcheck⟩
      have h0 := hcheck [] (by simp) _ _ _ _ _ _ hdecomp
      let c : Fin I.host.order → Fin I.host.order → Bool := fun u v => matGet y I.host.order u.val v.val
      have hc : IsTwoColoring I.host c := fun u v => h0.1.2 u.val u.isLt v.val v.isLt
      refine ⟨c, hc, ?_, ?_⟩
      · intro hcopy
        obtain ⟨z, hzl, hz⟩ := (zIsCopy_iff_hasCopy strong I.host I.redPattern c y (fun _ _ => rfl) true).mpr hcopy
        exact (hcheck z (by rw [pow_one]; omega) _ _ _ _ _ _ hdecomp).2.1 hz
      · intro hcopy
        obtain ⟨z, hzl, hz⟩ := (zIsCopy_iff_hasCopy strong I.host I.bluePattern c y (fun _ _ => rfl) false).mpr hcopy
        exact (hcheck z (by rw [pow_one]; omega) _ _ _ _ _ _ hdecomp).2.2 hz
  · -- w is NOT a valid tripleCode I -> w is in complement, and y = [] satisfies CheckRel vacuously!
    have hnot_decomp : ∀ n0 m0 n1 m1 n2 m2, ¬ ValidTripleDecomp w n0 m0 n1 m1 n2 m2 := by
      intro n0 m0 n1 m1 n2 m2 hd
      let F := graphOfBlock n0 m0 hd.2.1
      let G := graphOfBlock n1 m1 hd.2.2.1
      let H := graphOfBlock n2 m2 hd.2.2.2
      apply hvalid
      refine ⟨⟨F, G, H⟩, ?_⟩
      rw [hd.1]
      unfold tripleCode graphCode
      rw [matrixCode_graphOfBlock n0 m0 hd.2.1,
          matrixCode_graphOfBlock n1 m1 hd.2.2.1,
          matrixCode_graphOfBlock n2 m2 hd.2.2.2]
      rfl
    constructor
    · intro _
      exact ⟨[], by simp, fun z _ n0 m0 n1 m1 n2 m2 hd => (hnot_decomp n0 m0 n1 m1 n2 m2 hd).elim⟩
    · intro _
      cases strong
      · simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_compl_iff, arrowingLanguage, Set.mem_ofPred_eq]
        rintro ⟨I, rfl, _⟩; exact hvalid ⟨I, rfl⟩
      · simp only [↓reduceIte, Set.mem_compl_iff, strongArrowingLanguage, Set.mem_ofPred_eq]
        rintro ⟨I, rfl, _⟩; exact hvalid ⟨I, rfl⟩

/-- Reduction of both `arrowing_in_pi2` and `strongArrowing_in_pi2` to `checkLang₂ (CheckRel strong) ∈ P`. -/
theorem arrowing_in_pi2_of_checkLang
    (hP : checkLang₂ (CheckRel false) ∈ CookPvsNP.P EncSym) :
    arrowingLanguage ∈ Pi2P GraphSymbol :=
  ⟨Bool, inferInstance, inferInstance, CheckRel false, 1, hP, lang_compl_iff_sigma2 false⟩

theorem strongArrowing_in_pi2_of_checkLang
    (hP : checkLang₂ (CheckRel true) ∈ CookPvsNP.P EncSym) :
    strongArrowingLanguage ∈ Pi2P GraphSymbol :=
  ⟨Bool, inferInstance, inferInstance, CheckRel true, 1, hP, lang_compl_iff_sigma2 true⟩

end SchaeferGraphRamseyPi2P

/-! ==================== CheckRelPM.lean ==================== -/


namespace SchaeferGraphRamseyCheck

open CookPvsNP BudgetCoreExchange SchaeferGraphRamsey SchaeferGraphRamseyPM SchaeferGraphRamseyPi2P

theorem haltsWithin_mono {Sym : Type} {k : ℕ} (M : PointerMachine Sym k) (s : List Sym)
    {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) (h : M.HaltsWithin t₁ s) : M.HaltsWithin t₂ s := by
  have hfix : ∀ d, (M.run s (t₁ + d)).1 = (M.run s t₁).1 := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
        rw [← Nat.add_assoc]
        have hs : M.run s (t₁ + d + 1) = M.step s (M.run s (t₁ + d)) := Function.iterate_succ_apply' _ _ _
        rw [hs]
        have hh : M.IsHalting (M.run s (t₁ + d)).1 := by rw [ih]; exact h
        rw [PointerMachine.step, if_pos hh, ih]
  have heq : t₂ = t₁ + (t₂ - t₁) := by omega
  rw [PointerMachine.HaltsWithin, heq, hfix (t₂ - t₁)]
  exact h

/-! ## Helper predicates on `Option EncSym` -/

def isInl : Option EncSym → Bool
  | some (some (.inl _)) => true
  | _ => false

def isInr : Option EncSym → Bool
  | some (some (.inr _)) => true
  | _ => false

def isSep : Option EncSym → Bool
  | some none => true
  | _ => false

def isVertexSym : Option EncSym → Bool
  | some (some (.inl .vertex)) => true
  | _ => false

def isMatSepSym : Option EncSym → Bool
  | some (some (.inl .matrixSep)) => true
  | _ => false

def isBitEnc : Option EncSym → Bool
  | some (some (.inl .edge)) => true
  | some (some (.inl .noEdge)) => true
  | _ => false

def isItemSepSym : Option EncSym → Bool
  | some (some (.inl .itemSep)) => true
  | _ => false

def encBit : Option EncSym → Bool
  | some (some (.inl .edge)) => true
  | some (some (.inr true)) => true
  | _ => false

def notItemSepOrEnd : Option EncSym → Bool
  | none => false
  | some (some (.inl .itemSep)) => false
  | _ => true

def notSepOrEnd : Option EncSym → Bool
  | none => false
  | some none => false
  | _ => true

/-! ## Part 1: Format decomposition (`s = w # y # z`) -/

def FormatDecomp (s : List EncSym) (w : List GraphSymbol) (y z : List Bool) : Prop :=
  s = w.map (some ∘ Sum.inl) ++ none :: (y.map (some ∘ Sum.inr) ++ none :: z.map (some ∘ Sum.inr))

def IsFormatted (s : List EncSym) : Prop :=
  ∃ w y z, FormatDecomp s w y z

/-- Unique splitting of `s` at the first `none` separator. -/
theorem formatDecomp_unique {s : List EncSym} {w₁ w₂ : List GraphSymbol} {y₁ y₂ z₁ z₂ : List Bool}
    (h1 : FormatDecomp s w₁ y₁ z₁) (h2 : FormatDecomp s w₂ y₂ z₂) :
    w₁ = w₂ ∧ y₁ = y₂ ∧ z₁ = z₂ := by
  have heq := h1.symm.trans h2
  have split1 : ∀ (a₁ a₂ : List GraphSymbol) (r₁ r₂ : List EncSym),
      a₁.map (some ∘ Sum.inl) ++ none :: r₁ = a₂.map (some ∘ Sum.inl) ++ none :: r₂ →
      a₁ = a₂ ∧ r₁ = r₂ := by
    intro a₁
    induction a₁ with
    | nil =>
        intro a₂ r₁ r₂ h
        cases a₂ with
        | nil => simpa using h
        | cons x xs => simp at h
    | cons x xs ih =>
        intro a₂ r₁ r₂ h
        cases a₂ with
        | nil => simp at h
        | cons y ys =>
            simp only [List.map_cons, List.cons_append, List.cons.injEq, Function.comp_apply,
              Option.some.injEq, Sum.inl.injEq] at h
            obtain ⟨hxs, hr⟩ := ih ys r₁ r₂ h.2
            exact ⟨by rw [h.1, hxs], hr⟩
  have split2 : ∀ (a₁ a₂ : List Bool) (r₁ r₂ : List EncSym),
      a₁.map (some ∘ Sum.inr) ++ none :: r₁ = a₂.map (some ∘ Sum.inr) ++ none :: r₂ →
      a₁ = a₂ ∧ r₁ = r₂ := by
    intro a₁
    induction a₁ with
    | nil =>
        intro a₂ r₁ r₂ h
        cases a₂ with
        | nil => simpa using h
        | cons x xs => simp at h
    | cons x xs ih =>
        intro a₂ r₁ r₂ h
        cases a₂ with
        | nil => simp at h
        | cons y ys =>
            simp only [List.map_cons, List.cons_append, List.cons.injEq, Function.comp_apply,
              Option.some.injEq, Sum.inr.injEq] at h
            obtain ⟨hxs, hr⟩ := ih ys r₁ r₂ h.2
            exact ⟨by rw [h.1, hxs], hr⟩
  have map_inr_inj : Function.Injective (List.map (some ∘ Sum.inr : Bool → EncSym)) :=
    List.map_injective_iff.mpr fun a b h => by simpa using h
  obtain ⟨hw, hr1⟩ := split1 w₁ w₂ _ _ heq
  obtain ⟨hy, hr2⟩ := split2 y₁ y₂ _ _ hr1
  exact ⟨hw, hy, map_inr_inj hr2⟩

/-- Helper: scanning rightward with `advanceWhile` finds the exact first index where `pred` fails. -/
theorem exists_first_false (s : List EncSym) (pred : Option EncSym → Bool)
    (hnone : pred none = false) (p : ℕ) (hp : p ≤ s.length) :
    ∃ q, p ≤ q ∧ q ≤ s.length ∧ (∀ i, p ≤ i → i < q → pred s[i]? = true) ∧ pred s[q]? = false := by
  generalize hd : s.length - p = d
  induction d generalizing p with
  | zero =>
      have hpL : p = s.length := by omega
      refine ⟨s.length, by omega, le_refl _, fun i hi1 hi2 => by omega, ?_⟩
      rw [List.getElem?_eq_none (le_refl _)]; exact hnone
  | succ d ih =>
      by_cases hcur : pred s[p]? = true
      · obtain ⟨q, hq1, hq2, hmid, hend⟩ := ih (p + 1) (by omega) (by omega)
        refine ⟨q, by omega, hq2, fun i hi1 hi2 => ?_, hend⟩
        by_cases hi : i = p
        · subst hi; exact hcur
        · exact hmid i (by omega) hi2
      · have hf : pred s[p]? = false := Bool.eq_false_iff.mpr hcur
        exact ⟨p, le_refl _, hp, fun i hi1 hi2 => by omega, hf⟩

/-- 1-head `PMStmt` deciding `IsFormatted`. -/
def stmtFormat : PMStmt EncSym 1 Unit :=
  .seq (PMStmt.advanceWhile 0 isInl)
    (.ite (fun _ syms _ _ => isSep (syms 0))
      (.seq (.move 0 .right)
        (.seq (PMStmt.advanceWhile 0 isInr)
          (.ite (fun _ syms _ _ => isSep (syms 0))
            (.seq (.move 0 .right)
              (.seq (PMStmt.advanceWhile 0 isInr)
                (.ite (fun _ syms _ _ => (syms 0).isNone) .accept .reject)))
            .reject)))
      .reject)

def M_format : PointerMachine EncSym 1 := stmtFormat.toPM ()

/-- Recovering a mapped list from an index slice `[a, b)` where every element satisfies `isInl`. -/
private theorem slice_inl_eq (s : List EncSym) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ s.length)
    (h : ∀ i, a ≤ i → i < b → isInl s[i]? = true) :
    ∃ w : List GraphSymbol, w.length = b - a ∧
      (s.drop a).take (b - a) = w.map (some ∘ Sum.inl) := by
  generalize hd : b - a = d
  induction d generalizing a with
  | zero => exact ⟨[], by simp⟩
  | succ d ih =>
      have ha : a < s.length := by omega
      have hcur := h a (le_refl _) (by omega)
      rw [List.getElem?_eq_getElem ha] at hcur
      cases hval : s[a] with
      | none => rw [hval] at hcur; simp [isInl] at hcur
      | some e =>
          cases e with
          | inr _ => rw [hval] at hcur; simp [isInl] at hcur
          | inl g =>
              obtain ⟨ws, hlen, hslice⟩ := ih (a + 1) (by omega) (fun i h1 h2 => h i (by omega) h2) (by omega)
              refine ⟨g :: ws, by simp [hlen], ?_⟩
              have hdrop : s.drop a = s[a] :: s.drop (a + 1) := List.drop_eq_getElem_cons ha
              rw [hdrop, hval, List.take_succ_cons, hslice]
              rfl

private theorem slice_inr_eq (s : List EncSym) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ s.length)
    (h : ∀ i, a ≤ i → i < b → isInr s[i]? = true) :
    ∃ y : List Bool, y.length = b - a ∧
      (s.drop a).take (b - a) = y.map (some ∘ Sum.inr) := by
  generalize hd : b - a = d
  induction d generalizing a with
  | zero => exact ⟨[], by simp⟩
  | succ d ih =>
      have ha : a < s.length := by omega
      have hcur := h a (le_refl _) (by omega)
      rw [List.getElem?_eq_getElem ha] at hcur
      cases hval : s[a] with
      | none => rw [hval] at hcur; simp [isInr] at hcur
      | some e =>
          cases e with
          | inl _ => rw [hval] at hcur; simp [isInr] at hcur
          | inr c =>
              obtain ⟨ys, hlen, hslice⟩ := ih (a + 1) (by omega) (fun i h1 h2 => h i (by omega) h2) (by omega)
              refine ⟨c :: ys, by simp [hlen], ?_⟩
              have hdrop : s.drop a = s[a] :: s.drop (a + 1) := List.drop_eq_getElem_cons ha
              rw [hdrop, hval, List.take_succ_cons, hslice]
              rfl

theorem M_format_spec (s : List EncSym) :
    M_format.HaltsWithin (2 * s.length + 10) s ∧ (M_format.Accepts s ↔ IsFormatted s) := by
  obtain ⟨q1, hq1_0, hq1L, hmid1, hend1⟩ := exists_first_false s isInl rfl 0 (Nat.zero_le _)
  have ha1 := PMStmt.execs_advanceWhile (R := Unit) (k := 1) s (0 : Fin 1) isInl rfl () (fun _ => 0) q1 hq1_0 hq1L hmid1 hend1
  set p1 := Function.update (fun _ : Fin 1 => 0) 0 q1
  have hp1_0 : p1 0 = q1 := by simp [p1]
  by_cases hsep1 : isSep s[q1]? = true
  · have hq1_lt : q1 < s.length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hsep1; simp [isSep] at hsep1
    have hsq1 : s[q1] = none := by
      rw [List.getElem?_eq_getElem hq1_lt] at hsep1
      cases hv : s[q1] <;> simp [hv, isSep] at hsep1 ⊢
    have hm1 := PMStmt.execs_move (R := Unit) (k := 1) s (0 : Fin 1) .right () p1
    set p1' := Function.update p1 0 (Dir.right.apply s.length (p1 0))
    have hp1'_0 : p1' 0 = q1 + 1 := by simp [p1', hp1_0, Dir.apply, hq1_lt]
    obtain ⟨q2, hq2_1, hq2L, hmid2, hend2⟩ := exists_first_false s isInr rfl (q1 + 1) (by omega)
    have ha2 := PMStmt.execs_advanceWhile (R := Unit) (k := 1) s (0 : Fin 1) isInr rfl () p1' q2 (by omega) hq2L (by simpa [hp1'_0] using hmid2) hend2
    set p2 := Function.update p1' 0 q2
    have hp2_0 : p2 0 = q2 := by simp [p2]
    by_cases hsep2 : isSep s[q2]? = true
    · have hq2_lt : q2 < s.length := by
        by_contra hge
        rw [List.getElem?_eq_none (by omega)] at hsep2; simp [isSep] at hsep2
      have hsq2 : s[q2] = none := by
        rw [List.getElem?_eq_getElem hq2_lt] at hsep2
        cases hv : s[q2] <;> simp [hv, isSep] at hsep2 ⊢
      have hm2 := PMStmt.execs_move (R := Unit) (k := 1) s (0 : Fin 1) .right () p2
      set p2' := Function.update p2 0 (Dir.right.apply s.length (p2 0))
      have hp2'_0 : p2' 0 = q2 + 1 := by simp [p2', hp2_0, Dir.apply, hq2_lt]
      obtain ⟨q3, hq3_2, hq3L, hmid3, hend3⟩ := exists_first_false s isInr rfl (q2 + 1) (by omega)
      have ha3 := PMStmt.execs_advanceWhile (R := Unit) (k := 1) s (0 : Fin 1) isInr rfl () p2' q3 (by omega) hq3L (by simpa [hp2'_0] using hmid3) hend3
      set p3 := Function.update p2' 0 q3
      have hp3_0 : p3 0 = q3 := by simp [p3]
      by_cases hend_all : (s[q3]?).isNone = true
      · have hq3_eq : q3 = s.length := by
          by_contra hne
          have hlt : q3 < s.length := by omega
          rw [List.getElem?_eq_getElem hlt] at hend_all; simp at hend_all
        have hacc := (PMStmt.execs_ite_true (cond := fun _ syms _ _ => (syms 0).isNone) (s₁ := .accept) (s₂ := .reject) (s := s) (r := ()) (pos := p3)
          (by dsimp only; rw [hp3_0]; exact hend_all)).2.1 p3 (PMStmt.execs_accept s () p3)
        have hstep3 := PMStmt.execs_seq_accept_right ha3 hacc
        have hstep2 := PMStmt.execs_seq_accept_right hm2 hstep3
        have hite2 := (PMStmt.execs_ite_true (cond := fun _ syms _ _ => isSep (syms 0)) (s₂ := .reject) (s := s) (r := ()) (pos := p2) (by dsimp only; rw [hp2_0]; exact hsep2)).2.1 _ hstep2
        have hstep1 := PMStmt.execs_seq_accept_right ha2 hite2
        have hstep0 := PMStmt.execs_seq_accept_right hm1 hstep1
        have hite1 := (PMStmt.execs_ite_true (cond := fun _ syms _ _ => isSep (syms 0)) (s₂ := .reject) (s := s) (r := ()) (pos := p1) (by dsimp only; rw [hp1_0]; exact hsep1)).2.1 _ hstep0
        have hall := PMStmt.execs_seq_accept_right ha1 hite1
        obtain ⟨hh, haccM⟩ := PMStmt.toPM_of_execs_accept stmtFormat () s hall
        have hhw : M_format.HaltsWithin (2 * s.length + 10) s := by
          have ht : 2 * (q1 - 0) + 1 + (1 + (2 * (q2 - p1' 0) + 1 + (1 + (2 * (q3 - p2' 0) + 1 + (1 + 1)) + 1)) + 1) ≤ 2 * s.length + 10 := by omega
          exact haltsWithin_mono M_format s ht hh
        refine ⟨hhw, ⟨fun _ => ?_, fun _ => haccM⟩⟩
        obtain ⟨w, _, hw⟩ := slice_inl_eq s 0 q1 hq1_0 hq1L hmid1
        obtain ⟨y, _, hy⟩ := slice_inr_eq s (q1 + 1) q2 hq2_1 hq2L hmid2
        obtain ⟨z, _, hz⟩ := slice_inr_eq s (q2 + 1) s.length (by omega) (le_refl _) (by simpa [hq3_eq] using hmid3)
        refine ⟨w, y, z, ?_⟩
        have h1 : s = s.take q1 ++ s.drop q1 := (List.take_append_drop q1 s).symm
        have h2 : s.drop q1 = none :: s.drop (q1 + 1) := by rw [List.drop_eq_getElem_cons hq1_lt, hsq1]
        have h3 : s.drop (q1 + 1) = (s.drop (q1 + 1)).take (q2 - (q1 + 1)) ++ (s.drop (q1 + 1)).drop (q2 - (q1 + 1)) :=
          (List.take_append_drop _ _).symm
        have h4 : (s.drop (q1 + 1)).drop (q2 - (q1 + 1)) = s.drop q2 := by
          rw [List.drop_drop]; congr 1; omega
        have h5 : s.drop q2 = none :: s.drop (q2 + 1) := by rw [List.drop_eq_getElem_cons hq2_lt, hsq2]
        have h6 : (s.drop (q2 + 1)).take (s.length - (q2 + 1)) = s.drop (q2 + 1) :=
          List.take_of_length_le (by simp)
        rw [h1, h2, h3, h4, h5]
        rw [← h6, hz, hy]
        have hw' : s.take q1 = w.map (some ∘ Sum.inl) := by simpa using hw
        rw [hw']; rfl
      · have hf_end : (s[q3]?).isNone = false := Bool.eq_false_iff.mpr hend_all
        have hrej := (PMStmt.execs_ite_false (cond := fun _ syms _ _ => (syms 0).isNone) (s₁ := .accept) (s₂ := .reject) (s := s) (r := ()) (pos := p3)
          (by dsimp only; rw [hp3_0]; exact hf_end)).2.2 p3 (PMStmt.execs_reject s () p3)
        have hstep3 := PMStmt.execs_seq_reject_right ha3 hrej
        have hstep2 := PMStmt.execs_seq_reject_right hm2 hstep3
        have hite2 := (PMStmt.execs_ite_true (cond := fun _ syms _ _ => isSep (syms 0)) (s₂ := .reject) (s := s) (r := ()) (pos := p2) (by dsimp only; rw [hp2_0]; exact hsep2)).2.2 _ hstep2
        have hstep1 := PMStmt.execs_seq_reject_right ha2 hite2
        have hstep0 := PMStmt.execs_seq_reject_right hm1 hstep1
        have hite1 := (PMStmt.execs_ite_true (cond := fun _ syms _ _ => isSep (syms 0)) (s₂ := .reject) (s := s) (r := ()) (pos := p1) (by dsimp only; rw [hp1_0]; exact hsep1)).2.2 _ hstep0
        have hall := PMStmt.execs_seq_reject_right ha1 hite1
        obtain ⟨hh, hrejM⟩ := PMStmt.toPM_of_execs_reject stmtFormat () s hall
        have hhw : M_format.HaltsWithin (2 * s.length + 10) s := by
          have ht : 2 * (q1 - 0) + 1 + (1 + (2 * (q2 - p1' 0) + 1 + (1 + (2 * (q3 - p2' 0) + 1 + (1 + 1)) + 1)) + 1) ≤ 2 * s.length + 10 := by omega
          exact haltsWithin_mono M_format s ht hh
        refine ⟨hhw, ⟨fun h => (hrejM h).elim, ?_⟩⟩
        rintro ⟨w, y, z, hs⟩
        -- Show q1 = w.length, q2 = w.length + 1 + y.length, so q3 must be s.length -> contradiction with hend_all
        have hq3_lt : q3 < s.length := by
          by_contra hge; rw [List.getElem?_eq_none (by omega)] at hf_end; simp at hf_end
        -- Every element after q2 + 1 must be inr if s = w # y # z!
        have hw_len : q1 = w.length := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : s[q1]? = some (some (.inl (w[q1]'hlt))) := by
              rw [hs, List.getElem?_append_left (by simp [hlt]), List.getElem?_map, List.getElem?_eq_getElem hlt]; rfl
            rw [this] at hend1; simp [isInl] at hend1
          · have h1 := hmid1 w.length (Nat.zero_le _) hgt
            have : s[w.length]? = some none := by
              rw [hs, List.getElem?_append_right (by simp)]; simp
            rw [this] at h1; simp [isInl] at h1
        have hy_len : q2 = w.length + 1 + y.length := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hi : q2 - (w.length + 1) < y.length := by omega
            have : s[q2]? = some (some (.inr (y[q2 - (w.length + 1)]'hi))) := by
              rw [hs, List.getElem?_append_right (by simp; omega)]
              have hsub : q2 - (w.map (some ∘ Sum.inl : GraphSymbol → EncSym)).length = (q2 - (w.length + 1)) + 1 := by simp; omega
              rw [hsub, List.getElem?_cons_succ, List.getElem?_append_left (by simp [hi]),
                  List.getElem?_map, List.getElem?_eq_getElem hi]; rfl
            rw [this] at hend2; simp [isInr] at hend2
          · have h1 := hmid2 (w.length + 1 + y.length) (by omega) hgt
            have : s[w.length + 1 + y.length]? = some none := by
              rw [hs, List.getElem?_append_right (by simp; omega)]
              have hsub : w.length + 1 + y.length - (w.map (some ∘ Sum.inl : GraphSymbol → EncSym)).length = y.length + 1 := by simp; omega
              rw [hsub, List.getElem?_cons_succ, List.getElem?_append_right (by simp)]; simp
            rw [this] at h1; simp [isInr] at h1
        have hz_lt : q3 - (w.length + 1 + y.length + 1) < z.length := by
          rw [hs] at hq3_lt; simp at hq3_lt; omega
        have : s[q3]? = some (some (.inr (z[q3 - (w.length + 1 + y.length + 1)]'hz_lt))) := by
          rw [hs, List.getElem?_append_right (by simp; omega)]
          have hsub1 : q3 - (w.map (some ∘ Sum.inl : GraphSymbol → EncSym)).length = (q3 - (w.length + 1)) + 1 := by simp; omega
          rw [hsub1, List.getElem?_cons_succ, List.getElem?_append_right (by simp; omega)]
          have hsub2 : q3 - (w.length + 1) - (y.map (some ∘ Sum.inr : Bool → EncSym)).length = (q3 - (w.length + 1 + y.length + 1)) + 1 := by simp; omega
          rw [hsub2, List.getElem?_cons_succ, List.getElem?_map, List.getElem?_eq_getElem hz_lt]; rfl
        rw [this] at hend3; simp [isInr] at hend3
    · have hf2 : isSep s[q2]? = false := Bool.eq_false_iff.mpr hsep2
      have hite2 := (PMStmt.execs_ite_false (cond := fun _ syms _ _ => isSep (syms 0)) (s₁ := .seq (.move 0 .right) (.seq (PMStmt.advanceWhile 0 isInr) (.ite (fun _ syms _ _ => (syms 0).isNone) .accept .reject))) (s := s) (r := ()) (pos := p2) (by dsimp only; rw [hp2_0]; exact hf2)).2.2 p2 (PMStmt.execs_reject s () p2)
      have hstep1 := PMStmt.execs_seq_reject_right ha2 hite2
      have hstep0 := PMStmt.execs_seq_reject_right hm1 hstep1
      have hite1 := (PMStmt.execs_ite_true (cond := fun _ syms _ _ => isSep (syms 0)) (s₂ := .reject) (s := s) (r := ()) (pos := p1) (by dsimp only; rw [hp1_0]; exact hsep1)).2.2 _ hstep0
      have hall := PMStmt.execs_seq_reject_right ha1 hite1
      obtain ⟨hh, hrejM⟩ := PMStmt.toPM_of_execs_reject stmtFormat () s hall
      have hhw : M_format.HaltsWithin (2 * s.length + 10) s := by
        have ht : 2 * (q1 - 0) + 1 + (1 + (2 * (q2 - p1' 0) + 1 + (1 + 1)) + 1) ≤ 2 * s.length + 10 := by omega
        exact haltsWithin_mono M_format s ht hh
      refine ⟨hhw, ⟨fun h => (hrejM h).elim, ?_⟩⟩
      rintro ⟨w, y, z, hs⟩
      have hw_len : q1 = w.length := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : s[q1]? = some (some (.inl (w[q1]'hlt))) := by
            rw [hs, List.getElem?_append_left (by simp [hlt]), List.getElem?_map, List.getElem?_eq_getElem hlt]; rfl
          rw [this] at hend1; simp [isInl] at hend1
        · have h1 := hmid1 w.length (Nat.zero_le _) hgt
          have : s[w.length]? = some none := by rw [hs, List.getElem?_append_right (by simp)]; simp
          rw [this] at h1; simp [isInl] at h1
      have hy_len : q2 = w.length + 1 + y.length := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hi : q2 - (w.length + 1) < y.length := by omega
          have : s[q2]? = some (some (.inr (y[q2 - (w.length + 1)]'hi))) := by
            rw [hs, List.getElem?_append_right (by simp; omega)]
            have hsub : q2 - (w.map (some ∘ Sum.inl : GraphSymbol → EncSym)).length = (q2 - (w.length + 1)) + 1 := by simp; omega
            rw [hsub, List.getElem?_cons_succ, List.getElem?_append_left (by simp [hi]),
                List.getElem?_map, List.getElem?_eq_getElem hi]; rfl
          rw [this] at hend2; simp [isInr] at hend2
        · have h1 := hmid2 (w.length + 1 + y.length) (by omega) hgt
          have : s[w.length + 1 + y.length]? = some none := by
            rw [hs, List.getElem?_append_right (by simp; omega)]
            have hsub : w.length + 1 + y.length - (w.map (some ∘ Sum.inl : GraphSymbol → EncSym)).length = y.length + 1 := by simp; omega
            rw [hsub, List.getElem?_cons_succ, List.getElem?_append_right (by simp)]; simp
          rw [this] at h1; simp [isInr] at h1
      have : s[q2]? = some none := by
        rw [hy_len, hs, List.getElem?_append_right (by simp; omega)]
        have hsub : w.length + 1 + y.length - (w.map (some ∘ Sum.inl : GraphSymbol → EncSym)).length = y.length + 1 := by simp; omega
        rw [hsub, List.getElem?_cons_succ, List.getElem?_append_right (by simp)]; simp
      rw [this] at hf2; simp [isSep] at hf2
  · have hf1 : isSep s[q1]? = false := Bool.eq_false_iff.mpr hsep1
    have hite1 := (PMStmt.execs_ite_false (cond := fun _ syms _ _ => isSep (syms 0)) (s₁ := .seq (.move 0 .right) (.seq (PMStmt.advanceWhile 0 isInr) (.ite (fun _ syms _ _ => isSep (syms 0)) (.seq (.move 0 .right) (.seq (PMStmt.advanceWhile 0 isInr) (.ite (fun _ syms _ _ => (syms 0).isNone) .accept .reject))) .reject))) (s := s) (r := ()) (pos := p1) (by dsimp only; rw [hp1_0]; exact hf1)).2.2 p1 (PMStmt.execs_reject s () p1)
    have hall := PMStmt.execs_seq_reject_right ha1 hite1
    obtain ⟨hh, hrejM⟩ := PMStmt.toPM_of_execs_reject stmtFormat () s hall
    have hhw : M_format.HaltsWithin (2 * s.length + 10) s := by
      have ht : 2 * (q1 - 0) + 1 + (1 + 1) ≤ 2 * s.length + 10 := by omega
      exact haltsWithin_mono M_format s ht hh
    refine ⟨hhw, ⟨fun h => (hrejM h).elim, ?_⟩⟩
    rintro ⟨w, y, z, hs⟩
    have hw_len : q1 = w.length := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : s[q1]? = some (some (.inl (w[q1]'hlt))) := by
          rw [hs, List.getElem?_append_left (by simp [hlt]), List.getElem?_map, List.getElem?_eq_getElem hlt]; rfl
        rw [this] at hend1; simp [isInl] at hend1
      · have h1 := hmid1 w.length (Nat.zero_le _) hgt
        have : s[w.length]? = some none := by rw [hs, List.getElem?_append_right (by simp)]; simp
        rw [this] at h1; simp [isInl] at h1
    have : s[q1]? = some none := by
      rw [hw_len, hs, List.getElem?_append_right (by simp)]; simp
    rw [this] at hf1; simp [isSep] at hf1


/-! ## Part 2: Triple syntax decomposition (`V0 : M0 ; V1 : M1 ; V2 : M2`) -/

def TripleSyntaxDecomp (w : List GraphSymbol)
    (n0 : ℕ) (m0 : List GraphSymbol)
    (n1 : ℕ) (m1 : List GraphSymbol)
    (n2 : ℕ) (m2 : List GraphSymbol) : Prop :=
  w = (List.replicate n0 .vertex ++ .matrixSep :: m0) ++ [.itemSep] ++
      (List.replicate n1 .vertex ++ .matrixSep :: m1) ++ [.itemSep] ++
      (List.replicate n2 .vertex ++ .matrixSep :: m2) ∧
  (∀ x ∈ m0, isBitSym x = true) ∧
  (∀ x ∈ m1, isBitSym x = true) ∧
  (∀ x ∈ m2, isBitSym x = true)

def HasTripleSyntax (w : List GraphSymbol) : Prop :=
  ∃ n0 m0 n1 m1 n2 m2, TripleSyntaxDecomp w n0 m0 n1 m1 n2 m2

/-- Helper: scanning one `vertex* matrixSep bit* <delim>` block on head 0. -/
def scanGraphBlock (delim : Option EncSym → Bool) (cont : PMStmt EncSym 1 Unit) : PMStmt EncSym 1 Unit :=
  .seq (PMStmt.advanceWhile (0 : Fin 1) isVertexSym)
    (.ite (fun _ syms _ _ => isMatSepSym (syms 0))
      (.seq (.move (0 : Fin 1) .right)
        (.seq (PMStmt.advanceWhile (0 : Fin 1) isBitEnc)
          (.ite (fun _ syms _ _ => delim (syms 0)) cont .reject)))
      .reject)

def stmtTripleSyntax : PMStmt EncSym 1 Unit :=
  scanGraphBlock isItemSepSym
    (.seq (.move (0 : Fin 1) .right)
      (scanGraphBlock isItemSepSym
        (.seq (.move (0 : Fin 1) .right)
          (scanGraphBlock isSep .accept))))

def M_tripleSyntax : PointerMachine EncSym 1 := stmtTripleSyntax.toPM ()

private theorem slice_vertex_eq (s : List EncSym) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ s.length)
    (h : ∀ i, a ≤ i → i < b → isVertexSym s[i]? = true) :
    (s.drop a).take (b - a) = (List.replicate (b - a) GraphSymbol.vertex).map (some ∘ Sum.inl) := by
  generalize hd : b - a = d
  induction d generalizing a with
  | zero => simp
  | succ d ih =>
      have ha : a < s.length := by omega
      have hcur := h a (le_refl _) (by omega)
      rw [List.getElem?_eq_getElem ha] at hcur
      have hva : s[a] = some (.inl .vertex) := by
        cases hv : s[a] with
        | none => rw [hv] at hcur; simp [isVertexSym] at hcur
        | some e =>
            cases e with
            | inr _ => rw [hv] at hcur; simp [isVertexSym] at hcur
            | inl g => cases g <;> simp [hv, isVertexSym] at hcur ⊢
      have hdrop : s.drop a = s[a] :: s.drop (a + 1) := List.drop_eq_getElem_cons ha
      rw [hdrop, hva, List.take_succ_cons, List.replicate_succ, List.map_cons, ih (a + 1) (by omega) (fun i h1 h2 => h i (by omega) h2) (by omega)]
      rfl

private theorem slice_bit_eq (s : List EncSym) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ s.length)
    (h : ∀ i, a ≤ i → i < b → isBitEnc s[i]? = true) :
    ∃ m : List GraphSymbol, m.length = b - a ∧ (∀ x ∈ m, isBitSym x = true) ∧
      (s.drop a).take (b - a) = m.map (some ∘ Sum.inl) := by
  generalize hd : b - a = d
  induction d generalizing a with
  | zero => exact ⟨[], by simp⟩
  | succ d ih =>
      have ha : a < s.length := by omega
      have hcur := h a (le_refl _) (by omega)
      rw [List.getElem?_eq_getElem ha] at hcur
      cases hv : s[a] with
      | none => rw [hv] at hcur; simp [isBitEnc] at hcur
      | some e =>
          cases e with
          | inr _ => rw [hv] at hcur; simp [isBitEnc] at hcur
          | inl g =>
              have hg : isBitSym g = true := by cases g <;> simp [hv, isBitEnc, isBitSym] at hcur ⊢
              obtain ⟨ms, hlen, hbits, hslice⟩ := ih (a + 1) (by omega) (fun i h1 h2 => h i (by omega) h2) (by omega)
              refine ⟨g :: ms, by simp [hlen], fun x hx => ?_, ?_⟩
              · rcases List.mem_cons.mp hx with rfl | hm
                · exact hg
                · exact hbits x hm
              · have hdrop : s.drop a = s[a] :: s.drop (a + 1) := List.drop_eq_getElem_cons ha
                rw [hdrop, hv, List.take_succ_cons, hslice]; rfl

/-- Exact spec for `scanGraphBlock`: from position `p ≤ L`, finds vertex-end `vE`, matrix-end `mE`,
and either runs `cont` from `mE` (if `s[vE]?` is `matrixSep` and `delim s[mE]? = true`) or rejects. -/
private theorem execs_scanGraphBlock (s : List EncSym) (delim : Option EncSym → Bool)
    (cont : PMStmt EncSym 1 Unit) (p : ℕ) (hp : p ≤ s.length)
    (pos : Fin 1 → ℕ) (hpos : pos 0 = p) :
    ∃ (vE mE : ℕ), p ≤ vE ∧ vE ≤ s.length ∧
      (∀ i, p ≤ i → i < vE → isVertexSym s[i]? = true) ∧ isVertexSym s[vE]? = false ∧
      (if isMatSepSym s[vE]? then
         vE + 1 ≤ mE ∧ mE ≤ s.length ∧
         (∀ i, vE + 1 ≤ i → i < mE → isBitEnc s[i]? = true) ∧ isBitEnc s[mE]? = false ∧
         (if delim s[mE]? then
            (∀ t out, PMStmt.Execs cont s () (Function.update pos 0 mE) t (.accepted out) →
              PMStmt.Execs (scanGraphBlock delim cont) s () pos (2 * (vE - p) + 1 + (1 + (1 + (2 * (mE - (vE + 1)) + 1 + (t + 1))))) (.accepted out)) ∧
            (∀ t out, PMStmt.Execs cont s () (Function.update pos 0 mE) t (.rejected out) →
              PMStmt.Execs (scanGraphBlock delim cont) s () pos (2 * (vE - p) + 1 + (1 + (1 + (2 * (mE - (vE + 1)) + 1 + (t + 1))))) (.rejected out))
          else
            ∃ t ≤ 2 * (mE - p) + 6, PMStmt.Execs (scanGraphBlock delim cont) s () pos t (.rejected (Function.update pos 0 mE)))
       else
         ∃ t ≤ 2 * (vE - p) + 4, PMStmt.Execs (scanGraphBlock delim cont) s () pos t (.rejected (Function.update pos 0 vE))) := by
  obtain ⟨vE, hvE1, hvE2, hvmid, hvend⟩ := exists_first_false s isVertexSym rfl p hp
  have haV := PMStmt.execs_advanceWhile (R := Unit) (k := 1) s (0 : Fin 1) isVertexSym rfl () pos vE (by omega) hvE2 (by simpa [hpos] using hvmid) hvend
  set posV := Function.update pos 0 vE
  have hposV0 : posV 0 = vE := by simp [posV]
  by_cases hms : isMatSepSym s[vE]? = true
  · have hvE_lt : vE < s.length := by
      by_contra hge; rw [List.getElem?_eq_none (by omega)] at hms; simp [isMatSepSym] at hms
    have hm := PMStmt.execs_move (R := Unit) (k := 1) s (0 : Fin 1) .right () posV
    set posM0 := Function.update posV 0 (Dir.right.apply s.length (posV 0))
    have hposM0 : posM0 0 = vE + 1 := by simp [posM0, hposV0, Dir.apply, hvE_lt]
    obtain ⟨mE, hmE1, hmE2, hmmid, hmend⟩ := exists_first_false s isBitEnc rfl (vE + 1) (by omega)
    have haM := PMStmt.execs_advanceWhile (R := Unit) (k := 1) s (0 : Fin 1) isBitEnc rfl () posM0 mE (by omega) hmE2 (by simpa [hposM0] using hmmid) hmend
    set posM := Function.update posM0 0 mE
    have hposM_eq : posM = Function.update pos 0 mE := by
      funext j; fin_cases j; simp [posM]
    rw [hposM_eq] at haM
    refine ⟨vE, mE, hvE1, hvE2, hvmid, hvend, ?_⟩
    simp only [hms, ↓reduceIte]
    refine ⟨hmE1, hmE2, hmmid, hmend, ?_⟩
    by_cases hdel : delim s[mE]? = true
    · simp only [hdel, ↓reduceIte]
      have hposM0' : Function.update pos 0 mE 0 = mE := by simp
      constructor
      · intro t out hc
        have hi2 := (PMStmt.execs_ite_true (cond := fun _ syms _ _ => delim (syms 0)) (s₂ := .reject) (s := s) (r := ()) (pos := Function.update pos 0 mE) (by dsimp only; rw [hposM0']; exact hdel)).2.1 out hc
        have hs2 := PMStmt.execs_seq_accept_right haM hi2
        have hs1 := PMStmt.execs_seq_accept_right hm hs2
        have hi1 := (PMStmt.execs_ite_true (cond := fun _ syms _ _ => isMatSepSym (syms 0)) (s₂ := .reject) (s := s) (r := ()) (pos := posV) (by dsimp only; rw [hposV0]; exact hms)).2.1 out hs1
        have hall := PMStmt.execs_seq_accept_right haV hi1
        have ht : 2 * (vE - pos 0) + 1 + (1 + (2 * (mE - posM0 0) + 1 + (t + 1)) + 1) =
            2 * (vE - p) + 1 + (1 + (1 + (2 * (mE - (vE + 1)) + 1 + (t + 1)))) := by omega
        rwa [ht] at hall
      · intro t out hc
        have hi2 := (PMStmt.execs_ite_true (cond := fun _ syms _ _ => delim (syms 0)) (s₂ := .reject) (s := s) (r := ()) (pos := Function.update pos 0 mE) (by dsimp only; rw [hposM0']; exact hdel)).2.2 out hc
        have hs2 := PMStmt.execs_seq_reject_right haM hi2
        have hs1 := PMStmt.execs_seq_reject_right hm hs2
        have hi1 := (PMStmt.execs_ite_true (cond := fun _ syms _ _ => isMatSepSym (syms 0)) (s₂ := .reject) (s := s) (r := ()) (pos := posV) (by dsimp only; rw [hposV0]; exact hms)).2.2 out hs1
        have hall := PMStmt.execs_seq_reject_right haV hi1
        have ht : 2 * (vE - pos 0) + 1 + (1 + (2 * (mE - posM0 0) + 1 + (t + 1)) + 1) =
            2 * (vE - p) + 1 + (1 + (1 + (2 * (mE - (vE + 1)) + 1 + (t + 1)))) := by omega
        rwa [ht] at hall
    · have hdelF : delim s[mE]? = false := Bool.eq_false_iff.mpr hdel
      simp only [hdelF, Bool.false_eq_true, ↓reduceIte]
      have hposM0' : Function.update pos 0 mE 0 = mE := by simp
      have hi2 := (PMStmt.execs_ite_false (cond := fun _ syms _ _ => delim (syms 0)) (s₁ := cont) (s := s) (r := ()) (pos := Function.update pos 0 mE) (by dsimp only; rw [hposM0']; exact hdelF)).2.2 _ (PMStmt.execs_reject s () _)
      have hs2 := PMStmt.execs_seq_reject_right haM hi2
      have hs1 := PMStmt.execs_seq_reject_right hm hs2
      have hi1 := (PMStmt.execs_ite_true (cond := fun _ syms _ _ => isMatSepSym (syms 0)) (s₂ := .reject) (s := s) (r := ()) (pos := posV) (by dsimp only; rw [hposV0]; exact hms)).2.2 _ hs1
      have hall := PMStmt.execs_seq_reject_right haV hi1
      exact ⟨_, by omega, hall⟩
  · have hmsF : isMatSepSym s[vE]? = false := Bool.eq_false_iff.mpr hms
    refine ⟨vE, vE, hvE1, hvE2, hvmid, hvend, ?_⟩
    simp only [hmsF, Bool.false_eq_true, ↓reduceIte]
    have hi1 := (PMStmt.execs_ite_false (cond := fun _ syms _ _ => isMatSepSym (syms 0)) (s₁ := .seq (.move (0 : Fin 1) .right) (.seq (PMStmt.advanceWhile (0 : Fin 1) isBitEnc) (.ite (fun _ syms _ _ => delim (syms 0)) cont .reject))) (s := s) (r := ()) (pos := posV) (by dsimp only; rw [hposV0]; exact hmsF)).2.2 _ (PMStmt.execs_reject s () posV)
    have hall := PMStmt.execs_seq_reject_right haV hi1
    exact ⟨_, by omega, hall⟩

/-- Helper: general rectangle-length check `mE - mS = (rE - rS) * (cE - cS)`. -/
def stmtRectLen {k : ℕ} {R : Type} (rS rE cS cE mS mE u v cur : Fin k) : PMStmt EncSym k R :=
  .seq (PMStmt.copyHead mS cur)
    (.seq (PMStmt.copyHead rS u)
      (.seq
        (.whileLoop (fun _ _ _ sames => !sames u rE)
          (.seq (PMStmt.copyHead cS v)
            (.seq
              (.whileLoop (fun _ _ _ sames => !sames v cE)
                (.ite (fun _ _ _ sames => sames cur mE)
                  .reject
                  (.seq (.move cur .right) (.move v .right))))
              (.move u .right))))
        (.ite (fun _ _ _ sames => sames cur mE) .noop .reject)))


/-- Exact spec of `stmtRectLen`: assuming `rS ≤ rE ≤ L`, `cS ≤ cE ≤ L`, `mS ≤ mE ≤ L`,
finishes in `≤ 8 * (L + 1)^2` steps, exiting normally (`done`) iff `mE - mS = (rE - rS) * (cE - cS)`,
and rejecting otherwise! -/
theorem execs_rectLen {k : ℕ} {R : Type} (s : List EncSym)
    {rS rE cS cE mS mE u v cur : Fin k}
    (hcur_mS : cur ≠ mS) (hcur_mE : cur ≠ mE) (hcur_rS : cur ≠ rS) (hcur_rE : cur ≠ rE)
    (hcur_cS : cur ≠ cS) (hcur_cE : cur ≠ cE) (hcur_u : cur ≠ u) (hcur_v : cur ≠ v)
    (hu_rS : u ≠ rS) (hu_rE : u ≠ rE) (hu_cS : u ≠ cS) (hu_cE : u ≠ cE)
    (hu_mE : u ≠ mE) (hu_v : u ≠ v)
    (hv_cS : v ≠ cS) (hv_cE : v ≠ cE) (hv_mE : v ≠ mE) (hv_rE : v ≠ rE)
    (r : R) (pos : Fin k → ℕ)
    (hr : pos rS ≤ pos rE) (hrL : pos rE ≤ s.length)
    (hc : pos cS ≤ pos cE) (hcL : pos cE ≤ s.length)
    (hm : pos mS ≤ pos mE) (hmL : pos mE ≤ s.length)
    (hposL : ∀ j, pos j ≤ s.length) :
    if pos mE - pos mS = (pos rE - pos rS) * (pos cE - pos cS) then
      ∃ t ≤ 10 * (s.length + 1) ^ 2, ∃ pv ≤ s.length,
        PMStmt.Execs (stmtRectLen rS rE cS cE mS mE u v cur : PMStmt EncSym k R) s r pos t
          (.done r (Function.update (Function.update (Function.update pos v pv) u (pos rE)) cur (pos mE)))
    else
      ∃ t ≤ 10 * (s.length + 1) ^ 2, ∃ pout,
        PMStmt.Execs (stmtRectLen rS rE cS cE mS mE u v cur : PMStmt EncSym k R) s r pos t
          (.rejected pout) := by
  have h1 := PMStmt.execs_copyHead (R := R) s hcur_mS r pos (by omega)
  set p1 := Function.update pos cur (pos mS)
  have h2 := PMStmt.execs_copyHead (R := R) s hu_rS r p1 (by simp [p1, hcur_rS.symm]; omega)
  set p2 := Function.update p1 u (p1 rS)
  -- Inner loop: steps v from p v to p cE, advancing cur simultaneously; rejects if cur hits mE early!
  have hinner : ∀ (d : ℕ) (p : Fin k → ℕ),
      p cE - p v = d → p v ≤ p cE → p cE ≤ s.length → p cur ≤ p mE → p mE ≤ s.length →
      if d ≤ p mE - p cur then
        PMStmt.Execs
          (.whileLoop (fun _ _ _ sames => !sames v cE)
            (.ite (fun _ _ _ sames => sames cur mE) .reject (.seq (.move cur .right) (.move v .right))) : PMStmt EncSym k R)
          s r p (4 * d + 1)
          (.done r (Function.update (Function.update p v (p cE)) cur (p cur + d)))
      else
        ∃ t ≤ 4 * d + 1, ∃ pout,
          PMStmt.Execs
            (.whileLoop (fun _ _ _ sames => !sames v cE)
              (.ite (fun _ _ _ sames => sames cur mE) .reject (.seq (.move cur .right) (.move v .right))) : PMStmt EncSym k R)
            s r p t (.rejected pout) := by
    intro d
    induction d with
    | zero =>
        intro p hd hv hcE hcm hmL'
        have hle : 0 ≤ p mE - p cur := Nat.zero_le _
        simp only [hle, ↓reduceIte]
        have heq : p v = p cE := by omega
        have hcond : (!(decide (p v = p cE))) = false := by simp [heq]
        have hup : Function.update (Function.update p v (p cE)) cur (p cur + 0) = p := by
          funext j
          by_cases hjc : j = cur
          · subst hjc; simp
          · by_cases hjv : j = v
            · subst hjv; simp [hjc, heq]
            · simp [hjc, hjv]
        rw [hup]
        exact PMStmt.execs_while_false hcond
    | succ d ih =>
        intro p hd hv hcE hcm hmL'
        have hlt : p v < p cE := by omega
        have hcond : (!(decide (p v = p cE))) = true := by simp [Nat.ne_of_lt hlt]
        by_cases hhit : p cur = p mE
        · have hnot : ¬ (d + 1 ≤ p mE - p cur) := by omega
          simp only [hnot, ↓reduceIte]
          have hite := (PMStmt.execs_ite_true (cond := fun _ _ _ sames => sames cur mE)
            (s₁ := .reject) (s₂ := .seq (.move cur .right) (.move v .right))
            (s := s) (r := r) (pos := p) (by simp [hhit])).2.2 p (PMStmt.execs_reject s r p)
          exact ⟨1 + (1 + 1), by omega, p, PMStmt.execs_while_body_reject hcond hite⟩
        · have hcm_lt : p cur < p mE := by omega
          have hcf : decide (p cur = p mE) = false := by simp [Nat.ne_of_lt hcm_lt]
          have hm1 := PMStmt.execs_move (R := R) s cur .right r p
          set q1 := Function.update p cur (Dir.right.apply s.length (p cur))
          have hm2 := PMStmt.execs_move (R := R) s v .right r q1
          set q2 := Function.update q1 v (Dir.right.apply s.length (q1 v))
          have hbody := (PMStmt.execs_ite_false (cond := fun _ _ _ sames => sames cur mE)
            (s₁ := .reject) (s₂ := .seq (.move cur .right) (.move v .right))
            (s := s) (r := r) (pos := p) hcf).1 _ _ (PMStmt.execs_seq_done hm1 hm2)
          have hq2_cur : q2 cur = p cur + 1 := by simp [q2, q1, hcur_v, Dir.apply, show p cur < s.length by omega]
          have hq2_v : q2 v = p v + 1 := by simp [q2, q1, hcur_v.symm, Dir.apply, show p v < s.length by omega]
          have hq2_cE : q2 cE = p cE := by simp [q2, q1, hv_cE.symm, hcur_cE.symm]
          have hq2_mE : q2 mE = p mE := by simp [q2, q1, hv_mE.symm, hcur_mE.symm]
          have hsub := ih q2 (by omega) (by omega) (by omega) (by omega) (by omega)
          by_cases hfit : d + 1 ≤ p mE - p cur
          · have hfit' : d ≤ q2 mE - q2 cur := by omega
            simp only [hfit, ↓reduceIte]
            simp only [hfit', ↓reduceIte] at hsub
            have hup : Function.update (Function.update q2 v (q2 cE)) cur (q2 cur + d) =
                Function.update (Function.update p v (p cE)) cur (p cur + (d + 1)) := by
              funext j
              by_cases hjc : j = cur
              · subst hjc; simp [hq2_cur]; omega
              · by_cases hjv : j = v
                · subst hjv; simp [hjc, hq2_cE]
                · simp [q2, q1, hjc, hjv]
            rw [hup] at hsub
            have hstep := PMStmt.execs_while_step hcond hbody hsub (fun m => PMStmt.runCfg_done _ s m r _)
            have ht : 1 + (1 + 1 + 1) + (4 * d + 1) = 4 * (d + 1) + 1 := by omega
            rwa [ht] at hstep
          · have hfit' : ¬ (d ≤ q2 mE - q2 cur) := by omega
            simp only [hfit, ↓reduceIte]
            simp only [hfit', ↓reduceIte] at hsub
            obtain ⟨tR, htR, pout, hR⟩ := hsub
            have hstep := PMStmt.execs_while_step hcond hbody hR (fun m => PMStmt.runCfg_rejected _ s m pout)
            exact ⟨_, by omega, pout, hstep⟩
  -- Outer loop: steps u from p u to p rE, running copyHead cS v + hinner + move u right each iteration
  have houter : ∀ (rows : ℕ) (p : Fin k → ℕ),
      p rE - p u = rows → p u ≤ p rE → p rE ≤ s.length →
      p cS ≤ p cE → p cE ≤ s.length → p cur ≤ p mE → p mE ≤ s.length → (∀ j, p j ≤ s.length) →
      if rows * (p cE - p cS) ≤ p mE - p cur then
        ∃ t ≤ rows * (8 * s.length + 6) + 1, ∃ pv ≤ s.length,
          PMStmt.Execs
            (.whileLoop (fun _ _ _ sames => !sames u rE)
              (.seq (PMStmt.copyHead cS v)
                (.seq
                  (.whileLoop (fun _ _ _ sames => !sames v cE)
                    (.ite (fun _ _ _ sames => sames cur mE) .reject (.seq (.move cur .right) (.move v .right))))
                  (.move u .right))) : PMStmt EncSym k R)
            s r p t
            (.done r (Function.update (Function.update (Function.update p v pv) u (p rE)) cur (p cur + rows * (p cE - p cS))))
      else
        ∃ t ≤ rows * (8 * s.length + 6) + 1, ∃ pout,
          PMStmt.Execs
            (.whileLoop (fun _ _ _ sames => !sames u rE)
              (.seq (PMStmt.copyHead cS v)
                (.seq
                  (.whileLoop (fun _ _ _ sames => !sames v cE)
                    (.ite (fun _ _ _ sames => sames cur mE) .reject (.seq (.move cur .right) (.move v .right))))
                  (.move u .right))) : PMStmt EncSym k R)
            s r p t (.rejected pout) := by
    intro rows
    induction rows with
    | zero =>
        intro p hrows hu hrE' hc1 hc2 hcm hmL' hpL
        have hle : 0 * (p cE - p cS) ≤ p mE - p cur := by simp
        simp only [hle, ↓reduceIte]
        have heq : p u = p rE := by omega
        have hcond : (!(decide (p u = p rE))) = false := by simp [heq]
        have hup : Function.update (Function.update (Function.update p v (p v)) u (p rE)) cur (p cur + 0 * (p cE - p cS)) = p := by
          funext j
          by_cases hjc : j = cur
          · subst hjc; simp
          · by_cases hju : j = u
            · subst hju; simp [hjc, heq]
            · by_cases hjv : j = v
              · subst hjv; simp [hjc, hju]
              · simp [hjc, hju, hjv]
        refine ⟨1, by omega, p v, hpL v, ?_⟩
        rw [hup]; exact PMStmt.execs_while_false hcond
    | succ rows ih =>
        intro p hrows hu hrE' hc1 hc2 hcm hmL' hpL
        have hlt : p u < p rE := by omega
        have hcond : (!(decide (p u = p rE))) = true := by simp [Nat.ne_of_lt hlt]
        have hcp := PMStmt.execs_copyHead (R := R) s hv_cS r p (by omega)
        set q1 := Function.update p v (p cS)
        have hq1_v : q1 v = p cS := by simp [q1]
        have hq1_cE : q1 cE = p cE := by simp [q1, hv_cE.symm]
        have hq1_cur : q1 cur = p cur := by simp [q1, hcur_v]
        have hq1_mE : q1 mE = p mE := by simp [q1, hv_mE.symm]
        have hin := hinner (p cE - p cS) q1 (by omega) (by omega) (by omega) (by omega) (by omega)
        by_cases hrow1 : p cE - p cS ≤ p mE - p cur
        · have hrow1' : p cE - p cS ≤ q1 mE - q1 cur := by omega
          simp only [hrow1', ↓reduceIte] at hin
          set q2 := Function.update (Function.update q1 v (q1 cE)) cur (q1 cur + (p cE - p cS))
          have hmu := PMStmt.execs_move (R := R) s u .right r q2
          set q3 := Function.update q2 u (Dir.right.apply s.length (q2 u))
          have hbody := PMStmt.execs_seq_done hcp (PMStmt.execs_seq_done hin hmu)
          have hq3_u : q3 u = p u + 1 := by
            have hq2u : q2 u = p u := by simp [q2, q1, hcur_u.symm, hu_v]
            simp [q3, hq2u, Dir.apply, show p u < s.length by omega]
          have hq3_rE : q3 rE = p rE := by simp [q3, q2, q1, hu_rE.symm, hcur_rE.symm, hv_rE.symm]
          have hq3_cS : q3 cS = p cS := by simp [q3, q2, q1, hu_cS.symm, hcur_cS.symm, hv_cS.symm]
          have hq3_cE : q3 cE = p cE := by simp [q3, q2, q1, hu_cE.symm, hcur_cE.symm, hv_cE.symm]
          have hq3_mE : q3 mE = p mE := by simp [q3, q2, q1, hu_mE.symm, hcur_mE.symm, hv_mE.symm]
          have hq3_cur : q3 cur = p cur + (p cE - p cS) := by simp [q3, q2, hcur_u, hq1_cur]
          have hq3L : ∀ j, q3 j ≤ s.length := by
            intro j
            by_cases hju : j = u
            · subst hju; omega
            · by_cases hjc : j = cur
              · subst hjc; omega
              · by_cases hjv : j = v
                · subst hjv; simp [q3, q2, hju, hjc, hq1_cE, hc2]
                · simp [q3, q2, q1, hju, hjc, hjv, hpL j]
          have hsub := ih q3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hq3L
          have hmul_eq : (rows + 1) * (p cE - p cS) = (p cE - p cS) + rows * (p cE - p cS) := by ring
          have hv_le := hpL v
          by_cases hall : (rows + 1) * (p cE - p cS) ≤ p mE - p cur
          · have hall' : rows * (q3 cE - q3 cS) ≤ q3 mE - q3 cur := by rw [hq3_cE, hq3_cS, hq3_mE, hq3_cur]; omega
            simp only [hall, ↓reduceIte]
            simp only [hall', ↓reduceIte] at hsub
            obtain ⟨tR, htR, pv, hpvL, hR⟩ := hsub
            have hup : Function.update (Function.update (Function.update q3 v pv) u (q3 rE)) cur (q3 cur + rows * (q3 cE - q3 cS)) =
                Function.update (Function.update (Function.update p v pv) u (p rE)) cur (p cur + (rows + 1) * (p cE - p cS)) := by
              funext j
              by_cases hjc : j = cur
              · subst hjc; simp [hq3_cur, hq3_cE, hq3_cS]; ring
              · by_cases hju : j = u
                · subst hju; simp [hjc, hq3_rE]
                · by_cases hjv : j = v
                  · subst hjv; simp [hjc, hju]
                  · simp [q3, q2, q1, hjc, hju, hjv]
            rw [hup] at hR
            have hstep := PMStmt.execs_while_step hcond hbody hR (fun m => PMStmt.runCfg_done _ s m r _)
            have hbound_step : 1 + (2 * p v + 2 * p cS + 2 + (4 * (p cE - p cS) + 1 + 1)) + tR ≤ (rows + 1) * (8 * s.length + 6) + 1 := by
              have : (rows + 1) * (8 * s.length + 6) + 1 = rows * (8 * s.length + 6) + 1 + (8 * s.length + 6) := by ring
              omega
            exact ⟨_, hbound_step, pv, hpvL, hstep⟩
          · have hall' : ¬ (rows * (q3 cE - q3 cS) ≤ q3 mE - q3 cur) := by rw [hq3_cE, hq3_cS, hq3_mE, hq3_cur]; omega
            simp only [hall, ↓reduceIte]
            simp only [hall', ↓reduceIte] at hsub
            obtain ⟨tR, htR, pout, hR⟩ := hsub
            have hstep := PMStmt.execs_while_step hcond hbody hR (fun m => PMStmt.runCfg_rejected _ s m pout)
            have hbound_step : 1 + (2 * p v + 2 * p cS + 2 + (4 * (p cE - p cS) + 1 + 1)) + tR ≤ (rows + 1) * (8 * s.length + 6) + 1 := by
              have : (rows + 1) * (8 * s.length + 6) + 1 = rows * (8 * s.length + 6) + 1 + (8 * s.length + 6) := by ring
              omega
            exact ⟨_, hbound_step, pout, hstep⟩
        · have hall : ¬ ((rows + 1) * (p cE - p cS) ≤ p mE - p cur) := by
            have : (rows + 1) * (p cE - p cS) = (p cE - p cS) + rows * (p cE - p cS) := by ring
            omega
          have hrow1' : ¬ (p cE - p cS ≤ q1 mE - q1 cur) := by omega
          simp only [hall, ↓reduceIte]
          simp only [hrow1', ↓reduceIte] at hin
          obtain ⟨tI, htI, pout, hI⟩ := hin
          have hbody := PMStmt.execs_seq_reject_right hcp (PMStmt.execs_seq_reject_left (s₂ := .move u .right) hI)
          have hstep := PMStmt.execs_while_body_reject (cond := fun _ _ _ sames => !sames u rE) hcond hbody
          have hv_le := hpL v
          have hbound_step : 1 + (2 * p v + 2 * p cS + 2 + tI) ≤ (rows + 1) * (8 * s.length + 6) + 1 := by
            have : (rows + 1) * (8 * s.length + 6) + 1 ≥ (8 * s.length + 6) + 1 := by nlinarith
            omega
          exact ⟨_, hbound_step, pout, hstep⟩
  -- Assemble copyHead mS cur + copyHead rS u + houter + final check cur == mE
  have hp2_u : p2 u = pos rS := by simp [p2, p1, hcur_rS.symm]
  have hp2_rE : p2 rE = pos rE := by simp [p2, p1, hu_rE.symm, hcur_rE.symm]
  have hp2_cS : p2 cS = pos cS := by simp [p2, p1, hu_cS.symm, hcur_cS.symm]
  have hp2_cE : p2 cE = pos cE := by simp [p2, p1, hu_cE.symm, hcur_cE.symm]
  have hp2_cur : p2 cur = pos mS := by simp [p2, p1, hcur_u]
  have hp2_mE : p2 mE = pos mE := by simp [p2, p1, hu_mE.symm, hcur_mE.symm]
  have hp2L : ∀ j, p2 j ≤ s.length := by
    intro j
    by_cases hju : j = u
    · subst hju; omega
    · by_cases hjc : j = cur
      · subst hjc; omega
      · simp [p2, p1, hju, hjc, hposL j]
  have ho := houter (pos rE - pos rS) p2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hp2L
  have hcur_le := hposL cur
  have hu_le := hposL u
  have hp1_u : p1 u = pos u := by simp [p1, hcur_u.symm]
  have hp1_rS : p1 rS = pos rS := by simp [p1, hcur_rS.symm]
  have hsq_b : (pos rE - pos rS) * (8 * s.length + 6) ≤ s.length * (8 * s.length + 6) :=
    Nat.mul_le_mul_right _ (by omega)
  have hpoly : 2 * pos cur + 2 * pos mS + 2 + (2 * pos u + 2 * pos rS + 2) + (s.length * (8 * s.length + 6) + 1) + 2 ≤ 10 * (s.length + 1) ^ 2 := by
    have : pos mS ≤ s.length := by omega
    have : pos rS ≤ s.length := by omega
    nlinarith
  by_cases heq : pos mE - pos mS = (pos rE - pos rS) * (pos cE - pos cS)
  · simp only [heq, ↓reduceIte]
    have hle : (pos rE - pos rS) * (p2 cE - p2 cS) ≤ p2 mE - p2 cur := by rw [hp2_cE, hp2_cS, hp2_mE, hp2_cur]; omega
    simp only [hle, ↓reduceIte] at ho
    obtain ⟨tO, htO, pv, hpvL, hO⟩ := ho
    set p3 := Function.update (Function.update (Function.update p2 v pv) u (p2 rE)) cur (p2 cur + (pos rE - pos rS) * (p2 cE - p2 cS))
    have hp3_cur : p3 cur = pos mE := by simp [p3, hp2_cur, hp2_cE, hp2_cS]; omega
    have hp3_mE : p3 mE = pos mE := by simp [p3, hcur_mE.symm, hu_mE.symm, hv_mE.symm, hp2_mE]
    have hfin := (PMStmt.execs_ite_true (cond := fun _ _ _ sames => sames cur mE)
      (s₁ := .noop) (s₂ := .reject) (s := s) (r := r) (pos := p3) (by simp [hp3_cur, hp3_mE])).1 r p3 (PMStmt.execs_noop s r p3)
    have hall := PMStmt.execs_seq_done h1 (PMStmt.execs_seq_done h2 (PMStmt.execs_seq_done hO hfin))
    have hp3_eq : p3 = Function.update (Function.update (Function.update pos v pv) u (pos rE)) cur (pos mE) := by
      funext j
      by_cases hjc : j = cur
      · subst hjc; simp [hp3_cur]
      · by_cases hju : j = u
        · subst hju; simp [p3, hjc, hp2_rE]
        · by_cases hjv : j = v
          · subst hjv; simp [p3, hjc, hju]
          · simp [p3, p2, p1, hjc, hju, hjv]
    rw [hp3_eq] at hall
    exact ⟨_, by omega, pv, hpvL, hall⟩
  · simp only [heq, ↓reduceIte]
    by_cases hle : (pos rE - pos rS) * (p2 cE - p2 cS) ≤ p2 mE - p2 cur
    · simp only [hle, ↓reduceIte] at ho
      obtain ⟨tO, htO, pv, _, hO⟩ := ho
      set p3 := Function.update (Function.update (Function.update p2 v pv) u (p2 rE)) cur (p2 cur + (pos rE - pos rS) * (p2 cE - p2 cS))
      have hp3_cur : p3 cur = pos mS + (pos rE - pos rS) * (pos cE - pos cS) := by simp [p3, hp2_cur, hp2_cE, hp2_cS]
      have hp3_mE : p3 mE = pos mE := by simp [p3, hcur_mE.symm, hu_mE.symm, hv_mE.symm, hp2_mE]
      have hne_end : decide (p3 cur = p3 mE) = false := by simp [hp3_cur, hp3_mE]; omega
      have hfin := (PMStmt.execs_ite_false (cond := fun _ _ _ sames => sames cur mE)
        (s₁ := .noop) (s₂ := .reject) (s := s) (r := r) (pos := p3) hne_end).2.2 p3 (PMStmt.execs_reject s r p3)
      have hall := PMStmt.execs_seq_reject_right h1 (PMStmt.execs_seq_reject_right h2 (PMStmt.execs_seq_reject_right hO hfin))
      exact ⟨_, by omega, p3, hall⟩
    · simp only [hle, ↓reduceIte] at ho
      obtain ⟨tO, htO, pout, hO⟩ := ho
      have hall := PMStmt.execs_seq_reject_right h1 (PMStmt.execs_seq_reject_right h2 (PMStmt.execs_seq_reject_left (s₂ := .ite (fun _ _ _ sames => sames cur mE) .noop .reject) hO))
      exact ⟨_, by omega, pout, hall⟩

end SchaeferGraphRamseyCheck

/-! ==================== CheckRelParts.lean ==================== -/


namespace SchaeferGraphRamseyCheck

open CookPvsNP BudgetCoreExchange SchaeferGraphRamsey SchaeferGraphRamseyPM SchaeferGraphRamseyPi2P

theorem mul_poly2_le {L a C D B : ℕ} (ha : a ≤ L) (hB : 4 + C + D ≤ B) :
    4 * L + 3 + a * (C * (L + 1) ^ 2 + D) ≤ B * (L + 1) ^ 3 := by
  have h1 : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
  have h2 : L + 1 ≤ (L + 1) ^ 3 := Nat.le_self_pow (by decide) _
  have hD : D ≤ D * (L + 1) ^ 2 := Nat.le_mul_of_pos_right D (by omega)
  have hCD : C * (L + 1) ^ 2 + D ≤ (C + D) * (L + 1) ^ 2 := by
    rw [Nat.add_mul]; omega
  have h3 : a * (C * (L + 1) ^ 2 + D) ≤ (L + 1) * ((C + D) * (L + 1) ^ 2) :=
    Nat.mul_le_mul (by omega) hCD
  have h4 : (L + 1) * ((C + D) * (L + 1) ^ 2) = (C + D) * (L + 1) ^ 3 := by ring
  have h5 : 4 * L + 3 + (C + D) * (L + 1) ^ 3 ≤ (4 + C + D) * (L + 1) ^ 3 := by
    have : (4 + C + D) * (L + 1) ^ 3 = 4 * (L + 1) ^ 3 + (C + D) * (L + 1) ^ 3 := by ring
    omega
  exact le_trans (by omega) (Nat.mul_le_mul_right ((L + 1) ^ 3) hB)

/-! ## Part 3: Generic `stmtForRange` loop combinator -/

/-- Run `body` for `idx` stepping across `[iS, iE)`. -/
def stmtForRange {k : ℕ} {R : Type} (iS iE idx : Fin k) (body : PMStmt EncSym k R) : PMStmt EncSym k R :=
  .seq (PMStmt.copyHead iS idx)
    (.whileLoop (fun _ _ _ sames => !sames idx iE)
      (.seq body (.move idx .right)))

/-- Universal Hoare rule for `stmtForRange`. -/
theorem execs_forRange {k : ℕ} {R : Type} (s : List EncSym)
    {iS iE idx : Fin k} (hidx_iS : idx ≠ iS) (hidx_iE : idx ≠ iE)
    (Keep : Fin k → Prop) (hKeep_iS : Keep iS) (hKeep_iE : Keep iE) (hKeep_idx : ¬ Keep idx)
    (body : PMStmt EncSym k R) (r : R) (pos : Fin k → ℕ)
    (hposL : ∀ j, pos j ≤ s.length) (hSE : pos iS ≤ pos iE)
    (B : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hbody : ∀ (p : Fin k → ℕ),
      (∀ j, p j ≤ s.length) →
      (∀ j, Keep j → p j = pos j) →
      pos iS ≤ p idx → p idx < pos iE →
      if P (p idx) then
        ∃ t ≤ B, ∃ p' : Fin k → ℕ,
          (∀ j, p' j ≤ s.length) ∧
          (∀ j, Keep j → p' j = p j) ∧
          p' idx = p idx ∧
          PMStmt.Execs body s r p t (.done r p')
      else
        ∃ t ≤ B, ∃ pout, PMStmt.Execs body s r p t (.rejected pout)) :
    if ∀ v, pos iS ≤ v → v < pos iE → P v then
      ∃ t ≤ 4 * s.length + 3 + (pos iE - pos iS) * (B + 3), ∃ p' : Fin k → ℕ,
        (∀ j, p' j ≤ s.length) ∧
        (∀ j, Keep j → p' j = pos j) ∧
        p' idx = pos iE ∧
        PMStmt.Execs (stmtForRange iS iE idx body) s r pos t (.done r p')
    else
      ∃ t ≤ 4 * s.length + 3 + (pos iE - pos iS) * (B + 3), ∃ pout,
        PMStmt.Execs (stmtForRange iS iE idx body) s r pos t (.rejected pout) := by
  have hcopy := PMStmt.execs_copyHead (R := R) s hidx_iS r pos (hposL iS)
  set p0 := Function.update pos idx (pos iS)
  have hloop : ∀ (d : ℕ) (p : Fin k → ℕ),
      pos iE - p idx = d → pos iS ≤ p idx → p idx ≤ pos iE →
      (∀ j, p j ≤ s.length) → (∀ j, Keep j → p j = pos j) →
      if ∀ v, p idx ≤ v → v < pos iE → P v then
        ∃ t ≤ d * (B + 3) + 1, ∃ p' : Fin k → ℕ,
          (∀ j, p' j ≤ s.length) ∧ (∀ j, Keep j → p' j = pos j) ∧ p' idx = pos iE ∧
          PMStmt.Execs (.whileLoop (fun _ _ _ sames => !sames idx iE) (.seq body (.move idx .right))) s r p t (.done r p')
      else
        ∃ t ≤ d * (B + 3) + 1, ∃ pout,
          PMStmt.Execs (.whileLoop (fun _ _ _ sames => !sames idx iE) (.seq body (.move idx .right))) s r p t (.rejected pout) := by
    intro d
    induction d with
    | zero =>
        intro p hd hpS hpE hpL hpK
        have hall : ∀ v, p idx ≤ v → v < pos iE → P v := fun v h1 h2 => by omega
        rw [if_pos hall]
        have heq : p idx = p iE := by rw [hpK iE hKeep_iE]; omega
        have hcond : (!(decide (p idx = p iE))) = false := by simp [heq]
        refine ⟨1, by omega, p, hpL, hpK, by omega, ?_⟩
        exact PMStmt.execs_while_false (body := .seq body (.move idx .right)) hcond
    | succ d ih =>
        intro p hd hpS hpE hpL hpK
        have hlt : p idx < pos iE := by omega
        have hne : p idx ≠ p iE := by rw [hpK iE hKeep_iE]; omega
        have hcond : (!(decide (p idx = p iE))) = true := by simp [hne]
        have hb := hbody p hpL hpK hpS hlt
        by_cases hPcur : P (p idx)
        · rw [if_pos hPcur] at hb
          obtain ⟨tb, htb, p1, hp1L, hp1K, hp1idx, hBexec⟩ := hb
          have hmv := PMStmt.execs_move (R := R) s idx .right r p1
          set p2 := Function.update p1 idx (Dir.right.apply s.length (p1 idx))
          have hp2idx : p2 idx = p idx + 1 := by
            have hltL : p idx < s.length := by have := hposL iE; omega
            simp [p2, Dir.apply, hp1idx, hltL]
          have hp2L : ∀ j, p2 j ≤ s.length := by
            intro j; by_cases hj : j = idx
            · subst hj; have := hposL iE; omega
            · simp [p2, hj, hp1L j]
          have hp2K : ∀ j, Keep j → p2 j = pos j := by
            intro j hj
            have hji : j ≠ idx := fun h => hKeep_idx (h ▸ hj)
            simp [p2, hji, hp1K j hj, hpK j hj]
          have hstep_body := PMStmt.execs_seq_done hBexec hmv
          have hsub := ih p2 (by omega) (by omega) (by omega) hp2L hp2K
          by_cases hrest : ∀ v, p2 idx ≤ v → v < pos iE → P v
          · have hall : ∀ v, p idx ≤ v → v < pos iE → P v := by
              intro v h1 h2; by_cases hv : v = p idx
              · subst hv; exact hPcur
              · exact hrest v (by omega) h2
            rw [if_pos hall]
            rw [if_pos hrest] at hsub
            obtain ⟨tr, htr, p', hp'L, hp'K, hp'idx, hR⟩ := hsub
            have htot := PMStmt.execs_while_step hcond hstep_body hR (fun m => PMStmt.runCfg_done _ s m r _)
            have hbound : 1 + (tb + 1) + tr ≤ (d + 1) * (B + 3) + 1 := by
              have : (d + 1) * (B + 3) + 1 = d * (B + 3) + 1 + (B + 3) := by ring
              omega
            exact ⟨_, hbound, p', hp'L, hp'K, hp'idx, htot⟩
          · have hnotall : ¬ ∀ v, p idx ≤ v → v < pos iE → P v := fun h => hrest fun v h1 h2 => h v (by omega) h2
            rw [if_neg hnotall]
            rw [if_neg hrest] at hsub
            obtain ⟨tr, htr, pout, hR⟩ := hsub
            have htot := PMStmt.execs_while_step hcond hstep_body hR (fun m => PMStmt.runCfg_rejected _ s m pout)
            have hbound : 1 + (tb + 1) + tr ≤ (d + 1) * (B + 3) + 1 := by
              have : (d + 1) * (B + 3) + 1 = d * (B + 3) + 1 + (B + 3) := by ring
              omega
            exact ⟨_, hbound, pout, htot⟩
        · have hnotall : ¬ ∀ v, p idx ≤ v → v < pos iE → P v := fun h => hPcur (h (p idx) (le_refl _) hlt)
          rw [if_neg hnotall]
          rw [if_neg hPcur] at hb
          obtain ⟨tb, htb, pout, hBexec⟩ := hb
          have hstep_body := PMStmt.execs_seq_reject_left (s₂ := .move idx .right) hBexec
          have htot := PMStmt.execs_while_body_reject (cond := fun _ _ _ sames => !sames idx iE) hcond hstep_body
          have hbound : 1 + tb ≤ (d + 1) * (B + 3) + 1 := by
            have : (d + 1) * (B + 3) + 1 = d * (B + 3) + 1 + (B + 3) := by ring
            omega
          exact ⟨_, hbound, pout, htot⟩
  have hp0L : ∀ j, p0 j ≤ s.length := by
    intro j; by_cases hj : j = idx
    · subst hj; simp [p0, hposL iS]
    · simp [p0, hj, hposL j]
  have hp0K : ∀ j, Keep j → p0 j = pos j := by
    intro j hj; have hji : j ≠ idx := fun h => hKeep_idx (h ▸ hj)
    simp [p0, hji]
  have hp0idx : p0 idx = pos iS := by simp [p0]
  have hl := hloop (pos iE - pos iS) p0 (by omega) (by omega) (by omega) hp0L hp0K
  have hcopy_le : 2 * pos idx + 2 * pos iS + 2 ≤ 4 * s.length + 2 := by have := hposL idx; have := hposL iS; omega
  by_cases hall : ∀ v, pos iS ≤ v → v < pos iE → P v
  · have hall' : ∀ v, p0 idx ≤ v → v < pos iE → P v := by simpa [hp0idx] using hall
    rw [if_pos hall]
    rw [if_pos hall'] at hl
    obtain ⟨tL, htL, p', hp'L, hp'K, hp'idx, hL⟩ := hl
    exact ⟨_, by omega, p', hp'L, hp'K, hp'idx, PMStmt.execs_seq_done hcopy hL⟩
  · have hall' : ¬ ∀ v, p0 idx ≤ v → v < pos iE → P v := by simpa [hp0idx] using hall
    rw [if_neg hall]
    rw [if_neg hall'] at hl
    obtain ⟨tL, htL, pout, hL⟩ := hl
    exact ⟨_, by omega, pout, PMStmt.execs_seq_reject_right hcopy hL⟩

/-! ## Part 4: Unified 24-head bookmark scanner `stmtFindBounds` & `M_syntax` -/

/-- Scan one segment from `src` into `dst` while `pred` holds, verify `sep` at `dst`,
and set `next := dst + 1`. -/
def stmtScanSeg {R : Type} (src dst next : Fin 24) (pred sep : Option EncSym → Bool) :
    PMStmt EncSym 24 R :=
  .seq (PMStmt.copyHead src dst)
    (.seq (PMStmt.advanceWhile dst pred)
      (.ite (fun _ syms _ _ => sep (syms dst))
        (.seq (PMStmt.copyHead dst next) (.move next .right))
        .reject))

theorem execs_scanSeg {R : Type} (s : List EncSym) {src dst next : Fin 24}
    (hdst_src : dst ≠ src) (hnext_dst : next ≠ dst)
    (pred sep : Option EncSym → Bool) (hpred_none : pred none = false) (hsep_none : sep none = false)
    (r : R) (pos : Fin 24 → ℕ) (hposL : ∀ j, pos j ≤ s.length) :
    ∃ q, pos src ≤ q ∧ q ≤ s.length ∧
      (∀ i, pos src ≤ i → i < q → pred s[i]? = true) ∧ pred s[q]? = false ∧
      if sep s[q]? then
        q < s.length ∧
        ∃ t ≤ 10 * s.length + 10,
          PMStmt.Execs (stmtScanSeg src dst next pred sep : PMStmt EncSym 24 R) s r pos t
            (.done r (Function.update (Function.update pos dst q) next (q + 1)))
      else
        ∃ t ≤ 10 * s.length + 10, ∃ pout,
          PMStmt.Execs (stmtScanSeg src dst next pred sep : PMStmt EncSym 24 R) s r pos t
            (.rejected pout) := by
  have h1 := PMStmt.execs_copyHead (R := R) s hdst_src r pos (hposL src)
  set p1 := Function.update pos dst (pos src)
  obtain ⟨q, hq1, hq2, hmid, hend⟩ := exists_first_false s pred hpred_none (pos src) (hposL src)
  have h2 := PMStmt.execs_advanceWhile (R := R) s dst pred hpred_none r p1 q (by simp [p1, hq1]) hq2 (by simpa [p1] using hmid) hend
  set p2 := Function.update p1 dst q
  have hp2_eq : p2 = Function.update pos dst q := by
    funext j; by_cases hj : j = dst <;> simp [p2, p1, hj]
  rw [hp2_eq] at h2
  have hp2_dst : Function.update pos dst q dst = q := by simp
  refine ⟨q, hq1, hq2, hmid, hend, ?_⟩
  by_cases hsep : sep s[q]? = true
  · have hq_lt : q < s.length := by
      by_contra hge; rw [List.getElem?_eq_none (by omega)] at hsep; rw [hsep_none] at hsep; cases hsep
    simp only [hsep, ↓reduceIte]
    have h3 := PMStmt.execs_copyHead (R := R) s hnext_dst r (Function.update pos dst q) (by simp [hq2])
    set p3 := Function.update (Function.update pos dst q) next q
    have h3' : PMStmt.Execs (PMStmt.copyHead dst next) s r (Function.update pos dst q)
        (2 * (Function.update pos dst q) next + 2 * q + 2) (.done r p3) := by
      simpa [p3, hp2_dst] using h3
    have h4 := PMStmt.execs_move (R := R) s next .right r p3
    have hp4_eq : Function.update p3 next (Dir.right.apply s.length (p3 next)) =
        Function.update (Function.update pos dst q) next (q + 1) := by
      funext j; by_cases hj : j = next
      · subst hj; simp [p3, Dir.apply, hq_lt]
      · simp [p3, hj]
    rw [hp4_eq] at h4
    have hbody := PMStmt.execs_seq_done h3' h4
    have hite := (PMStmt.execs_ite_true (cond := fun _ syms _ _ => sep (syms dst)) (s₂ := .reject) (s := s) (r := r) (pos := Function.update pos dst q) (by dsimp only; rw [hp2_dst]; exact hsep)).1 r _ hbody
    have hall := PMStmt.execs_seq_done h1 (PMStmt.execs_seq_done h2 hite)
    have ht_le : 2 * pos dst + 2 * pos src + 2 + (2 * (q - p1 dst) + 1 + (2 * Function.update pos dst q next + 2 * q + 2 + 1 + 1)) ≤ 10 * s.length + 10 := by
      have := hposL dst; have := hposL src; have := hposL next
      have hp2n : Function.update pos dst q next = pos next := by simp [hnext_dst]
      rw [hp2n]; omega
    exact ⟨hq_lt, _, ht_le, hall⟩
  · have hsepF : sep s[q]? = false := Bool.eq_false_iff.mpr hsep
    simp only [hsepF, Bool.false_eq_true, ↓reduceIte]
    have hite := (PMStmt.execs_ite_false (cond := fun _ syms _ _ => sep (syms dst))
      (s₁ := .seq (PMStmt.copyHead dst next) (.move next .right)) (s := s) (r := r) (pos := Function.update pos dst q) (by dsimp only; rw [hp2_dst]; exact hsepF)).2.2 _ (PMStmt.execs_reject s r _)
    have hall := PMStmt.execs_seq_reject_right h1 (PMStmt.execs_seq_reject_right h2 hite)
    have ht_le : 2 * pos dst + 2 * pos src + 2 + (2 * (q - p1 dst) + 1 + (1 + 1)) ≤ 10 * s.length + 10 := by
      have := hposL dst; have := hposL src; omega
    exact ⟨_, ht_le, _, hall⟩

/-- Full 16-bookmark layout of a formatted string `s = w # y # z` with triple syntax
`w = V^n0 : m0 ; V^n1 : m1 ; V^n2 : m2`. -/
def FullBounds (s : List EncSym) (pos : Fin 24 → ℕ)
    (w : List GraphSymbol) (y z : List Bool)
    (n0 : ℕ) (m0 : List GraphSymbol)
    (n1 : ℕ) (m1 : List GraphSymbol)
    (n2 : ℕ) (m2 : List GraphSymbol) : Prop :=
  FormatDecomp s w y z ∧
  TripleSyntaxDecomp w n0 m0 n1 m1 n2 m2 ∧
  pos 0 = 0 ∧
  pos 1 = n0 ∧
  pos 2 = pos 1 + 1 ∧
  pos 3 = pos 2 + m0.length ∧
  pos 4 = pos 3 + 1 ∧
  pos 5 = pos 4 + n1 ∧
  pos 6 = pos 5 + 1 ∧
  pos 7 = pos 6 + m1.length ∧
  pos 8 = pos 7 + 1 ∧
  pos 9 = pos 8 + n2 ∧
  pos 10 = pos 9 + 1 ∧
  pos 11 = pos 10 + m2.length ∧
  pos 12 = pos 11 + 1 ∧
  pos 13 = pos 12 + y.length ∧
  pos 14 = pos 13 + 1 ∧
  pos 15 = pos 14 + z.length ∧
  pos 15 = s.length ∧
  (∀ j : Fin 24, pos j ≤ s.length)

def HasFullSyntax (s : List EncSym) : Prop :=
  ∃ w y z, FormatDecomp s w y z ∧ HasTripleSyntax w

/-- 24-head scanner that places all 16 exact tape bookmarks (`0..15`) or rejects if malformed. -/
def stmtFindBounds {R : Type} : PMStmt EncSym 24 R :=
  .seq (stmtScanSeg 0 1 2 isVertexSym isMatSepSym)
    (.seq (stmtScanSeg 2 3 4 isBitEnc isItemSepSym)
      (.seq (stmtScanSeg 4 5 6 isVertexSym isMatSepSym)
        (.seq (stmtScanSeg 6 7 8 isBitEnc isItemSepSym)
          (.seq (stmtScanSeg 8 9 10 isVertexSym isMatSepSym)
            (.seq (stmtScanSeg 10 11 12 isBitEnc isSep)
              (.seq (stmtScanSeg 12 13 14 isInr isSep)
                (.seq (PMStmt.copyHead 14 15)
                  (.seq (PMStmt.advanceWhile 15 isInr)
                    (.ite (fun _ syms _ _ => (syms 15).isNone) .noop .reject)))))))))

/-- Helper: reconstruct a list from a chain of slices separated by single symbols. -/
private theorem list_split_at_pos {α : Type} (s : List α) (a b : ℕ) (hab : a ≤ b) (hb : b < s.length) :
    s.drop a = (s.drop a).take (b - a) ++ s[b] :: s.drop (b + 1) := by
  have h1 : s.drop a = (s.drop a).take (b - a) ++ (s.drop a).drop (b - a) := (List.take_append_drop _ _).symm
  have h2 : (s.drop a).drop (b - a) = s.drop b := by rw [List.drop_drop]; congr 1; omega
  have h3 : s.drop b = s[b] :: s.drop (b + 1) := List.drop_eq_getElem_cons hb
  conv_lhs => rw [h1, h2, h3]

private theorem slice_vertex_eq' (s : List EncSym) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ s.length)
    (h : ∀ i, a ≤ i → i < b → isVertexSym s[i]? = true) :
    (s.drop a).take (b - a) = (List.replicate (b - a) GraphSymbol.vertex).map (some ∘ Sum.inl) := by
  generalize hd : b - a = d
  induction d generalizing a with
  | zero => simp
  | succ d ih =>
      have ha : a < s.length := by omega
      have hcur := h a (le_refl _) (by omega)
      rw [List.getElem?_eq_getElem ha] at hcur
      have hva : s[a] = some (.inl .vertex) := by
        cases hv : s[a] with
        | none => rw [hv] at hcur; simp [isVertexSym] at hcur
        | some e => cases e with | inr _ => rw [hv] at hcur; simp [isVertexSym] at hcur | inl g => cases g <;> simp [hv, isVertexSym] at hcur ⊢
      rw [List.drop_eq_getElem_cons ha, hva, List.take_succ_cons, List.replicate_succ, List.map_cons,
          ih (a + 1) (by omega) (fun i h1 h2 => h i (by omega) h2) (by omega)]; rfl

private theorem slice_bit_eq' (s : List EncSym) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ s.length)
    (h : ∀ i, a ≤ i → i < b → isBitEnc s[i]? = true) :
    ∃ m : List GraphSymbol, m.length = b - a ∧ (∀ x ∈ m, isBitSym x = true) ∧
      (s.drop a).take (b - a) = m.map (some ∘ Sum.inl) := by
  generalize hd : b - a = d
  induction d generalizing a with
  | zero => exact ⟨[], by simp⟩
  | succ d ih =>
      have ha : a < s.length := by omega
      have hcur := h a (le_refl _) (by omega)
      rw [List.getElem?_eq_getElem ha] at hcur
      cases hv : s[a] with
      | none => rw [hv] at hcur; simp [isBitEnc] at hcur
      | some e => cases e with
        | inr _ => rw [hv] at hcur; simp [isBitEnc] at hcur
        | inl g =>
            have hg : isBitSym g = true := by cases g <;> simp [hv, isBitEnc, isBitSym] at hcur ⊢
            obtain ⟨ms, hlen, hbits, hslice⟩ := ih (a + 1) (by omega) (fun i h1 h2 => h i (by omega) h2) (by omega)
            refine ⟨g :: ms, by simp [hlen], fun x hx => ?_, ?_⟩
            · rcases List.mem_cons.mp hx with rfl | hm; exact hg; exact hbits x hm
            · rw [List.drop_eq_getElem_cons ha, hv, List.take_succ_cons, hslice]; rfl

private theorem slice_inr_eq' (s : List EncSym) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ s.length)
    (h : ∀ i, a ≤ i → i < b → isInr s[i]? = true) :
    ∃ y : List Bool, y.length = b - a ∧
      (s.drop a).take (b - a) = y.map (some ∘ Sum.inr) := by
  generalize hd : b - a = d
  induction d generalizing a with
  | zero => exact ⟨[], by simp⟩
  | succ d ih =>
      have ha : a < s.length := by omega
      have hcur := h a (le_refl _) (by omega)
      rw [List.getElem?_eq_getElem ha] at hcur
      cases hv : s[a] with
      | none => rw [hv] at hcur; simp [isInr] at hcur
      | some e => cases e with
        | inl _ => rw [hv] at hcur; simp [isInr] at hcur
        | inr c =>
            obtain ⟨ys, hlen, hslice⟩ := ih (a + 1) (by omega) (fun i h1 h2 => h i (by omega) h2) (by omega)
            refine ⟨c :: ys, by simp [hlen], ?_⟩
            rw [List.drop_eq_getElem_cons ha, hv, List.take_succ_cons, hslice]; rfl

private theorem update2_le {k L a b : ℕ} {p : Fin k → ℕ} {i1 i2 : Fin k}
    (hp : ∀ j, p j ≤ L) (ha : a ≤ L) (hb : b ≤ L) :
    ∀ j, Function.update (Function.update p i1 a) i2 b j ≤ L := by
  intro j
  by_cases h2 : j = i2
  · subst h2; simp [hb]
  · by_cases h1 : j = i1
    · subst h1; simp [h2, ha]
    · simp [h2, h1, hp j]

/-- Helper: exact element lookup in a string satisfying `FullBounds`. -/
theorem fullBounds_get_m0 {s w y z n0 m0 n1 m1 n2 m2 pos}
    (hb : FullBounds s pos w y z n0 m0 n1 m1 n2 m2) (i : ℕ) (hi : i < m0.length) :
    encBit s[pos 2 + i]? = symToBit (m0.getD i .noEdge) := by
  rcases hb with ⟨hfmt, ⟨htri, _, _, _⟩, h0, h1, h2, h3, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have hidx : pos 2 + i < w.length := by rw [htri]; simp; omega
  have hw_get : w[pos 2 + i]? = some (m0[i]'hi) := by
    rw [htri]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [List.getElem?_append_right (by simp; omega)]
    have hsub : pos 2 + i - (List.replicate n0 GraphSymbol.vertex).length = i + 1 := by simp; omega
    rw [hsub, List.getElem?_cons_succ, List.getElem?_append_left (by omega), List.getElem?_eq_getElem hi]
  have hs_get : s[pos 2 + i]? = some (some (.inl (m0[i]'hi))) := by
    rw [hfmt, List.getElem?_append_left (by simp [hidx]), List.getElem?_map, hw_get]; rfl
  rw [hs_get, List.getD_eq_getElem _ _ hi]
  cases m0[i] <;> rfl

theorem fullBounds_get_m1 {s w y z n0 m0 n1 m1 n2 m2 pos}
    (hb : FullBounds s pos w y z n0 m0 n1 m1 n2 m2) (i : ℕ) (hi : i < m1.length) :
    encBit s[pos 6 + i]? = symToBit (m1.getD i .noEdge) := by
  rcases hb with ⟨hfmt, ⟨htri, _, _, _⟩, h0, h1, h2, h3, h4, h5, h6, _, _, _, _, _, _, _, _, _, _, _⟩
  have hidx : pos 6 + i < w.length := by rw [htri]; simp; omega
  have hw_get : w[pos 6 + i]? = some (m1[i]'hi) := by
    rw [htri]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [List.getElem?_append_right (by simp; omega)]
    have hs1 : pos 6 + i - (List.replicate n0 GraphSymbol.vertex).length = m0.length + 1 + n1 + 1 + i + 1 := by simp; omega
    rw [hs1, List.getElem?_cons_succ, List.getElem?_append_right (by omega)]
    have hs2 : m0.length + 1 + n1 + 1 + i - m0.length = n1 + 1 + i + 1 := by omega
    rw [hs2, List.getElem?_cons_succ, List.getElem?_append_right (by simp; omega)]
    have hs3 : n1 + 1 + i - (List.replicate n1 GraphSymbol.vertex).length = i + 1 := by simp; omega
    rw [hs3, List.getElem?_cons_succ, List.getElem?_append_left (by omega), List.getElem?_eq_getElem hi]
  have hs_get : s[pos 6 + i]? = some (some (.inl (m1[i]'hi))) := by
    rw [hfmt, List.getElem?_append_left (by simp [hidx]), List.getElem?_map, hw_get]; rfl
  rw [hs_get, List.getD_eq_getElem _ _ hi]
  cases m1[i] <;> rfl

theorem fullBounds_get_m2 {s w y z n0 m0 n1 m1 n2 m2 pos}
    (hb : FullBounds s pos w y z n0 m0 n1 m1 n2 m2) (i : ℕ) (hi : i < m2.length) :
    encBit s[pos 10 + i]? = symToBit (m2.getD i .noEdge) := by
  rcases hb with ⟨hfmt, ⟨htri, _, _, _⟩, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _, _, _, _, _, _, _⟩
  have hidx : pos 10 + i < w.length := by rw [htri]; simp; omega
  have hw_get : w[pos 10 + i]? = some (m2[i]'hi) := by
    rw [htri]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [List.getElem?_append_right (by simp; omega)]
    have hs1 : pos 10 + i - (List.replicate n0 GraphSymbol.vertex).length = m0.length + 1 + n1 + 1 + m1.length + 1 + n2 + 1 + i + 1 := by simp; omega
    rw [hs1, List.getElem?_cons_succ, List.getElem?_append_right (by omega)]
    have hs2 : m0.length + 1 + n1 + 1 + m1.length + 1 + n2 + 1 + i - m0.length = n1 + 1 + m1.length + 1 + n2 + 1 + i + 1 := by omega
    rw [hs2, List.getElem?_cons_succ, List.getElem?_append_right (by simp; omega)]
    have hs3 : n1 + 1 + m1.length + 1 + n2 + 1 + i - (List.replicate n1 GraphSymbol.vertex).length = m1.length + 1 + n2 + 1 + i + 1 := by simp; omega
    rw [hs3, List.getElem?_cons_succ, List.getElem?_append_right (by omega)]
    have hs4 : m1.length + 1 + n2 + 1 + i - m1.length = n2 + 1 + i + 1 := by omega
    rw [hs4, List.getElem?_cons_succ, List.getElem?_append_right (by simp; omega)]
    have hs5 : n2 + 1 + i - (List.replicate n2 GraphSymbol.vertex).length = i + 1 := by simp; omega
    rw [hs5, List.getElem?_cons_succ, List.getElem?_eq_getElem hi]
  have hs_get : s[pos 10 + i]? = some (some (.inl (m2[i]'hi))) := by
    rw [hfmt, List.getElem?_append_left (by simp [hidx]), List.getElem?_map, hw_get]; rfl
  rw [hs_get, List.getD_eq_getElem _ _ hi]
  cases m2[i] <;> rfl

theorem fullBounds_get_y {s w y z n0 m0 n1 m1 n2 m2 pos}
    (hb : FullBounds s pos w y z n0 m0 n1 m1 n2 m2) (i : ℕ) (hi : i < y.length) :
    encBit s[pos 12 + i]? = y.getD i false := by
  rcases hb with ⟨hfmt, ⟨htri, _, _, _⟩, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, _, _, _, _, _⟩
  have hwlen : w.length = pos 11 := by rw [htri]; simp; omega
  have hs_get : s[pos 12 + i]? = some (some (.inr (y[i]'hi))) := by
    rw [hfmt, List.getElem?_append_right (by simp; omega)]
    have hsub : pos 12 + i - (w.map (some ∘ Sum.inl : GraphSymbol → EncSym)).length = i + 1 := by simp [hwlen]; omega
    rw [hsub, List.getElem?_cons_succ, List.getElem?_append_left (by simp [hi]), List.getElem?_map, List.getElem?_eq_getElem hi]; rfl
  rw [hs_get, List.getD_eq_getElem _ _ hi]
  cases y[i] <;> rfl

theorem fullBounds_get_z {s w y z n0 m0 n1 m1 n2 m2 pos}
    (hb : FullBounds s pos w y z n0 m0 n1 m1 n2 m2) (i : ℕ) (hi : i < z.length) :
    encBit s[pos 14 + i]? = z.getD i false := by
  rcases hb with ⟨hfmt, ⟨htri, _, _, _⟩, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, _, _, _⟩
  have hwlen : w.length = pos 11 := by rw [htri]; simp; omega
  have hs_get : s[pos 14 + i]? = some (some (.inr (z[i]'hi))) := by
    rw [hfmt, List.getElem?_append_right (by simp; omega)]
    have hs1 : pos 14 + i - (w.map (some ∘ Sum.inl : GraphSymbol → EncSym)).length = y.length + 1 + i + 1 := by simp [hwlen]; omega
    rw [hs1, List.getElem?_cons_succ, List.getElem?_append_right (by simp; omega)]
    have hs2 : y.length + 1 + i - (y.map (some ∘ Sum.inr : Bool → EncSym)).length = i + 1 := by simp; omega
    rw [hs2, List.getElem?_cons_succ, List.getElem?_map, List.getElem?_eq_getElem hi]; rfl
  rw [hs_get, List.getD_eq_getElem _ _ hi]
  cases z[i] <;> rfl

set_option maxHeartbeats 800000 in
open Classical in
/-- Exact spec for `stmtFindBounds` starting from `fun _ => 0`! -/
theorem execs_findBounds {R : Type} (s : List EncSym) (r : R) :
    if HasFullSyntax s then
      ∃ t ≤ 80 * (s.length + 1), ∃ pos,
        (∃ w y z n0 m0 n1 m1 n2 m2, FullBounds s pos w y z n0 m0 n1 m1 n2 m2) ∧
        PMStmt.Execs (stmtFindBounds : PMStmt EncSym 24 R) s r (fun _ => 0) t (.done r pos)
    else
      ∃ t ≤ 80 * (s.length + 1), ∃ pout,
        PMStmt.Execs (stmtFindBounds : PMStmt EncSym 24 R) s r (fun _ => 0) t (.rejected pout) := by
  -- Helper: if `FormatDecomp s w y z ∧ TripleSyntaxDecomp w n0 m0 n1 m1 n2 m2`, each boundary `q` is uniquely forced!
  have hforced : ∀ (w y z n0 m0 n1 m1 n2 m2),
      FormatDecomp s w y z → TripleSyntaxDecomp w n0 m0 n1 m1 n2 m2 →
      ∃ p : Fin 24 → ℕ, FullBounds s p w y z n0 m0 n1 m1 n2 m2 := by
    intro w y z n0 m0 n1 m1 n2 m2 hfmt htri
    have hwlen : w.length = n0 + 1 + m0.length + 1 + n1 + 1 + m1.length + 1 + n2 + 1 + m2.length := by
      rw [htri.1]; simp; omega
    have hslen : s.length = w.length + 1 + y.length + 1 + z.length := by
      rw [hfmt]; simp; omega
    let p : Fin 24 → ℕ := fun j =>
      match j.val with
      | 0 => 0
      | 1 => n0
      | 2 => n0 + 1
      | 3 => n0 + 1 + m0.length
      | 4 => n0 + 1 + m0.length + 1
      | 5 => n0 + 1 + m0.length + 1 + n1
      | 6 => n0 + 1 + m0.length + 1 + n1 + 1
      | 7 => n0 + 1 + m0.length + 1 + n1 + 1 + m1.length
      | 8 => n0 + 1 + m0.length + 1 + n1 + 1 + m1.length + 1
      | 9 => n0 + 1 + m0.length + 1 + n1 + 1 + m1.length + 1 + n2
      | 10 => n0 + 1 + m0.length + 1 + n1 + 1 + m1.length + 1 + n2 + 1
      | 11 => n0 + 1 + m0.length + 1 + n1 + 1 + m1.length + 1 + n2 + 1 + m2.length
      | 12 => w.length + 1
      | 13 => w.length + 1 + y.length
      | 14 => w.length + 1 + y.length + 1
      | 15 => w.length + 1 + y.length + 1 + z.length
      | _ => 0
    refine ⟨p, hfmt, htri, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [p]; omega
    · simp [p]; try omega
    · simp [p]; try omega
    · simp [p]; try omega
    · simp [p]; try omega
    · intro j; fin_cases j <;> simp [p] <;> omega
  -- Helper: from `FullBounds s p ...`, uniqueness of the first false index for any segment!
  have huniq : ∀ (a b q : ℕ) (pred : Option EncSym → Bool),
      a ≤ b → a ≤ q →
      (∀ i, a ≤ i → i < b → pred s[i]? = true) → pred s[b]? = false →
      (∀ i, a ≤ i → i < q → pred s[i]? = true) → pred s[q]? = false → q = b := by
    intro a b q pred hab haq hmb heb hmq heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hmb q haq hlt; rw [heq] at this; cases this
    · have := hmq b hab hgt; rw [heb] at this; cases this
  -- Run the 7 `execs_scanSeg` calls + final `advanceWhile`!
  set p0 : Fin 24 → ℕ := fun _ => 0
  have hp0L : ∀ j, p0 j ≤ s.length := fun _ => Nat.zero_le _
  obtain ⟨q1, hq1a, hq1L, hm1, he1, hs1⟩ := execs_scanSeg (R := R) s (by decide : (1 : Fin 24) ≠ 0) (by decide : (2 : Fin 24) ≠ 1) isVertexSym isMatSepSym rfl rfl r p0 hp0L
  -- Helper lemma: if `HasFullSyntax s`, then every separator matches and `stmtFindBounds` reaches `.done`!
  -- Actually let's run sequentially through all 7 checks using a clean helper!
  have hfail_reject : ∀ (t : ℕ) (pout : Fin 24 → ℕ),
      t ≤ 80 * (s.length + 1) → PMStmt.Execs stmtFindBounds s r p0 t (.rejected pout) →
      (¬ HasFullSyntax s) →
      (if HasFullSyntax s then
        ∃ t ≤ 80 * (s.length + 1), ∃ pos,
          (∃ w y z n0 m0 n1 m1 n2 m2, FullBounds s pos w y z n0 m0 n1 m1 n2 m2) ∧
          PMStmt.Execs (stmtFindBounds : PMStmt EncSym 24 R) s r p0 t (.done r pos)
      else
        ∃ t ≤ 80 * (s.length + 1), ∃ pout,
          PMStmt.Execs (stmtFindBounds : PMStmt EncSym 24 R) s r p0 t (.rejected pout)) := by
    intro t pout ht hex hno
    rw [if_neg hno]
    exact ⟨t, ht, pout, hex⟩
  -- For any `HasFullSyntax s`, verify each of the 8 segments matches the forced positions!
  have hseg_val : ∀ (w y z n0 m0 n1 m1 n2 m2 pf), FullBounds s pf w y z n0 m0 n1 m1 n2 m2 →
      (∀ i, 0 ≤ i → i < pf 1 → isVertexSym s[i]? = true) ∧ isMatSepSym s[pf 1]? = true ∧ isVertexSym s[pf 1]? = false ∧
      (∀ i, pf 2 ≤ i → i < pf 3 → isBitEnc s[i]? = true) ∧ isItemSepSym s[pf 3]? = true ∧ isBitEnc s[pf 3]? = false ∧
      (∀ i, pf 4 ≤ i → i < pf 5 → isVertexSym s[i]? = true) ∧ isMatSepSym s[pf 5]? = true ∧ isVertexSym s[pf 5]? = false ∧
      (∀ i, pf 6 ≤ i → i < pf 7 → isBitEnc s[i]? = true) ∧ isItemSepSym s[pf 7]? = true ∧ isBitEnc s[pf 7]? = false ∧
      (∀ i, pf 8 ≤ i → i < pf 9 → isVertexSym s[i]? = true) ∧ isMatSepSym s[pf 9]? = true ∧ isVertexSym s[pf 9]? = false ∧
      (∀ i, pf 10 ≤ i → i < pf 11 → isBitEnc s[i]? = true) ∧ isSep s[pf 11]? = true ∧ isBitEnc s[pf 11]? = false ∧
      (∀ i, pf 12 ≤ i → i < pf 13 → isInr s[i]? = true) ∧ isSep s[pf 13]? = true ∧ isInr s[pf 13]? = false ∧
      (∀ i, pf 14 ≤ i → i < pf 15 → isInr s[i]? = true) ∧ (s[pf 15]?).isNone = true := by
    intro w y z n0 m0 n1 m1 n2 m2 pf hfb
    rcases hfb with ⟨hfmt, ⟨htri, hm0b, hm1b, hm2b⟩, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h15L, _⟩
    have hwlen : w.length = pf 11 := by rw [htri]; simp; omega
    have hgetW : ∀ j (hj : j < w.length), s[j]? = some (some (.inl (w[j]'hj))) := by
      intro j hj; rw [hfmt, List.getElem?_append_left (by simp [hj]), List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
    have hbit_enc : ∀ g : GraphSymbol, isBitSym g = true → isBitEnc (some (some (.inl g))) = true := by
      intro g hg; cases g <;> simp [isBitSym, isBitEnc] at hg ⊢
    -- Helper: element of `w` by flat append expansion
    have hflat : w = List.replicate n0 .vertex ++ .matrixSep :: (m0 ++ .itemSep :: (List.replicate n1 .vertex ++ .matrixSep :: (m1 ++ .itemSep :: (List.replicate n2 .vertex ++ .matrixSep :: m2)))) := by
      rw [htri]; simp only [List.append_assoc, List.cons_append, List.nil_append]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i _ hi
      rw [hgetW i (by omega)]
      have : w[i]'(by omega) = .vertex := by
        have h' : w[i]? = some .vertex := by rw [hflat, List.getElem?_append_left (by simp; omega)]; simp [show i < n0 by omega]
        simpa [List.getElem?_eq_getElem (show i < w.length by omega)] using h'
      rw [this]; rfl
    · rw [hgetW (pf 1) (by omega)]
      have : w[pf 1]'(by omega) = .matrixSep := by
        have h' : w[pf 1]? = some .matrixSep := by rw [hflat, List.getElem?_append_right (by simp; omega)]; simp [h1]
        simpa [List.getElem?_eq_getElem (show pf 1 < w.length by omega)] using h'
      rw [this]; rfl
    · rw [hgetW (pf 1) (by omega)]
      have : w[pf 1]'(by omega) = .matrixSep := by
        have h' : w[pf 1]? = some .matrixSep := by rw [hflat, List.getElem?_append_right (by simp; omega)]; simp [h1]
        simpa [List.getElem?_eq_getElem (show pf 1 < w.length by omega)] using h'
      rw [this]; rfl
    · intro i hi1 hi2
      rw [hgetW i (by omega)]
      have hmi : i - pf 2 < m0.length := by omega
      have : w[i]'(by omega) = m0[i - pf 2]'hmi := by
        have h' : w[i]? = some (m0[i - pf 2]'hmi) := by
          rw [hflat, List.getElem?_append_right (by simp; omega)]
          have hs : i - (List.replicate n0 GraphSymbol.vertex).length = (i - pf 2) + 1 := by simp; omega
          rw [hs, List.getElem?_cons_succ, List.getElem?_append_left hmi, List.getElem?_eq_getElem hmi]
        simpa [List.getElem?_eq_getElem (show i < w.length by omega)] using h'
      rw [this]; exact hbit_enc _ (hm0b _ (List.getElem_mem hmi))
    · rw [hgetW (pf 3) (by omega)]
      have : w[pf 3]'(by omega) = .itemSep := by
        have h' : w[pf 3]? = some .itemSep := by
          rw [hflat, List.getElem?_append_right (by simp; omega)]
          have hs : pf 3 - (List.replicate n0 GraphSymbol.vertex).length = m0.length + 1 := by simp; omega
          rw [hs, List.getElem?_cons_succ, List.getElem?_append_right (le_refl _)]; simp
        simpa [List.getElem?_eq_getElem (show pf 3 < w.length by omega)] using h'
      rw [this]; rfl
    · rw [hgetW (pf 3) (by omega)]
      have : w[pf 3]'(by omega) = .itemSep := by
        have h' : w[pf 3]? = some .itemSep := by
          rw [hflat, List.getElem?_append_right (by simp; omega)]
          have hs : pf 3 - (List.replicate n0 GraphSymbol.vertex).length = m0.length + 1 := by simp; omega
          rw [hs, List.getElem?_cons_succ, List.getElem?_append_right (le_refl _)]; simp
        simpa [List.getElem?_eq_getElem (show pf 3 < w.length by omega)] using h'
      rw [this]; rfl
    · intro i hi1 hi2
      rw [hgetW i (by omega)]
      have : w[i]'(by omega) = .vertex := by
        have h' : w[i]? = some .vertex := by
          rw [hflat, List.getElem?_append_right (by simp; omega)]
          have hs1 : i - (List.replicate n0 GraphSymbol.vertex).length = (m0.length + 1 + (i - pf 4)) + 1 := by simp; omega
          rw [hs1, List.getElem?_cons_succ, List.getElem?_append_right (by omega)]
          have hs2 : m0.length + 1 + (i - pf 4) - m0.length = (i - pf 4) + 1 := by omega
          rw [hs2, List.getElem?_cons_succ, List.getElem?_append_left (by simp; omega)]; simp [show i - pf 4 < n1 by omega]
        simpa [List.getElem?_eq_getElem (show i < w.length by omega)] using h'
      rw [this]; rfl
    · rw [hgetW (pf 5) (by omega)]
      have : w[pf 5]'(by omega) = .matrixSep := by
        have h' : w[pf 5]? = some .matrixSep := by
          rw [hflat, List.getElem?_append_right (by simp; omega)]
          have hs1 : pf 5 - (List.replicate n0 GraphSymbol.vertex).length = (m0.length + 1 + n1) + 1 := by simp; omega
          rw [hs1, List.getElem?_cons_succ, List.getElem?_append_right (by omega)]
          have hs2 : m0.length + 1 + n1 - m0.length = n1 + 1 := by omega
          rw [hs2, List.getElem?_cons_succ, List.getElem?_append_right (by simp)]; simp
        simpa [List.getElem?_eq_getElem (show pf 5 < w.length by omega)] using h'
      rw [this]; rfl
    · rw [hgetW (pf 5) (by omega)]
      have : w[pf 5]'(by omega) = .matrixSep := by
        have h' : w[pf 5]? = some .matrixSep := by
          rw [hflat, List.getElem?_append_right (by simp; omega)]
          have hs1 : pf 5 - (List.replicate n0 GraphSymbol.vertex).length = (m0.length + 1 + n1) + 1 := by simp; omega
          rw [hs1, List.getElem?_cons_succ, List.getElem?_append_right (by omega)]
          have hs2 : m0.length + 1 + n1 - m0.length = n1 + 1 := by omega
          rw [hs2, List.getElem?_cons_succ, List.getElem?_append_right (by simp)]; simp
        simpa [List.getElem?_eq_getElem (show pf 5 < w.length by omega)] using h'
      rw [this]; rfl
    · intro i hi1 hi2
      rw [hgetW i (by omega)]
      have hmi : i - pf 6 < m1.length := by omega
      have : w[i]'(by omega) = m1[i - pf 6]'hmi := by
        have h' : w[i]? = some (m1[i - pf 6]'hmi) := by
          rw [hflat, List.getElem?_append_right (by simp; omega)]
          have hs1 : i - (List.replicate n0 GraphSymbol.vertex).length = (m0.length + 1 + n1 + 1 + (i - pf 6)) + 1 := by simp; omega
          rw [hs1, List.getElem?_cons_succ, List.getElem?_append_right (by omega)]
          have hs2 : m0.length + 1 + n1 + 1 + (i - pf 6) - m0.length = (n1 + 1 + (i - pf 6)) + 1 := by omega
          rw [hs2, List.getElem?_cons_succ, List.getElem?_append_right (by simp; omega)]
          have hs3 : n1 + 1 + (i - pf 6) - (List.replicate n1 GraphSymbol.vertex).length = (i - pf 6) + 1 := by simp; omega
          rw [hs3, List.getElem?_cons_succ, List.getElem?_append_left hmi, List.getElem?_eq_getElem hmi]
        simpa [List.getElem?_eq_getElem (show i < w.length by omega)] using h'
      rw [this]; exact hbit_enc _ (hm1b _ (List.getElem_mem hmi))
    · rw [hgetW (pf 7) (by omega)]
      have : w[pf 7]'(by omega) = .itemSep := by
        have h' : w[pf 7]? = some .itemSep := by
          rw [hflat, List.getElem?_append_right (by simp; omega)]
          have hs1 : pf 7 - (List.replicate n0 GraphSymbol.vertex).length = (m0.length + 1 + n1 + 1 + m1.length) + 1 := by simp; omega
          rw [hs1, List.getElem?_cons_succ, List.getElem?_append_right (by omega)]
          have hs2 : m0.length + 1 + n1 + 1 + m1.length - m0.length = (n1 + 1 + m1.length) + 1 := by omega
          rw [hs2, List.getElem?_cons_succ, List.getElem?_append_right (by simp; omega)]
          have hs3 : n1 + 1 + m1.length - (List.replicate n1 GraphSymbol.vertex).length = m1.length + 1 := by simp; omega
          rw [hs3, List.getElem?_cons_succ, List.getElem?_append_right (le_refl _)]; simp
        simpa [List.getElem?_eq_getElem (show pf 7 < w.length by omega)] using h'
      rw [this]; rfl
    · rw [hgetW (pf 7) (by omega)]
      have : w[pf 7]'(by omega) = .itemSep := by
        have h' : w[pf 7]? = some .itemSep := by
          rw [hflat, List.getElem?_append_right (by simp; omega)]
          have hs1 : pf 7 - (List.replicate n0 GraphSymbol.vertex).length = (m0.length + 1 + n1 + 1 + m1.length) + 1 := by simp; omega
          rw [hs1, List.getElem?_cons_succ, List.getElem?_append_right (by omega)]
          have hs2 : m0.length + 1 + n1 + 1 + m1.length - m0.length = (n1 + 1 + m1.length) + 1 := by omega
          rw [hs2, List.getElem?_cons_succ, List.getElem?_append_right (by simp; omega)]
          have hs3 : n1 + 1 + m1.length - (List.replicate n1 GraphSymbol.vertex).length = m1.length + 1 := by simp; omega
          rw [hs3, List.getElem?_cons_succ, List.getElem?_append_right (le_refl _)]; simp
        simpa [List.getElem?_eq_getElem (show pf 7 < w.length by omega)] using h'
      rw [this]; rfl
    · intro i hi1 hi2
      rw [hgetW i (by omega)]
      have : w[i]'(by omega) = .vertex := by
        have h' : w[i]? = some .vertex := by
          rw [hflat, List.getElem?_append_right (by simp; omega)]
          have hs1 : i - (List.replicate n0 GraphSymbol.vertex).length = (m0.length + 1 + n1 + 1 + m1.length + 1 + (i - pf 8)) + 1 := by simp; omega
          rw [hs1, List.getElem?_cons_succ, List.getElem?_append_right (by omega)]
          have hs2 : m0.length + 1 + n1 + 1 + m1.length + 1 + (i - pf 8) - m0.length = (n1 + 1 + m1.length + 1 + (i - pf 8)) + 1 := by omega
          rw [hs2, List.getElem?_cons_succ, List.getElem?_append_right (by simp; omega)]
          have hs3 : n1 + 1 + m1.length + 1 + (i - pf 8) - (List.replicate n1 GraphSymbol.vertex).length = (m1.length + 1 + (i - pf 8)) + 1 := by simp; omega
          rw [hs3, List.getElem?_cons_succ, List.getElem?_append_right (by omega)]
          have hs4 : m1.length + 1 + (i - pf 8) - m1.length = (i - pf 8) + 1 := by omega
          rw [hs4, List.getElem?_cons_succ, List.getElem?_append_left (by simp; omega)]; simp [show i - pf 8 < n2 by omega]
        simpa [List.getElem?_eq_getElem (show i < w.length by omega)] using h'
      rw [this]; rfl
    · rw [hgetW (pf 9) (by omega)]
      have : w[pf 9]'(by omega) = .matrixSep := by
        have h' : w[pf 9]? = some .matrixSep := by
          rw [hflat, List.getElem?_append_right (by simp; omega)]
          have hs1 : pf 9 - (List.replicate n0 GraphSymbol.vertex).length = (m0.length + 1 + n1 + 1 + m1.length + 1 + n2) + 1 := by simp; omega
          rw [hs1, List.getElem?_cons_succ, List.getElem?_append_right (by omega)]
          have hs2 : m0.length + 1 + n1 + 1 + m1.length + 1 + n2 - m0.length = (n1 + 1 + m1.length + 1 + n2) + 1 := by omega
          rw [hs2, List.getElem?_cons_succ, List.getElem?_append_right (by simp; omega)]
          have hs3 : n1 + 1 + m1.length + 1 + n2 - (List.replicate n1 GraphSymbol.vertex).length = (m1.length + 1 + n2) + 1 := by simp; omega
          rw [hs3, List.getElem?_cons_succ, List.getElem?_append_right (by omega)]
          have hs4 : m1.length + 1 + n2 - m1.length = n2 + 1 := by omega
          rw [hs4, List.getElem?_cons_succ, List.getElem?_append_right (by simp)]; simp
        simpa [List.getElem?_eq_getElem (show pf 9 < w.length by omega)] using h'
      rw [this]; rfl
    · rw [hgetW (pf 9) (by omega)]
      have : w[pf 9]'(by omega) = .matrixSep := by
        have h' : w[pf 9]? = some .matrixSep := by
          rw [hflat, List.getElem?_append_right (by simp; omega)]
          have hs1 : pf 9 - (List.replicate n0 GraphSymbol.vertex).length = (m0.length + 1 + n1 + 1 + m1.length + 1 + n2) + 1 := by simp; omega
          rw [hs1, List.getElem?_cons_succ, List.getElem?_append_right (by omega)]
          have hs2 : m0.length + 1 + n1 + 1 + m1.length + 1 + n2 - m0.length = (n1 + 1 + m1.length + 1 + n2) + 1 := by omega
          rw [hs2, List.getElem?_cons_succ, List.getElem?_append_right (by simp; omega)]
          have hs3 : n1 + 1 + m1.length + 1 + n2 - (List.replicate n1 GraphSymbol.vertex).length = (m1.length + 1 + n2) + 1 := by simp; omega
          rw [hs3, List.getElem?_cons_succ, List.getElem?_append_right (by omega)]
          have hs4 : m1.length + 1 + n2 - m1.length = n2 + 1 := by omega
          rw [hs4, List.getElem?_cons_succ, List.getElem?_append_right (by simp)]; simp
        simpa [List.getElem?_eq_getElem (show pf 9 < w.length by omega)] using h'
      rw [this]; rfl
    · intro i hi1 hi2
      rw [hgetW i (by omega)]
      have hmi : i - pf 10 < m2.length := by omega
      have : w[i]'(by omega) = m2[i - pf 10]'hmi := by
        have h' : w[i]? = some (m2[i - pf 10]'hmi) := by
          rw [hflat, List.getElem?_append_right (by simp; omega)]
          have hs1 : i - (List.replicate n0 GraphSymbol.vertex).length = (m0.length + 1 + n1 + 1 + m1.length + 1 + n2 + 1 + (i - pf 10)) + 1 := by simp; omega
          rw [hs1, List.getElem?_cons_succ, List.getElem?_append_right (by omega)]
          have hs2 : m0.length + 1 + n1 + 1 + m1.length + 1 + n2 + 1 + (i - pf 10) - m0.length = (n1 + 1 + m1.length + 1 + n2 + 1 + (i - pf 10)) + 1 := by omega
          rw [hs2, List.getElem?_cons_succ, List.getElem?_append_right (by simp; omega)]
          have hs3 : n1 + 1 + m1.length + 1 + n2 + 1 + (i - pf 10) - (List.replicate n1 GraphSymbol.vertex).length = (m1.length + 1 + n2 + 1 + (i - pf 10)) + 1 := by simp; omega
          rw [hs3, List.getElem?_cons_succ, List.getElem?_append_right (by omega)]
          have hs4 : m1.length + 1 + n2 + 1 + (i - pf 10) - m1.length = (n2 + 1 + (i - pf 10)) + 1 := by omega
          rw [hs4, List.getElem?_cons_succ, List.getElem?_append_right (by simp; omega)]
          have hs5 : n2 + 1 + (i - pf 10) - (List.replicate n2 GraphSymbol.vertex).length = (i - pf 10) + 1 := by simp; omega
          rw [hs5, List.getElem?_cons_succ, List.getElem?_eq_getElem hmi]
        simpa [List.getElem?_eq_getElem (show i < w.length by omega)] using h'
      rw [this]; exact hbit_enc _ (hm2b _ (List.getElem_mem hmi))
    · have : s[pf 11]? = some none := by rw [hfmt, List.getElem?_append_right (by simp [hwlen])]; simp [hwlen]
      rw [this]; rfl
    · have : s[pf 11]? = some none := by rw [hfmt, List.getElem?_append_right (by simp [hwlen])]; simp [hwlen]
      rw [this]; rfl
    · intro i hi1 hi2
      have hyi : i - pf 12 < y.length := by omega
      have : s[i]? = some (some (.inr (y[i - pf 12]'hyi))) := by
        rw [hfmt, List.getElem?_append_right (by simp [hwlen]; omega)]
        have hs : i - (w.map (some ∘ Sum.inl : GraphSymbol → EncSym)).length = (i - pf 12) + 1 := by simp [hwlen]; omega
        rw [hs, List.getElem?_cons_succ, List.getElem?_append_left (by simp [hyi]), List.getElem?_map, List.getElem?_eq_getElem hyi]; rfl
      rw [this]; rfl
    · have : s[pf 13]? = some none := by
        rw [hfmt, List.getElem?_append_right (by simp [hwlen]; omega)]
        have hs : pf 13 - (w.map (some ∘ Sum.inl : GraphSymbol → EncSym)).length = y.length + 1 := by simp [hwlen]; omega
        rw [hs, List.getElem?_cons_succ, List.getElem?_append_right (by simp)]; simp
      rw [this]; rfl
    · have : s[pf 13]? = some none := by
        rw [hfmt, List.getElem?_append_right (by simp [hwlen]; omega)]
        have hs : pf 13 - (w.map (some ∘ Sum.inl : GraphSymbol → EncSym)).length = y.length + 1 := by simp [hwlen]; omega
        rw [hs, List.getElem?_cons_succ, List.getElem?_append_right (by simp)]; simp
      rw [this]; rfl
    · intro i hi1 hi2
      have hzi : i - pf 14 < z.length := by omega
      have : s[i]? = some (some (.inr (z[i - pf 14]'hzi))) := by
        rw [hfmt, List.getElem?_append_right (by simp [hwlen]; omega)]
        have hs1 : i - (w.map (some ∘ Sum.inl : GraphSymbol → EncSym)).length = (y.length + 1 + (i - pf 14)) + 1 := by simp [hwlen]; omega
        rw [hs1, List.getElem?_cons_succ, List.getElem?_append_right (by simp; omega)]
        have hs2 : y.length + 1 + (i - pf 14) - (y.map (some ∘ Sum.inr : Bool → EncSym)).length = (i - pf 14) + 1 := by simp; omega
        rw [hs2, List.getElem?_cons_succ, List.getElem?_map, List.getElem?_eq_getElem hzi]; rfl
      rw [this]; rfl
    · rw [h15L, List.getElem?_eq_none (le_refl _)]; rfl
  -- Now chain the 7 scanSeg steps + final advanceWhile!
  by_cases hc1 : isMatSepSym s[q1]? = true
  · simp only [hc1, ↓reduceIte] at hs1
    obtain ⟨hq1lt, t1, ht1, hex1⟩ := hs1
    set p1 := Function.update (Function.update p0 1 q1) 2 (q1 + 1)
    have hp1L : ∀ j, p1 j ≤ s.length := update2_le hp0L hq1L (by omega)
    obtain ⟨q3, hq3a, hq3L, hm3, he3, hs3⟩ := execs_scanSeg (R := R) s (by decide : (3 : Fin 24) ≠ 2) (by decide : (4 : Fin 24) ≠ 3) isBitEnc isItemSepSym rfl rfl r p1 hp1L
    by_cases hc3 : isItemSepSym s[q3]? = true
    · simp only [hc3, ↓reduceIte] at hs3
      obtain ⟨hq3lt, t3, ht3, hex3⟩ := hs3
      set p3 := Function.update (Function.update p1 3 q3) 4 (q3 + 1)
      have hp3L : ∀ j, p3 j ≤ s.length := update2_le hp1L hq3L (by omega)
      obtain ⟨q5, hq5a, hq5L, hm5, he5, hs5⟩ := execs_scanSeg (R := R) s (by decide : (5 : Fin 24) ≠ 4) (by decide : (6 : Fin 24) ≠ 5) isVertexSym isMatSepSym rfl rfl r p3 hp3L
      by_cases hc5 : isMatSepSym s[q5]? = true
      · simp only [hc5, ↓reduceIte] at hs5
        obtain ⟨hq5lt, t5, ht5, hex5⟩ := hs5
        set p5 := Function.update (Function.update p3 5 q5) 6 (q5 + 1)
        have hp5L : ∀ j, p5 j ≤ s.length := update2_le hp3L hq5L (by omega)
        obtain ⟨q7, hq7a, hq7L, hm7, he7, hs7⟩ := execs_scanSeg (R := R) s (by decide : (7 : Fin 24) ≠ 6) (by decide : (8 : Fin 24) ≠ 7) isBitEnc isItemSepSym rfl rfl r p5 hp5L
        by_cases hc7 : isItemSepSym s[q7]? = true
        · simp only [hc7, ↓reduceIte] at hs7
          obtain ⟨hq7lt, t7, ht7, hex7⟩ := hs7
          set p7 := Function.update (Function.update p5 7 q7) 8 (q7 + 1)
          have hp7L : ∀ j, p7 j ≤ s.length := update2_le hp5L hq7L (by omega)
          obtain ⟨q9, hq9a, hq9L, hm9, he9, hs9⟩ := execs_scanSeg (R := R) s (by decide : (9 : Fin 24) ≠ 8) (by decide : (10 : Fin 24) ≠ 9) isVertexSym isMatSepSym rfl rfl r p7 hp7L
          by_cases hc9 : isMatSepSym s[q9]? = true
          · simp only [hc9, ↓reduceIte] at hs9
            obtain ⟨hq9lt, t9, ht9, hex9⟩ := hs9
            set p9 := Function.update (Function.update p7 9 q9) 10 (q9 + 1)
            have hp9L : ∀ j, p9 j ≤ s.length := update2_le hp7L hq9L (by omega)
            obtain ⟨q11, hq11a, hq11L, hm11, he11, hs11⟩ := execs_scanSeg (R := R) s (by decide : (11 : Fin 24) ≠ 10) (by decide : (12 : Fin 24) ≠ 11) isBitEnc isSep rfl rfl r p9 hp9L
            by_cases hc11 : isSep s[q11]? = true
            · simp only [hc11, ↓reduceIte] at hs11
              obtain ⟨hq11lt, t11, ht11, hex11⟩ := hs11
              set p11 := Function.update (Function.update p9 11 q11) 12 (q11 + 1)
              have hp11L : ∀ j, p11 j ≤ s.length := update2_le hp9L hq11L (by omega)
              obtain ⟨q13, hq13a, hq13L, hm13, he13, hs13⟩ := execs_scanSeg (R := R) s (by decide : (13 : Fin 24) ≠ 12) (by decide : (14 : Fin 24) ≠ 13) isInr isSep rfl rfl r p11 hp11L
              by_cases hc13 : isSep s[q13]? = true
              · simp only [hc13, ↓reduceIte] at hs13
                obtain ⟨hq13lt, t13, ht13, hex13⟩ := hs13
                set p13 := Function.update (Function.update p11 13 q13) 14 (q13 + 1)
                have hp13L : ∀ j, p13 j ≤ s.length := update2_le hp11L hq13L (by omega)
                have hcp15 := PMStmt.execs_copyHead (R := R) s (by decide : (15 : Fin 24) ≠ 14) r p13 (hp13L 14)
                set p14 := Function.update p13 15 (p13 14)
                obtain ⟨q15, hq15a, hq15L, hm15, he15⟩ := exists_first_false s isInr rfl (q13 + 1) (by omega)
                have ha15 := PMStmt.execs_advanceWhile (R := R) s (15 : Fin 24) isInr rfl r p14 q15 (by simp [p14, p13]; omega) hq15L (by simpa [p14, p13] using hm15) he15
                set p15 := Function.update p14 15 q15
                have hp15_eq : p15 = Function.update p13 15 q15 := by funext j; by_cases hj : j = 15 <;> simp [p15, p14, hj]
                rw [hp15_eq] at ha15
                by_cases hend : (s[q15]?).isNone = true
                · have hq15_eq : q15 = s.length := by
                    by_contra hne; have hlt : q15 < s.length := by omega
                    rw [List.getElem?_eq_getElem hlt] at hend; simp at hend
                  have hite := (PMStmt.execs_ite_true (cond := fun _ syms _ _ => (syms 15).isNone) (s₁ := .noop) (s₂ := .reject) (s := s) (r := r) (pos := Function.update p13 15 q15) (by dsimp only; simp [hend])).1 r _ (PMStmt.execs_noop s r _)
                  have hall := PMStmt.execs_seq_done hex1 (PMStmt.execs_seq_done hex3 (PMStmt.execs_seq_done hex5 (PMStmt.execs_seq_done hex7 (PMStmt.execs_seq_done hex9 (PMStmt.execs_seq_done hex11 (PMStmt.execs_seq_done hex13 (PMStmt.execs_seq_done hcp15 (PMStmt.execs_seq_done ha15 hite))))))))
                  -- Reconstruct w, y, z, n0, m0, n1, m1, n2, m2 from slices!
                  have hv0 := slice_vertex_eq' s 0 q1 (Nat.zero_le _) hq1L (by simpa [p0] using hm1)
                  obtain ⟨m0, hm0L, hm0b, hm0s⟩ := slice_bit_eq' s (q1 + 1) q3 (by simpa [p1] using hq3a) hq3L (by simpa [p1] using hm3)
                  have hv1 := slice_vertex_eq' s (q3 + 1) q5 (by simpa [p3] using hq5a) hq5L (by simpa [p3] using hm5)
                  obtain ⟨m1, hm1L, hm1b, hm1s⟩ := slice_bit_eq' s (q5 + 1) q7 (by simpa [p5] using hq7a) hq7L (by simpa [p5] using hm7)
                  have hv2 := slice_vertex_eq' s (q7 + 1) q9 (by simpa [p7] using hq9a) hq9L (by simpa [p7] using hm9)
                  obtain ⟨m2, hm2L, hm2b, hm2s⟩ := slice_bit_eq' s (q9 + 1) q11 (by simpa [p9] using hq11a) hq11L (by simpa [p9] using hm11)
                  obtain ⟨y, hyL, hys⟩ := slice_inr_eq' s (q11 + 1) q13 (by simpa [p11] using hq13a) hq13L (by simpa [p11] using hm13)
                  obtain ⟨z, hzL, hzs⟩ := slice_inr_eq' s (q13 + 1) s.length (by omega) (le_refl _) (by simpa [hq15_eq] using hm15)
                  have hs_q1 : s[q1] = some (.inl .matrixSep) := by
                    rw [List.getElem?_eq_getElem hq1lt] at hc1
                    cases hv : s[q1] with | none => simp [hv, isMatSepSym] at hc1 | some e => cases e with | inr _ => simp [hv, isMatSepSym] at hc1 | inl g => cases g <;> simp [hv, isMatSepSym] at hc1 ⊢
                  have hs_q3 : s[q3] = some (.inl .itemSep) := by
                    rw [List.getElem?_eq_getElem hq3lt] at hc3
                    cases hv : s[q3] with | none => simp [hv, isItemSepSym] at hc3 | some e => cases e with | inr _ => simp [hv, isItemSepSym] at hc3 | inl g => cases g <;> simp [hv, isItemSepSym] at hc3 ⊢
                  have hs_q5 : s[q5] = some (.inl .matrixSep) := by
                    rw [List.getElem?_eq_getElem hq5lt] at hc5
                    cases hv : s[q5] with | none => simp [hv, isMatSepSym] at hc5 | some e => cases e with | inr _ => simp [hv, isMatSepSym] at hc5 | inl g => cases g <;> simp [hv, isMatSepSym] at hc5 ⊢
                  have hs_q7 : s[q7] = some (.inl .itemSep) := by
                    rw [List.getElem?_eq_getElem hq7lt] at hc7
                    cases hv : s[q7] with | none => simp [hv, isItemSepSym] at hc7 | some e => cases e with | inr _ => simp [hv, isItemSepSym] at hc7 | inl g => cases g <;> simp [hv, isItemSepSym] at hc7 ⊢
                  have hs_q9 : s[q9] = some (.inl .matrixSep) := by
                    rw [List.getElem?_eq_getElem hq9lt] at hc9
                    cases hv : s[q9] with | none => simp [hv, isMatSepSym] at hc9 | some e => cases e with | inr _ => simp [hv, isMatSepSym] at hc9 | inl g => cases g <;> simp [hv, isMatSepSym] at hc9 ⊢
                  have hs_q11 : s[q11] = none := by
                    rw [List.getElem?_eq_getElem hq11lt] at hc11; cases hv : s[q11] <;> simp [hv, isSep] at hc11 ⊢
                  have hs_q13 : s[q13] = none := by
                    rw [List.getElem?_eq_getElem hq13lt] at hc13; cases hv : s[q13] <;> simp [hv, isSep] at hc13 ⊢
                  let w := (List.replicate q1 .vertex ++ .matrixSep :: m0) ++ [.itemSep] ++
                    (List.replicate (q5 - (q3 + 1)) .vertex ++ .matrixSep :: m1) ++ [.itemSep] ++
                    (List.replicate (q9 - (q7 + 1)) .vertex ++ .matrixSep :: m2)
                  have hfmt : FormatDecomp s w y z := by
                    have hdrop0 : s = s.drop 0 := rfl
                    have hl1 := list_split_at_pos s 0 q1 (Nat.zero_le _) hq1lt
                    have hl2 := list_split_at_pos s (q1 + 1) q3 (by simpa [p1] using hq3a) hq3lt
                    have hl3 := list_split_at_pos s (q3 + 1) q5 (by simpa [p3] using hq5a) hq5lt
                    have hl4 := list_split_at_pos s (q5 + 1) q7 (by simpa [p5] using hq7a) hq7lt
                    have hl5 := list_split_at_pos s (q7 + 1) q9 (by simpa [p7] using hq9a) hq9lt
                    have hl6 := list_split_at_pos s (q9 + 1) q11 (by simpa [p9] using hq11a) hq11lt
                    have hl7 := list_split_at_pos s (q11 + 1) q13 (by simpa [p11] using hq13a) hq13lt
                    have hl8 : s.drop (q13 + 1) = (s.drop (q13 + 1)).take (s.length - (q13 + 1)) :=
                      (List.take_of_length_le (by simp)).symm
                    rw [hdrop0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8,
                        hv0, hm0s, hv1, hm1s, hv2, hm2s, hys, hzs,
                        hs_q1, hs_q3, hs_q5, hs_q7, hs_q9, hs_q11, hs_q13]
                    simp [FormatDecomp, w, List.map_append, List.append_assoc]
                  have htri : TripleSyntaxDecomp w q1 m0 (q5 - (q3 + 1)) m1 (q9 - (q7 + 1)) m2 :=
                    ⟨rfl, hm0b, hm1b, hm2b⟩
                  have hhas : HasFullSyntax s := ⟨w, y, z, hfmt, q1, m0, q5 - (q3 + 1), m1, q9 - (q7 + 1), m2, htri⟩
                  simp only [hhas, ↓reduceIte]
                  refine ⟨_, ?_, Function.update p13 15 q15, ⟨w, y, z, q1, m0, q5 - (q3 + 1), m1, q9 - (q7 + 1), m2, ?_⟩, hall⟩
                  · have : p13 15 = 0 := by simp [p13, p11, p9, p7, p5, p3, p1, p0]
                    have : p13 14 = q13 + 1 := by simp [p13]
                    have : p14 15 = q13 + 1 := by simp [p14, p13]
                    omega
                  · have hle3 : q1 + 1 ≤ q3 := by simpa [p1] using hq3a
                    have hle5 : q3 + 1 ≤ q5 := by simpa [p3] using hq5a
                    have hle7 : q5 + 1 ≤ q7 := by simpa [p5] using hq7a
                    have hle9 : q7 + 1 ≤ q9 := by simpa [p7] using hq9a
                    have hle11 : q9 + 1 ≤ q11 := by simpa [p9] using hq11a
                    have hle13 : q11 + 1 ≤ q13 := by simpa [p11] using hq13a
                    refine ⟨hfmt, htri, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                    all_goals first | (intro j; by_cases hj : j = 15 <;> simp [hj, hp13L j, hq15L]) | (simp [p13, p11, p9, p7, p5, p3, p1, p0, hm0L, hm1L, hm2L, hyL, hzL, hq15_eq]; try omega)
                · have hendF : (s[q15]?).isNone = false := Bool.eq_false_iff.mpr hend
                  have hite := (PMStmt.execs_ite_false (cond := fun _ syms _ _ => (syms 15).isNone) (s₁ := .noop) (s₂ := .reject) (s := s) (r := r) (pos := Function.update p13 15 q15) (by dsimp only; simp [hendF])).2.2 _ (PMStmt.execs_reject s r _)
                  have hall := PMStmt.execs_seq_reject_right hex1 (PMStmt.execs_seq_reject_right hex3 (PMStmt.execs_seq_reject_right hex5 (PMStmt.execs_seq_reject_right hex7 (PMStmt.execs_seq_reject_right hex9 (PMStmt.execs_seq_reject_right hex11 (PMStmt.execs_seq_reject_right hex13 (PMStmt.execs_seq_reject_right hcp15 (PMStmt.execs_seq_reject_right ha15 hite))))))))
                  have hp13_15 : p13 15 = 0 := by simp [p13, p11, p9, p7, p5, p3, p1, p0]
                  have hp13_14 : p13 14 = q13 + 1 := by simp [p13]
                  have hp14_15 : p14 15 = q13 + 1 := by simp [p14, p13]
                  apply hfail_reject _ _ (by omega) hall
                  rintro ⟨w, y, z, hfmt, n0, m0, n1, m1, n2, m2, htri⟩
                  obtain ⟨pf, hfb⟩ := hforced w y z n0 m0 n1 m1 n2 m2 hfmt htri
                  have hv := hseg_val w y z n0 m0 n1 m1 n2 m2 pf hfb
                  have e1 : q1 = pf 1 := huniq 0 (pf 1) q1 isVertexSym (Nat.zero_le _) (Nat.zero_le _) hv.1 hv.2.2.1 (by simpa [p0] using hm1) he1
                  have e3 : q3 = pf 3 := huniq (pf 2) (pf 3) q3 isBitEnc (by rcases hfb with ⟨_, _, _, _, h2, h3, _⟩; omega) (by rcases hfb with ⟨_, _, _, _, h2, _⟩; simp [p1] at hq3a; omega) hv.2.2.2.1 hv.2.2.2.2.2.1 (by rcases hfb with ⟨_, _, _, _, h2, _⟩; simpa [p1, e1, h2] using hm3) he3
                  have e5 : q5 = pf 5 := huniq (pf 4) (pf 5) q5 isVertexSym (by rcases hfb with ⟨_, _, _, _, _, _, h4, h5, _⟩; omega) (by rcases hfb with ⟨_, _, _, _, _, _, h4, _⟩; simp [p3] at hq5a; omega) hv.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2.2.1 (by rcases hfb with ⟨_, _, _, _, _, _, h4, _⟩; simpa [p3, e3, h4] using hm5) he5
                  have e7 : q7 = pf 7 := huniq (pf 6) (pf 7) q7 isBitEnc (by rcases hfb with ⟨_, _, _, _, _, _, _, _, h6, h7, _⟩; omega) (by rcases hfb with ⟨_, _, _, _, _, _, _, _, h6, _⟩; simp [p5] at hq7a; omega) hv.2.2.2.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2.2.2.2.2.1 (by rcases hfb with ⟨_, _, _, _, _, _, _, _, h6, _⟩; simpa [p5, e5, h6] using hm7) he7
                  have e9 : q9 = pf 9 := huniq (pf 8) (pf 9) q9 isVertexSym (by rcases hfb with ⟨_, _, _, _, _, _, _, _, _, _, h8, h9, _⟩; omega) (by rcases hfb with ⟨_, _, _, _, _, _, _, _, _, _, h8, _⟩; simp [p7] at hq9a; omega) hv.2.2.2.2.2.2.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by rcases hfb with ⟨_, _, _, _, _, _, _, _, _, _, h8, _⟩; simpa [p7, e7, h8] using hm9) he9
                  have e11 : q11 = pf 11 := huniq (pf 10) (pf 11) q11 isBitEnc (by rcases hfb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, h10, h11, _⟩; omega) (by rcases hfb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, h10, _⟩; simp [p9] at hq11a; omega) hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by rcases hfb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, h10, _⟩; simpa [p9, e9, h10] using hm11) he11
                  have e13 : q13 = pf 13 := huniq (pf 12) (pf 13) q13 isInr (by rcases hfb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h12, h13, _⟩; omega) (by rcases hfb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h12, _⟩; simp [p11] at hq13a; omega) hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by rcases hfb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h12, _⟩; simpa [p11, e11, h12] using hm13) he13
                  have hq15_lt : q15 < s.length := by by_contra hge; rw [List.getElem?_eq_none (by omega)] at hendF; simp at hendF
                  have h15L : pf 15 = s.length := hfb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  have h14e : pf 14 = q13 + 1 := by have := hfb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
                  have := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q15 (by omega) (by omega)
                  rw [he15] at this; cases this
              · simp only [Bool.eq_false_iff.mpr hc13, Bool.false_eq_true, ↓reduceIte] at hs13
                obtain ⟨t13, ht13, pout, hex13⟩ := hs13
                have hall : PMStmt.Execs stmtFindBounds s r p0 _ (.rejected pout) :=
                  PMStmt.execs_seq_reject_right hex1 (PMStmt.execs_seq_reject_right hex3 (PMStmt.execs_seq_reject_right hex5 (PMStmt.execs_seq_reject_right hex7 (PMStmt.execs_seq_reject_right hex9 (PMStmt.execs_seq_reject_right hex11 (PMStmt.execs_seq_reject_left hex13))))))
                apply hfail_reject _ _ (by omega) hall
                rintro ⟨w, y, z, hfmt, n0, m0, n1, m1, n2, m2, htri⟩
                obtain ⟨pf, hfb⟩ := hforced w y z n0 m0 n1 m1 n2 m2 hfmt htri
                have hv := hseg_val w y z n0 m0 n1 m1 n2 m2 pf hfb
                have e1 : q1 = pf 1 := huniq 0 (pf 1) q1 isVertexSym (Nat.zero_le _) (Nat.zero_le _) hv.1 hv.2.2.1 (by simpa [p0] using hm1) he1
                have e3 : q3 = pf 3 := huniq (pf 2) (pf 3) q3 isBitEnc (by rcases hfb with ⟨_, _, _, _, h2, h3, _⟩; omega) (by rcases hfb with ⟨_, _, _, _, h2, _⟩; simp [p1] at hq3a; omega) hv.2.2.2.1 hv.2.2.2.2.2.1 (by rcases hfb with ⟨_, _, _, _, h2, _⟩; simpa [p1, e1, h2] using hm3) he3
                have e5 : q5 = pf 5 := huniq (pf 4) (pf 5) q5 isVertexSym (by rcases hfb with ⟨_, _, _, _, _, _, h4, h5, _⟩; omega) (by rcases hfb with ⟨_, _, _, _, _, _, h4, _⟩; simp [p3] at hq5a; omega) hv.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2.2.1 (by rcases hfb with ⟨_, _, _, _, _, _, h4, _⟩; simpa [p3, e3, h4] using hm5) he5
                have e7 : q7 = pf 7 := huniq (pf 6) (pf 7) q7 isBitEnc (by rcases hfb with ⟨_, _, _, _, _, _, _, _, h6, h7, _⟩; omega) (by rcases hfb with ⟨_, _, _, _, _, _, _, _, h6, _⟩; simp [p5] at hq7a; omega) hv.2.2.2.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2.2.2.2.2.1 (by rcases hfb with ⟨_, _, _, _, _, _, _, _, h6, _⟩; simpa [p5, e5, h6] using hm7) he7
                have e9 : q9 = pf 9 := huniq (pf 8) (pf 9) q9 isVertexSym (by rcases hfb with ⟨_, _, _, _, _, _, _, _, _, _, h8, h9, _⟩; omega) (by rcases hfb with ⟨_, _, _, _, _, _, _, _, _, _, h8, _⟩; simp [p7] at hq9a; omega) hv.2.2.2.2.2.2.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by rcases hfb with ⟨_, _, _, _, _, _, _, _, _, _, h8, _⟩; simpa [p7, e7, h8] using hm9) he9
                have e11 : q11 = pf 11 := huniq (pf 10) (pf 11) q11 isBitEnc (by rcases hfb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, h10, h11, _⟩; omega) (by rcases hfb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, h10, _⟩; simp [p9] at hq11a; omega) hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by rcases hfb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, h10, _⟩; simpa [p9, e9, h10] using hm11) he11
                have e13 : q13 = pf 13 := huniq (pf 12) (pf 13) q13 isInr (by rcases hfb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h12, h13, _⟩; omega) (by rcases hfb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h12, _⟩; simp [p11] at hq13a; omega) hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by rcases hfb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h12, _⟩; simpa [p11, e11, h12] using hm13) he13
                exact hc13 (e13 ▸ hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
            · simp only [Bool.eq_false_iff.mpr hc11, Bool.false_eq_true, ↓reduceIte] at hs11
              obtain ⟨t11, ht11, pout, hex11⟩ := hs11
              have hall : PMStmt.Execs stmtFindBounds s r p0 _ (.rejected pout) :=
                PMStmt.execs_seq_reject_right hex1 (PMStmt.execs_seq_reject_right hex3 (PMStmt.execs_seq_reject_right hex5 (PMStmt.execs_seq_reject_right hex7 (PMStmt.execs_seq_reject_right hex9 (PMStmt.execs_seq_reject_left hex11)))))
              apply hfail_reject _ _ (by omega) hall
              rintro ⟨w, y, z, hfmt, n0, m0, n1, m1, n2, m2, htri⟩
              obtain ⟨pf, hfb⟩ := hforced w y z n0 m0 n1 m1 n2 m2 hfmt htri
              have hv := hseg_val w y z n0 m0 n1 m1 n2 m2 pf hfb
              have e1 : q1 = pf 1 := huniq 0 (pf 1) q1 isVertexSym (Nat.zero_le _) (Nat.zero_le _) hv.1 hv.2.2.1 (by simpa [p0] using hm1) he1
              have e3 : q3 = pf 3 := huniq (pf 2) (pf 3) q3 isBitEnc (by rcases hfb with ⟨_, _, _, _, h2, h3, _⟩; omega) (by rcases hfb with ⟨_, _, _, _, h2, _⟩; simp [p1] at hq3a; omega) hv.2.2.2.1 hv.2.2.2.2.2.1 (by rcases hfb with ⟨_, _, _, _, h2, _⟩; simpa [p1, e1, h2] using hm3) he3
              have e5 : q5 = pf 5 := huniq (pf 4) (pf 5) q5 isVertexSym (by rcases hfb with ⟨_, _, _, _, _, _, h4, h5, _⟩; omega) (by rcases hfb with ⟨_, _, _, _, _, _, h4, _⟩; simp [p3] at hq5a; omega) hv.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2.2.1 (by rcases hfb with ⟨_, _, _, _, _, _, h4, _⟩; simpa [p3, e3, h4] using hm5) he5
              have e7 : q7 = pf 7 := huniq (pf 6) (pf 7) q7 isBitEnc (by rcases hfb with ⟨_, _, _, _, _, _, _, _, h6, h7, _⟩; omega) (by rcases hfb with ⟨_, _, _, _, _, _, _, _, h6, _⟩; simp [p5] at hq7a; omega) hv.2.2.2.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2.2.2.2.2.1 (by rcases hfb with ⟨_, _, _, _, _, _, _, _, h6, _⟩; simpa [p5, e5, h6] using hm7) he7
              have e9 : q9 = pf 9 := huniq (pf 8) (pf 9) q9 isVertexSym (by rcases hfb with ⟨_, _, _, _, _, _, _, _, _, _, h8, h9, _⟩; omega) (by rcases hfb with ⟨_, _, _, _, _, _, _, _, _, _, h8, _⟩; simp [p7] at hq9a; omega) hv.2.2.2.2.2.2.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by rcases hfb with ⟨_, _, _, _, _, _, _, _, _, _, h8, _⟩; simpa [p7, e7, h8] using hm9) he9
              have e11 : q11 = pf 11 := huniq (pf 10) (pf 11) q11 isBitEnc (by rcases hfb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, h10, h11, _⟩; omega) (by rcases hfb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, h10, _⟩; simp [p9] at hq11a; omega) hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by rcases hfb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, h10, _⟩; simpa [p9, e9, h10] using hm11) he11
              exact hc11 (e11 ▸ hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          · simp only [Bool.eq_false_iff.mpr hc9, Bool.false_eq_true, ↓reduceIte] at hs9
            obtain ⟨t9, ht9, pout, hex9⟩ := hs9
            have hall : PMStmt.Execs stmtFindBounds s r p0 _ (.rejected pout) :=
              PMStmt.execs_seq_reject_right hex1 (PMStmt.execs_seq_reject_right hex3 (PMStmt.execs_seq_reject_right hex5 (PMStmt.execs_seq_reject_right hex7 (PMStmt.execs_seq_reject_left hex9))))
            apply hfail_reject _ _ (by omega) hall
            rintro ⟨w, y, z, hfmt, n0, m0, n1, m1, n2, m2, htri⟩
            obtain ⟨pf, hfb⟩ := hforced w y z n0 m0 n1 m1 n2 m2 hfmt htri
            have hv := hseg_val w y z n0 m0 n1 m1 n2 m2 pf hfb
            have e1 : q1 = pf 1 := huniq 0 (pf 1) q1 isVertexSym (Nat.zero_le _) (Nat.zero_le _) hv.1 hv.2.2.1 (by simpa [p0] using hm1) he1
            have e3 : q3 = pf 3 := huniq (pf 2) (pf 3) q3 isBitEnc (by rcases hfb with ⟨_, _, _, _, h2, h3, _⟩; omega) (by rcases hfb with ⟨_, _, _, _, h2, _⟩; simp [p1] at hq3a; omega) hv.2.2.2.1 hv.2.2.2.2.2.1 (by rcases hfb with ⟨_, _, _, _, h2, _⟩; simpa [p1, e1, h2] using hm3) he3
            have e5 : q5 = pf 5 := huniq (pf 4) (pf 5) q5 isVertexSym (by rcases hfb with ⟨_, _, _, _, _, _, h4, h5, _⟩; omega) (by rcases hfb with ⟨_, _, _, _, _, _, h4, _⟩; simp [p3] at hq5a; omega) hv.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2.2.1 (by rcases hfb with ⟨_, _, _, _, _, _, h4, _⟩; simpa [p3, e3, h4] using hm5) he5
            have e7 : q7 = pf 7 := huniq (pf 6) (pf 7) q7 isBitEnc (by rcases hfb with ⟨_, _, _, _, _, _, _, _, h6, h7, _⟩; omega) (by rcases hfb with ⟨_, _, _, _, _, _, _, _, h6, _⟩; simp [p5] at hq7a; omega) hv.2.2.2.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2.2.2.2.2.1 (by rcases hfb with ⟨_, _, _, _, _, _, _, _, h6, _⟩; simpa [p5, e5, h6] using hm7) he7
            have e9 : q9 = pf 9 := huniq (pf 8) (pf 9) q9 isVertexSym (by rcases hfb with ⟨_, _, _, _, _, _, _, _, _, _, h8, h9, _⟩; omega) (by rcases hfb with ⟨_, _, _, _, _, _, _, _, _, _, h8, _⟩; simp [p7] at hq9a; omega) hv.2.2.2.2.2.2.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by rcases hfb with ⟨_, _, _, _, _, _, _, _, _, _, h8, _⟩; simpa [p7, e7, h8] using hm9) he9
            exact hc9 (e9 ▸ hv.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        · simp only [Bool.eq_false_iff.mpr hc7, Bool.false_eq_true, ↓reduceIte] at hs7
          obtain ⟨t7, ht7, pout, hex7⟩ := hs7
          have hall : PMStmt.Execs stmtFindBounds s r p0 _ (.rejected pout) :=
            PMStmt.execs_seq_reject_right hex1 (PMStmt.execs_seq_reject_right hex3 (PMStmt.execs_seq_reject_right hex5 (PMStmt.execs_seq_reject_left hex7)))
          apply hfail_reject _ _ (by omega) hall
          rintro ⟨w, y, z, hfmt, n0, m0, n1, m1, n2, m2, htri⟩
          obtain ⟨pf, hfb⟩ := hforced w y z n0 m0 n1 m1 n2 m2 hfmt htri
          have hv := hseg_val w y z n0 m0 n1 m1 n2 m2 pf hfb
          have e1 : q1 = pf 1 := huniq 0 (pf 1) q1 isVertexSym (Nat.zero_le _) (Nat.zero_le _) hv.1 hv.2.2.1 (by simpa [p0] using hm1) he1
          have e3 : q3 = pf 3 := huniq (pf 2) (pf 3) q3 isBitEnc (by rcases hfb with ⟨_, _, _, _, h2, h3, _⟩; omega) (by rcases hfb with ⟨_, _, _, _, h2, _⟩; simp [p1] at hq3a; omega) hv.2.2.2.1 hv.2.2.2.2.2.1 (by rcases hfb with ⟨_, _, _, _, h2, _⟩; simpa [p1, e1, h2] using hm3) he3
          have e5 : q5 = pf 5 := huniq (pf 4) (pf 5) q5 isVertexSym (by rcases hfb with ⟨_, _, _, _, _, _, h4, h5, _⟩; omega) (by rcases hfb with ⟨_, _, _, _, _, _, h4, _⟩; simp [p3] at hq5a; omega) hv.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2.2.1 (by rcases hfb with ⟨_, _, _, _, _, _, h4, _⟩; simpa [p3, e3, h4] using hm5) he5
          have e7 : q7 = pf 7 := huniq (pf 6) (pf 7) q7 isBitEnc (by rcases hfb with ⟨_, _, _, _, _, _, _, _, h6, h7, _⟩; omega) (by rcases hfb with ⟨_, _, _, _, _, _, _, _, h6, _⟩; simp [p5] at hq7a; omega) hv.2.2.2.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2.2.2.2.2.1 (by rcases hfb with ⟨_, _, _, _, _, _, _, _, h6, _⟩; simpa [p5, e5, h6] using hm7) he7
          exact hc7 (e7 ▸ hv.2.2.2.2.2.2.2.2.2.2.1)
      · simp only [Bool.eq_false_iff.mpr hc5, Bool.false_eq_true, ↓reduceIte] at hs5
        obtain ⟨t5, ht5, pout, hex5⟩ := hs5
        have hall : PMStmt.Execs stmtFindBounds s r p0 _ (.rejected pout) :=
          PMStmt.execs_seq_reject_right hex1 (PMStmt.execs_seq_reject_right hex3 (PMStmt.execs_seq_reject_left hex5))
        apply hfail_reject _ _ (by omega) hall
        rintro ⟨w, y, z, hfmt, n0, m0, n1, m1, n2, m2, htri⟩
        obtain ⟨pf, hfb⟩ := hforced w y z n0 m0 n1 m1 n2 m2 hfmt htri
        have hv := hseg_val w y z n0 m0 n1 m1 n2 m2 pf hfb
        have e1 : q1 = pf 1 := huniq 0 (pf 1) q1 isVertexSym (Nat.zero_le _) (Nat.zero_le _) hv.1 hv.2.2.1 (by simpa [p0] using hm1) he1
        have e3 : q3 = pf 3 := huniq (pf 2) (pf 3) q3 isBitEnc (by rcases hfb with ⟨_, _, _, _, h2, h3, _⟩; omega) (by rcases hfb with ⟨_, _, _, _, h2, _⟩; simp [p1] at hq3a; omega) hv.2.2.2.1 hv.2.2.2.2.2.1 (by rcases hfb with ⟨_, _, _, _, h2, _⟩; simpa [p1, e1, h2] using hm3) he3
        have e5 : q5 = pf 5 := huniq (pf 4) (pf 5) q5 isVertexSym (by rcases hfb with ⟨_, _, _, _, _, _, h4, h5, _⟩; omega) (by rcases hfb with ⟨_, _, _, _, _, _, h4, _⟩; simp [p3] at hq5a; omega) hv.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2.2.1 (by rcases hfb with ⟨_, _, _, _, _, _, h4, _⟩; simpa [p3, e3, h4] using hm5) he5
        exact hc5 (e5 ▸ hv.2.2.2.2.2.2.2.1)
    · simp only [Bool.eq_false_iff.mpr hc3, Bool.false_eq_true, ↓reduceIte] at hs3
      obtain ⟨t3, ht3, pout, hex3⟩ := hs3
      have hall : PMStmt.Execs stmtFindBounds s r p0 _ (.rejected pout) :=
        PMStmt.execs_seq_reject_right hex1 (PMStmt.execs_seq_reject_left hex3)
      apply hfail_reject _ _ (by omega) hall
      rintro ⟨w, y, z, hfmt, n0, m0, n1, m1, n2, m2, htri⟩
      obtain ⟨pf, hfb⟩ := hforced w y z n0 m0 n1 m1 n2 m2 hfmt htri
      have hv := hseg_val w y z n0 m0 n1 m1 n2 m2 pf hfb
      have e1 : q1 = pf 1 := huniq 0 (pf 1) q1 isVertexSym (Nat.zero_le _) (Nat.zero_le _) hv.1 hv.2.2.1 (by simpa [p0] using hm1) he1
      have e3 : q3 = pf 3 := huniq (pf 2) (pf 3) q3 isBitEnc (by rcases hfb with ⟨_, _, _, _, h2, h3, _⟩; omega) (by rcases hfb with ⟨_, _, _, _, h2, _⟩; simp [p1] at hq3a; omega) hv.2.2.2.1 hv.2.2.2.2.2.1 (by rcases hfb with ⟨_, _, _, _, h2, _⟩; simpa [p1, e1, h2] using hm3) he3
      exact hc3 (e3 ▸ hv.2.2.2.2.1)
  · simp only [Bool.eq_false_iff.mpr hc1, Bool.false_eq_true, ↓reduceIte] at hs1
    obtain ⟨t1, ht1, pout, hex1⟩ := hs1
    have hall : PMStmt.Execs stmtFindBounds s r p0 _ (.rejected pout) :=
      PMStmt.execs_seq_reject_left hex1
    apply hfail_reject _ _ (by omega) hall
    rintro ⟨w, y, z, hfmt, n0, m0, n1, m1, n2, m2, htri⟩
    obtain ⟨pf, hfb⟩ := hforced w y z n0 m0 n1 m1 n2 m2 hfmt htri
    have hv := hseg_val w y z n0 m0 n1 m1 n2 m2 pf hfb
    have e1 : q1 = pf 1 := huniq 0 (pf 1) q1 isVertexSym (Nat.zero_le _) (Nat.zero_le _) hv.1 hv.2.2.1 (by simpa [p0] using hm1) he1
    exact hc1 (e1 ▸ hv.2.1)

/-! ## Part 5: Unified `M_squareCheck` for `m0`, `m1`, `m2`, and `y` -/

/-- Check square matrix `(vS, vE, mS, mE)` has length `n*n`, optional irreflexivity, and symmetry. -/
def stmtSquareBody (vS vE mS mE : Fin 24) (checkIrrefl : Bool) : PMStmt EncSym 24 Unit :=
  .seq (stmtRectLen vS vE vS vE mS mE 16 17 20)
    (.seq
      (if checkIrrefl then
        stmtForRange vS vE 16
          (.seq (PMStmt.seekMatPos 20 mS vS 16 vS vE 16 22 23)
            (.ite (fun _ syms _ _ => !encBit (syms 20)) .noop .reject))
       else .noop)
      (stmtForRange vS vE 16
        (stmtForRange vS vE 17
          (.seq (PMStmt.seekMatPos 20 mS vS 16 vS vE 17 22 23)
            (.seq (PMStmt.seekMatPos 21 mS vS 17 vS vE 16 22 23)
              (.ite (fun _ syms _ _ => encBit (syms 20) == encBit (syms 21)) .noop .reject))))))

open Classical in
/-- Exact spec for `stmtSquareBody` on any 4 bookmark heads `(vS, vE, mS, mE) < 16`. -/
theorem execs_squareBody (s : List EncSym)
    {vS vE mS mE : Fin 24}
    (hvS : vS.val < 16) (hvE : vE.val < 16) (hmS : mS.val < 16) (hmE : mE.val < 16)
    (checkIrrefl : Bool) (pos : Fin 24 → ℕ)
    (hposL : ∀ j, pos j ≤ s.length)
    (hv : pos vS ≤ pos vE) (hm : pos mS ≤ pos mE) :
    let n := pos vE - pos vS
    let P : Prop :=
      pos mE - pos mS = n * n ∧
      (checkIrrefl = true → ∀ u < n, encBit s[pos mS + u * n + u]? = false) ∧
      (∀ u < n, ∀ v < n, encBit s[pos mS + u * n + v]? = encBit s[pos mS + v * n + u]?)
    if P then
      ∃ t ≤ 100 * (s.length + 1) ^ 4, ∃ p',
        PMStmt.Execs (stmtSquareBody vS vE mS mE checkIrrefl) s () pos t (.done () p')
    else
      ∃ t ≤ 100 * (s.length + 1) ^ 4, ∃ pout,
        PMStmt.Execs (stmtSquareBody vS vE mS mE checkIrrefl) s () pos t (.rejected pout) := by
  intro n P
  have hne : ∀ (a b : Fin 24), a.val < 16 → 16 ≤ b.val → b ≠ a := fun a b ha hb h => by subst h; omega
  have hrect := execs_rectLen (R := Unit) s
    (rS := vS) (rE := vE) (cS := vS) (cE := vE) (mS := mS) (mE := mE) (u := 16) (v := 17) (cur := 20)
    (hne _ _ hmS (by decide)) (hne _ _ hmE (by decide)) (hne _ _ hvS (by decide)) (hne _ _ hvE (by decide))
    (hne _ _ hvS (by decide)) (hne _ _ hvE (by decide)) (by decide) (by decide)
    (hne _ _ hvS (by decide)) (hne _ _ hvE (by decide)) (hne _ _ hvS (by decide)) (hne _ _ hvE (by decide))
    (hne _ _ hmE (by decide)) (by decide)
    (hne _ _ hvS (by decide)) (hne _ _ hvE (by decide)) (hne _ _ hmE (by decide)) (hne _ _ hvE (by decide))
    () pos hv (hposL vE) hv (hposL vE) hm (hposL mE) hposL
  by_cases hlen : pos mE - pos mS = n * n
  · have hlen' : pos mE - pos mS = (pos vE - pos vS) * (pos vE - pos vS) := hlen
    rw [if_pos hlen'] at hrect
    obtain ⟨tR, htR, pv, hpvL, hR⟩ := hrect
    set p1 := Function.update (Function.update (Function.update pos 17 pv) 16 (pos vE)) 20 (pos mE)
    have hp1L : ∀ j, p1 j ≤ s.length := fun j => by
      by_cases h20 : j = 20; · subst h20; simp [p1, hposL mE]
      by_cases h16 : j = 16; · subst h16; simp [p1, h20, hposL vE]
      by_cases h17 : j = 17; · subst h17; simp [p1, h20, h16, hpvL]
      simp [p1, h20, h16, h17, hposL j]
    have hp1K : ∀ j : Fin 24, j.val < 16 → p1 j = pos j := fun j hj => by
      have h20 : j ≠ 20 := (hne _ _ hj (by decide)).symm
      have h16 : j ≠ 16 := (hne _ _ hj (by decide)).symm
      have h17 : j ≠ 17 := (hne _ _ hj (by decide)).symm
      simp [p1, h20, h16, h17]
    -- Phase 2: optional irreflexivity check
    have hirr_exec :
        if (checkIrrefl = true → ∀ u < n, encBit s[pos mS + u * n + u]? = false) then
          ∃ t ≤ 25 * (s.length + 1) ^ 3, ∃ p2,
            (∀ j, p2 j ≤ s.length) ∧ (∀ j : Fin 24, j.val < 16 → p2 j = pos j) ∧
            PMStmt.Execs (if checkIrrefl then
              stmtForRange vS vE 16
                (.seq (PMStmt.seekMatPos 20 mS vS 16 vS vE 16 22 23)
                  (.ite (fun _ syms _ _ => !encBit (syms 20)) .noop .reject))
              else .noop) s () p1 t (.done () p2)
        else
          ∃ t ≤ 25 * (s.length + 1) ^ 3, ∃ pout,
            PMStmt.Execs (if checkIrrefl then
              stmtForRange vS vE 16
                (.seq (PMStmt.seekMatPos 20 mS vS 16 vS vE 16 22 23)
                  (.ite (fun _ syms _ _ => !encBit (syms 20)) .noop .reject))
              else .noop) s () p1 t (.rejected pout) := by
      cases checkIrrefl with
      | false =>
          simp only [Bool.false_eq_true, false_implies, ↓reduceIte]
          have h1le : 1 ≤ 25 * (s.length + 1) ^ 3 := by have : 1 ≤ (s.length + 1) ^ 3 := Nat.one_le_pow 3 _ (by omega); omega
          exact ⟨1, h1le, p1, hp1L, hp1K, PMStmt.execs_noop s () p1⟩
      | true =>
          simp only [true_implies, ↓reduceIte]
          have hfor := execs_forRange s (iS := vS) (iE := vE) (idx := 16)
            (hne _ _ hvS (by decide)) (hne _ _ hvE (by decide))
            (fun j : Fin 24 => j.val < 16) hvS hvE (by omega)
            (.seq (PMStmt.seekMatPos 20 mS vS 16 vS vE 16 22 23)
              (.ite (fun _ syms _ _ => !encBit (syms 20)) .noop .reject))
            () p1 hp1L (by rw [hp1K vS hvS, hp1K vE hvE]; exact hv)
            (15 * (s.length + 1) ^ 2 + 2)
            (fun idxVal => encBit s[pos mS + (idxVal - pos vS) * n + (idxVal - pos vS)]? = false)
            (by
              intro p hpL hpK hge hlt
              have hpvS : p vS = pos vS := (hpK vS hvS).trans (hp1K vS hvS)
              have hpvE : p vE = pos vE := (hpK vE hvE).trans (hp1K vE hvE)
              have hpmS : p mS = pos mS := (hpK mS hmS).trans (hp1K mS hmS)
              have hge' : pos vS ≤ p 16 := by rwa [hp1K vS hvS] at hge
              have hlt' : p 16 < pos vE := by rwa [hp1K vE hvE] at hlt
              have hu_lt : p 16 - pos vS < n := by omega
              have hbd : p mS + (p 16 - p vS) * (p vE - p vS) + (p 16 - p vS) ≤ s.length := by
                have hm1 : (p 16 - pos vS) * n + (p 16 - pos vS) < n * n := by
                  have h1 : (p 16 - pos vS + 1) * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
                  have h2 : (p 16 - pos vS) * n + n = (p 16 - pos vS + 1) * n := by ring
                  omega
                have : pos mE ≤ s.length := hposL mE
                dsimp only [n] at hm1 hlen
                rw [hpmS, hpvS, hpvE]; omega
              obtain ⟨ts, a1, a2, hts, ha1, ha2, hseek⟩ := PMStmt.execs_seekMatPos s
                (out := 20) (segStart := mS) (rStart := vS) (rCur := 16) (cStart := vS) (cEnd := vE) (cCur := 16) (tmp1 := 22) (tmp2 := 23)
                (hne _ _ hmS (by decide)) (hne _ _ hvS (by decide)) (by decide)
                (hne _ _ hvS (by decide)) (hne _ _ hvE (by decide)) (by decide)
                (by decide) (by decide) (hne _ _ hvS (by decide)) (by decide)
                (hne _ _ hvS (by decide)) (hne _ _ hvE (by decide)) (by decide) (by decide)
                (by decide) (hne _ _ hvS (by decide)) (hne _ _ hvE (by decide)) (by decide)
                () p (hpL mS) (by omega) (hpL 16) (by omega) (hpL vE) (by omega) (hpL 16) hbd hpL
              set p' := Function.update (Function.update (Function.update p 23 a2) 22 a1) 20
                (p mS + (p 16 - p vS) * (p vE - p vS) + (p 16 - p vS))
              have hp'20 : p' 20 = pos mS + (p 16 - pos vS) * n + (p 16 - pos vS) := by simp [p', hpmS, hpvS, hpvE, n]
              by_cases hb0 : encBit s[pos mS + (p 16 - pos vS) * n + (p 16 - pos vS)]? = false
              · simp only [hb0, ↓reduceIte]
                have hite := (PMStmt.execs_ite_true (cond := fun _ syms _ _ => !encBit (syms 20)) (s₁ := .noop) (s₂ := .reject) (s := s) (r := ()) (pos := p') (by dsimp only; rw [hp'20, hb0]; rfl)).1 () p' (PMStmt.execs_noop s () p')
                refine ⟨_, by omega, p', ?_, ?_, ?_, PMStmt.execs_seq_done hseek hite⟩
                · intro j
                  by_cases h20 : j = 20; · subst h20; simp [p', hbd]
                  by_cases h22 : j = 22; · subst h22; simp [p', h20, ha1]
                  by_cases h23 : j = 23; · subst h23; simp [p', h20, h22, ha2]
                  simp [p', h20, h22, h23, hpL j]
                · intro j hj
                  have h20 : j ≠ 20 := (hne _ _ hj (by decide)).symm
                  have h22 : j ≠ 22 := (hne _ _ hj (by decide)).symm
                  have h23 : j ≠ 23 := (hne _ _ hj (by decide)).symm
                  simp [p', h20, h22, h23]
                · simp [p']
              · simp only [hb0, ↓reduceIte]
                have hbT : encBit s[pos mS + (p 16 - pos vS) * n + (p 16 - pos vS)]? = true :=
                  Bool.eq_true_of_not_eq_false hb0
                have hite := (PMStmt.execs_ite_false (cond := fun _ syms _ _ => !encBit (syms 20)) (s₁ := .noop) (s₂ := .reject) (s := s) (r := ()) (pos := p') (by dsimp only; rw [hp'20, hbT]; rfl)).2.2 p' (PMStmt.execs_reject s () p')
                exact ⟨_, by omega, p', PMStmt.execs_seq_reject_right hseek hite⟩)
          have hiff : (∀ v, p1 vS ≤ v → v < p1 vE → encBit s[pos mS + (v - pos vS) * n + (v - pos vS)]? = false) ↔
              (∀ u < n, encBit s[pos mS + u * n + u]? = false) := by
            rw [hp1K vS hvS, hp1K vE hvE]
            constructor
            · intro h u hu; simpa [Nat.add_sub_cancel_left] using h (pos vS + u) (by omega) (by omega)
            · intro h v hv1 hv2; exact h (v - pos vS) (by omega)
          have htb : 4 * s.length + 3 + (p1 vE - p1 vS) * (15 * (s.length + 1) ^ 2 + 2 + 3) ≤ 25 * (s.length + 1) ^ 3 := by
            have : p1 vE - p1 vS ≤ s.length := by have := hp1L vE; omega
            have hmp := mul_poly2_le (C := 15) (D := 5) (B := 25) this (by decide)
            simpa [Nat.add_assoc] using hmp
          by_cases hi : ∀ u < n, encBit s[pos mS + u * n + u]? = false
          · rw [if_pos hi]
            rw [if_pos (hiff.mpr hi)] at hfor
            obtain ⟨tF, htF, p2, hp2L, hp2K, _, hF⟩ := hfor
            exact ⟨tF, by omega, p2, hp2L, fun j hj => (hp2K j hj).trans (hp1K j hj), hF⟩
          · rw [if_neg hi]
            have hni : ¬ ∀ v, p1 vS ≤ v → v < p1 vE → encBit s[pos mS + (v - pos vS) * n + (v - pos vS)]? = false :=
              fun h => hi (hiff.mp h)
            rw [if_neg hni] at hfor
            obtain ⟨tF, htF, pout, hF⟩ := hfor
            exact ⟨tF, by omega, pout, hF⟩
    by_cases hirr : checkIrrefl = true → ∀ u < n, encBit s[pos mS + u * n + u]? = false
    · rw [if_pos hirr] at hirr_exec
      obtain ⟨tI, htI, p2, hp2L, hp2K, hI⟩ := hirr_exec
      -- Phase 3: symmetry double loop!
      let innerBody : PMStmt EncSym 24 Unit :=
        .seq (PMStmt.seekMatPos 20 mS vS 16 vS vE 17 22 23)
          (.seq (PMStmt.seekMatPos 21 mS vS 17 vS vE 16 22 23)
            (.ite (fun _ syms _ _ => encBit (syms 20) == encBit (syms 21)) .noop .reject))
      have houter := execs_forRange s (iS := vS) (iE := vE) (idx := 16)
        (hne _ _ hvS (by decide)) (hne _ _ hvE (by decide))
        (fun j : Fin 24 => j.val < 16) hvS hvE (by omega)
        (stmtForRange vS vE 17 innerBody)
        () p2 hp2L (by rw [hp2K vS hvS, hp2K vE hvE]; exact hv)
        (40 * (s.length + 1) ^ 3)
        (fun uVal => ∀ vVal, pos vS ≤ vVal → vVal < pos vE →
          encBit s[pos mS + (uVal - pos vS) * n + (vVal - pos vS)]? =
          encBit s[pos mS + (vVal - pos vS) * n + (uVal - pos vS)]?)
        (by
          intro p hpL hpK hu1 hu2
          have hpvS : p vS = pos vS := (hpK vS hvS).trans (hp2K vS hvS)
          have hpvE : p vE = pos vE := (hpK vE hvE).trans (hp2K vE hvE)
          have hpmS : p mS = pos mS := (hpK mS hmS).trans (hp2K mS hmS)
          have hu1' : pos vS ≤ p 16 := by rwa [hp2K vS hvS] at hu1
          have hu2' : p 16 < pos vE := by rwa [hp2K vE hvE] at hu2
          have hinner := execs_forRange s (iS := vS) (iE := vE) (idx := 17)
            (hne _ _ hvS (by decide)) (hne _ _ hvE (by decide))
            (fun j : Fin 24 => j.val < 16 ∨ j = 16) (Or.inl hvS) (Or.inl hvE) (by omega)
            innerBody () p hpL (by rw [hpvS, hpvE]; exact hv)
            (30 * (s.length + 1) ^ 2 + 2)
            (fun vVal => encBit s[pos mS + (p 16 - pos vS) * n + (vVal - pos vS)]? =
                         encBit s[pos mS + (vVal - pos vS) * n + (p 16 - pos vS)]?)
            (by
              intro q hqL hqK hv1 hv2
              have hqvS : q vS = pos vS := (hqK vS (Or.inl hvS)).trans hpvS
              have hqvE : q vE = pos vE := (hqK vE (Or.inl hvE)).trans hpvE
              have hqmS : q mS = pos mS := (hqK mS (Or.inl hmS)).trans hpmS
              have hq16 : q 16 = p 16 := hqK 16 (Or.inr rfl)
              have hv1' : pos vS ≤ q 17 := by rwa [hpvS] at hv1
              have hv2' : q 17 < pos vE := by rwa [hpvE] at hv2
              have hbd1 : q mS + (q 16 - q vS) * (q vE - q vS) + (q 17 - q vS) ≤ s.length := by
                have hm1 : (p 16 - pos vS) * n + (q 17 - pos vS) < n * n := by
                  have h1 : (p 16 - pos vS + 1) * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
                  have h2 : (p 16 - pos vS) * n + n = (p 16 - pos vS + 1) * n := by ring
                  omega
                have : pos mE ≤ s.length := hposL mE
                dsimp only [n] at hm1 hlen
                rw [hqmS, hq16, hqvS, hqvE]; omega
              have hbd2 : q mS + (q 17 - q vS) * (q vE - q vS) + (q 16 - q vS) ≤ s.length := by
                have hm1 : (q 17 - pos vS) * n + (p 16 - pos vS) < n * n := by
                  have h1 : (q 17 - pos vS + 1) * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
                  have h2 : (q 17 - pos vS) * n + n = (q 17 - pos vS + 1) * n := by ring
                  omega
                have : pos mE ≤ s.length := hposL mE
                dsimp only [n] at hm1 hlen
                rw [hqmS, hq16, hqvS, hqvE]; omega
              obtain ⟨ts1, a1, a2, hts1, ha1, ha2, hseek1⟩ := PMStmt.execs_seekMatPos s
                (out := 20) (segStart := mS) (rStart := vS) (rCur := 16) (cStart := vS) (cEnd := vE) (cCur := 17) (tmp1 := 22) (tmp2 := 23)
                (hne _ _ hmS (by decide)) (hne _ _ hvS (by decide)) (by decide)
                (hne _ _ hvS (by decide)) (hne _ _ hvE (by decide)) (by decide)
                (by decide) (by decide) (hne _ _ hvS (by decide)) (by decide)
                (hne _ _ hvS (by decide)) (hne _ _ hvE (by decide)) (by decide) (by decide)
                (by decide) (hne _ _ hvS (by decide)) (hne _ _ hvE (by decide)) (by decide)
                () q (hqL mS) (by omega) (hqL 16) (by omega) (hqL vE) (by omega) (hqL 17) hbd1 hqL
              set q1 := Function.update (Function.update (Function.update q 23 a2) 22 a1) 20
                (q mS + (q 16 - q vS) * (q vE - q vS) + (q 17 - q vS))
              have hq1L : ∀ j, q1 j ≤ s.length := fun j => by
                by_cases h20 : j = 20; · subst h20; simp [q1, hbd1]
                by_cases h22 : j = 22; · subst h22; simp [q1, h20, ha1]
                by_cases h23 : j = 23; · subst h23; simp [q1, h20, h22, ha2]
                simp [q1, h20, h22, h23, hqL j]
              have hq1K : ∀ j : Fin 24, (j.val < 16 ∨ j = 16 ∨ j = 17) → q1 j = q j := fun j hj => by
                have h20 : j ≠ 20 := by rcases hj with h | rfl | rfl; exact (hne _ _ h (by decide)).symm; decide; decide
                have h22 : j ≠ 22 := by rcases hj with h | rfl | rfl; exact (hne _ _ h (by decide)).symm; decide; decide
                have h23 : j ≠ 23 := by rcases hj with h | rfl | rfl; exact (hne _ _ h (by decide)).symm; decide; decide
                simp [q1, h20, h22, h23]
              have hbd2' : q1 mS + (q1 17 - q1 vS) * (q1 vE - q1 vS) + (q1 16 - q1 vS) ≤ s.length := by
                rw [hq1K mS (Or.inl hmS), hq1K 17 (Or.inr (Or.inr rfl)), hq1K vS (Or.inl hvS), hq1K vE (Or.inl hvE), hq1K 16 (Or.inr (Or.inl rfl))]; exact hbd2
              obtain ⟨ts2, b1, b2, hts2, hb1, hb2, hseek2⟩ := PMStmt.execs_seekMatPos s
                (out := 21) (segStart := mS) (rStart := vS) (rCur := 17) (cStart := vS) (cEnd := vE) (cCur := 16) (tmp1 := 22) (tmp2 := 23)
                (hne _ _ hmS (by decide)) (hne _ _ hvS (by decide)) (by decide)
                (hne _ _ hvS (by decide)) (hne _ _ hvE (by decide)) (by decide)
                (by decide) (by decide) (hne _ _ hvS (by decide)) (by decide)
                (hne _ _ hvS (by decide)) (hne _ _ hvE (by decide)) (by decide) (by decide)
                (by decide) (hne _ _ hvS (by decide)) (hne _ _ hvE (by decide)) (by decide)
                () q1 (hq1L mS) (by rw [hq1K vS (Or.inl hvS), hq1K 17 (Or.inr (Or.inr rfl))]; omega) (hq1L 17)
                (by rw [hq1K vS (Or.inl hvS), hq1K vE (Or.inl hvE)]; omega) (hq1L vE)
                (by rw [hq1K vS (Or.inl hvS), hq1K 16 (Or.inr (Or.inl rfl))]; omega) (hq1L 16) hbd2' hq1L
              set q2 := Function.update (Function.update (Function.update q1 23 b2) 22 b1) 21
                (q1 mS + (q1 17 - q1 vS) * (q1 vE - q1 vS) + (q1 16 - q1 vS))
              have hq2_20 : q2 20 = pos mS + (p 16 - pos vS) * n + (q 17 - pos vS) := by
                simp [q2, q1, hqmS, hq16, hqvS, hqvE, n]
              have hq2_21 : q2 21 = pos mS + (q 17 - pos vS) * n + (p 16 - pos vS) := by
                simp [q2, hq1K mS (Or.inl hmS), hq1K 17 (Or.inr (Or.inr rfl)), hq1K vS (Or.inl hvS), hq1K vE (Or.inl hvE), hq1K 16 (Or.inr (Or.inl rfl)), hqmS, hq16, hqvS, hqvE, n]
              by_cases heqB : encBit s[pos mS + (p 16 - pos vS) * n + (q 17 - pos vS)]? =
                  encBit s[pos mS + (q 17 - pos vS) * n + (p 16 - pos vS)]?
              · simp only [heqB, ↓reduceIte]
                have hite := (PMStmt.execs_ite_true (cond := fun _ syms _ _ => encBit (syms 20) == encBit (syms 21)) (s₁ := .noop) (s₂ := .reject) (s := s) (r := ()) (pos := q2) (by dsimp only; rw [hq2_20, hq2_21, heqB]; simp)).1 () q2 (PMStmt.execs_noop s () q2)
                refine ⟨_, by omega, q2, ?_, ?_, ?_, PMStmt.execs_seq_done hseek1 (PMStmt.execs_seq_done hseek2 hite)⟩
                · intro j
                  by_cases h21 : j = 21; · subst h21; simp [q2, hbd2']
                  by_cases h22 : j = 22; · subst h22; simp [q2, h21, hb1]
                  by_cases h23 : j = 23; · subst h23; simp [q2, h21, h22, hb2]
                  simp [q2, h21, h22, h23, hq1L j]
                · intro j hj
                  have h21 : j ≠ 21 := by rcases hj with h | rfl; exact (hne _ _ h (by decide)).symm; decide
                  have h22 : j ≠ 22 := by rcases hj with h | rfl; exact (hne _ _ h (by decide)).symm; decide
                  have h23 : j ≠ 23 := by rcases hj with h | rfl; exact (hne _ _ h (by decide)).symm; decide
                  simp [q2, h21, h22, h23]
                  exact hq1K j (hj.elim Or.inl (fun h => Or.inr (Or.inl h)))
                · simp [q2, hq1K 17 (Or.inr (Or.inr rfl))]
              · simp only [heqB, ↓reduceIte]
                have hneB : (encBit s[pos mS + (p 16 - pos vS) * n + (q 17 - pos vS)]? ==
                    encBit s[pos mS + (q 17 - pos vS) * n + (p 16 - pos vS)]?) = false := by
                  simp [heqB]
                have hite := (PMStmt.execs_ite_false (cond := fun _ syms _ _ => encBit (syms 20) == encBit (syms 21)) (s₁ := .noop) (s₂ := .reject) (s := s) (r := ()) (pos := q2) (by dsimp only; rw [hq2_20, hq2_21]; exact hneB)).2.2 q2 (PMStmt.execs_reject s () q2)
                exact ⟨_, by omega, q2, PMStmt.execs_seq_reject_right hseek1 (PMStmt.execs_seq_reject_right hseek2 hite)⟩)
          have htb : 4 * s.length + 3 + (pos vE - pos vS) * (30 * (s.length + 1) ^ 2 + 2 + 3) ≤ 40 * (s.length + 1) ^ 3 := by
            have : pos vE - pos vS ≤ s.length := by have := hposL vE; omega
            have hmp := mul_poly2_le (C := 30) (D := 5) (B := 40) this (by decide)
            simpa [Nat.add_assoc] using hmp
          rw [hpvS, hpvE] at hinner
          by_cases hrow : ∀ vVal, pos vS ≤ vVal → vVal < pos vE →
              encBit s[pos mS + (p 16 - pos vS) * n + (vVal - pos vS)]? =
              encBit s[pos mS + (vVal - pos vS) * n + (p 16 - pos vS)]?
          · rw [if_pos hrow] at hinner ⊢
            obtain ⟨tIn, htIn, p', hp'L, hp'K, _, hIn⟩ := hinner
            exact ⟨tIn, by omega, p', hp'L, fun j hj => hp'K j (Or.inl hj), hp'K 16 (Or.inr rfl), hIn⟩
          · rw [if_neg hrow] at hinner ⊢
            obtain ⟨tIn, htIn, pout, hIn⟩ := hinner
            exact ⟨tIn, by omega, pout, hIn⟩)
      have hsym_iff : (∀ uVal, p2 vS ≤ uVal → uVal < p2 vE → ∀ vVal, pos vS ≤ vVal → vVal < pos vE →
            encBit s[pos mS + (uVal - pos vS) * n + (vVal - pos vS)]? =
            encBit s[pos mS + (vVal - pos vS) * n + (uVal - pos vS)]?) ↔
          (∀ u < n, ∀ v < n, encBit s[pos mS + u * n + v]? = encBit s[pos mS + v * n + u]?) := by
        rw [hp2K vS hvS, hp2K vE hvE]
        constructor
        · intro h u hu v hv
          simpa [Nat.add_sub_cancel_left] using h (pos vS + u) (by omega) (by omega) (pos vS + v) (by omega) (by omega)
        · intro h uVal hu1 hu2 vVal hv1 hv2
          exact h (uVal - pos vS) (by omega) (vVal - pos vS) (by omega)
      have htot_b : tR + (tI + (4 * s.length + 3 + (p2 vE - p2 vS) * (40 * (s.length + 1) ^ 3 + 3))) ≤ 100 * (s.length + 1) ^ 4 := by
        have h1 : p2 vE - p2 vS ≤ s.length := by have := hp2L vE; omega
        have h2 : (s.length + 1) ^ 2 ≤ (s.length + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
        have h3 : (s.length + 1) ^ 3 ≤ (s.length + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
        have h4 : (p2 vE - p2 vS) * (40 * (s.length + 1) ^ 3 + 3) ≤ (s.length + 1) * (43 * (s.length + 1) ^ 3) := by
          apply Nat.mul_le_mul (by omega); have : 1 ≤ (s.length + 1) ^ 3 := Nat.one_le_pow 3 _ (by omega); omega
        have h5 : (s.length + 1) * (43 * (s.length + 1) ^ 3) = 43 * (s.length + 1) ^ 4 := by ring
        have h6 : 4 * s.length + 3 ≤ 4 * (s.length + 1) ^ 4 := by
          have : s.length + 1 ≤ (s.length + 1) ^ 4 := Nat.le_self_pow (by omega) (s.length + 1)
          omega
        omega
      by_cases hsym : ∀ u < n, ∀ v < n, encBit s[pos mS + u * n + v]? = encBit s[pos mS + v * n + u]?
      · have hP : P := ⟨hlen, hirr, hsym⟩
        rw [if_pos hP]
        rw [if_pos (hsym_iff.mpr hsym)] at houter
        obtain ⟨tO, htO, p3, _, _, _, hO⟩ := houter
        exact ⟨_, by omega, p3, PMStmt.execs_seq_done hR (PMStmt.execs_seq_done hI hO)⟩
      · have hnP : ¬ P := fun h => hsym h.2.2
        rw [if_neg hnP]
        have hns : ¬ ∀ uVal, p2 vS ≤ uVal → uVal < p2 vE → ∀ vVal, pos vS ≤ vVal → vVal < pos vE →
            encBit s[pos mS + (uVal - pos vS) * n + (vVal - pos vS)]? =
            encBit s[pos mS + (vVal - pos vS) * n + (uVal - pos vS)]? := fun h => hsym (hsym_iff.mp h)
        rw [if_neg hns] at houter
        obtain ⟨tO, htO, pout, hO⟩ := houter
        exact ⟨_, by omega, pout, PMStmt.execs_seq_reject_right hR (PMStmt.execs_seq_reject_right hI hO)⟩
    · have hnP : ¬ P := fun h => hirr h.2.1
      simp only [hnP, ↓reduceIte]
      simp only [hirr, ↓reduceIte] at hirr_exec
      obtain ⟨tI, htI, pout, hI⟩ := hirr_exec
      have htb : tR + tI ≤ 100 * (s.length + 1) ^ 4 := by
        have h2 : (s.length + 1) ^ 2 ≤ (s.length + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
        have h3 : (s.length + 1) ^ 3 ≤ (s.length + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      exact ⟨_, htb, pout, PMStmt.execs_seq_reject_right hR (PMStmt.execs_seq_reject_left hI)⟩
  · have hnP : ¬ P := fun h => hlen h.1
    rw [if_neg hnP]
    have hlen' : pos mE - pos mS ≠ (pos vE - pos vS) * (pos vE - pos vS) := hlen
    rw [if_neg hlen'] at hrect
    obtain ⟨tR, htR, pout, hR⟩ := hrect
    have htb : tR ≤ 100 * (s.length + 1) ^ 4 := by
      have h2 : (s.length + 1) ^ 2 ≤ (s.length + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    exact ⟨_, htb, pout, PMStmt.execs_seq_reject_left hR⟩

/-- Complete 24-head machine checking `HasFullSyntax s` AND square matrix validity for:
`0` → `ValidGraphBlock n0 m0`, `1` → `ValidGraphBlock n1 m1`, `2` → `ValidGraphBlock n2 m2`, `3` → `ValidColoring n0 y`! -/
def M_squareCheck (target : Fin 4) : PointerMachine EncSym 24 :=
  let body := match target with
    | ⟨0, _⟩ => stmtSquareBody 0 1 2 3 true
    | ⟨1, _⟩ => stmtSquareBody 4 5 6 7 true
    | ⟨2, _⟩ => stmtSquareBody 8 9 10 11 true
    | ⟨3, _⟩ => stmtSquareBody 0 1 12 13 false
  (PMStmt.seq stmtFindBounds (.seq body .accept)).toPM ()

end SchaeferGraphRamseyCheck

/-! ==================== CheckRelFinal.lean ==================== -/


namespace SchaeferGraphRamseyCheck

open Classical CookPvsNP BudgetCoreExchange SchaeferGraphRamsey SchaeferGraphRamseyPM SchaeferGraphRamseyPi2P

private lemma mul_add_lt_rect {u v r c : ℕ} (hu : u < r) (hv : v < c) : u * c + v < r * c :=
  calc u * c + v < u * c + c := Nat.add_lt_add_left hv _
    _ = (u + 1) * c := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ r * c := Nat.mul_le_mul_right c hu

private theorem replicate_vertex_matrixSep_inj' {n₁ n₂ : ℕ} {r₁ r₂ : List GraphSymbol}
    (h : List.replicate n₁ .vertex ++ .matrixSep :: r₁ = List.replicate n₂ .vertex ++ .matrixSep :: r₂) :
    n₁ = n₂ ∧ r₁ = r₂ := by
  induction n₁ generalizing n₂ with
  | zero => cases n₂ with | zero => simpa using h | succ n₂ => simp [List.replicate_succ] at h
  | succ n₁ ih =>
    cases n₂ with
    | zero => simp [List.replicate_succ] at h
    | succ n₂ =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨hn, hr⟩ := ih h
      exact ⟨by omega, hr⟩

private theorem bits_itemSep_inj' {a₁ a₂ b₁ b₂ : List GraphSymbol}
    (ha₁ : ∀ x ∈ a₁, isBitSym x = true) (ha₂ : ∀ x ∈ a₂, isBitSym x = true)
    (h : a₁ ++ .itemSep :: b₁ = a₂ ++ .itemSep :: b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  induction a₁ generalizing a₂ with
  | nil =>
    cases a₂ with
    | nil => simpa using h
    | cons x xs =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      have hx := ha₂ x (List.mem_cons_self ..); rw [← h.1] at hx; simp [isBitSym] at hx
  | cons x xs ih =>
    cases a₂ with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      have hx := ha₁ x (List.mem_cons_self ..); rw [h.1] at hx; simp [isBitSym] at hx
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨hxs, hbs⟩ := ih (fun z hz => ha₁ z (List.mem_cons_of_mem _ hz))
        (fun z hz => ha₂ z (List.mem_cons_of_mem _ hz)) h.2
      exact ⟨by rw [h.1, hxs], hbs⟩

theorem tripleSyntaxDecomp_unique {w : List GraphSymbol}
    {n0 n1 n2 n0' n1' n2' : ℕ} {m0 m1 m2 m0' m1' m2' : List GraphSymbol}
    (h1 : TripleSyntaxDecomp w n0 m0 n1 m1 n2 m2)
    (h2 : TripleSyntaxDecomp w n0' m0' n1' m1' n2' m2') :
    n0 = n0' ∧ m0 = m0' ∧ n1 = n1' ∧ m1 = m1' ∧ n2 = n2' ∧ m2 = m2' := by
  have heq := h1.1.symm.trans h2.1
  simp only [List.append_assoc, List.cons_append, List.nil_append] at heq
  obtain ⟨hn0, hr0⟩ := replicate_vertex_matrixSep_inj' heq
  obtain ⟨hm0, hr1⟩ := bits_itemSep_inj' h1.2.1 h2.2.1 hr0
  obtain ⟨hn1, hr2⟩ := replicate_vertex_matrixSep_inj' hr1
  obtain ⟨hm1, hr3⟩ := bits_itemSep_inj' h1.2.2.1 h2.2.2.1 hr2
  obtain ⟨hn2, hm2⟩ := replicate_vertex_matrixSep_inj' hr3
  exact ⟨hn0, hm0, hn1, hm1, hn2, hm2⟩

/-! ## Part 6: Helpers & `M_squareCheck_spec` -/

private theorem fin_ne_of_lt {a b : Fin 24} (h : a.val < b.val) : b ≠ a :=
  fun e => by have := congrArg Fin.val e; omega

private theorem fin_ne_of_lt' {a b : Fin 24} (h : a.val < b.val) : a ≠ b :=
  fun e => by have := congrArg Fin.val e; omega

private theorem poly_mono_pow (L a b : ℕ) (h : a ≤ b) : (L + 1) ^ a ≤ (L + 1) ^ b :=
  Nat.pow_le_pow_right (by omega) h

private theorem poly6_le_pow_add (C : ℕ) : ∃ d : ℕ, ∀ L : ℕ, C * (L + 1) ^ 6 ≤ L ^ d + d := by
  refine ⟨C * 64 + 24, fun L => ?_⟩
  by_cases hL : L ≤ 1
  · have h1 : (L + 1) ^ 6 ≤ 64 := by
      have : L + 1 ≤ 2 := by omega
      exact (Nat.pow_le_pow_left this 6).trans (by norm_num)
    have h2 : C * (L + 1) ^ 6 ≤ C * 64 := Nat.mul_le_mul_left C h1
    omega
  · have hL2 : 2 ≤ L := by omega
    have hL1 : L + 1 ≤ 2 * L := by omega
    have hpow1 : (L + 1) ^ 6 ≤ 64 * L ^ 6 := by
      calc (L + 1) ^ 6 ≤ (2 * L) ^ 6 := Nat.pow_le_pow_left hL1 6
        _ = 64 * L ^ 6 := by ring
    have hC_le : C * 64 ≤ L ^ (C * 64) := by
      calc C * 64 ≤ 2 ^ (C * 64) := Nat.le_of_lt (Nat.lt_two_pow_self)
        _ ≤ L ^ (C * 64) := Nat.pow_le_pow_left hL2 _
    have hmul : C * (L + 1) ^ 6 ≤ L ^ (C * 64 + 6) := by
      calc C * (L + 1) ^ 6 ≤ C * (64 * L ^ 6) := Nat.mul_le_mul_left C hpow1
        _ = (C * 64) * L ^ 6 := by ring
        _ ≤ L ^ (C * 64) * L ^ 6 := Nat.mul_le_mul_right _ hC_le
        _ = L ^ (C * 64 + 6) := (pow_add L _ _).symm
    have hge : L ^ (C * 64 + 6) ≤ L ^ (C * 64 + 24) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega

private theorem fb_pos_15_z {s pos w y z n0 m0 n1 m1 n2 m2}
    (hB : FullBounds s pos w y z n0 m0 n1 m1 n2 m2) : pos 15 = pos 14 + z.length := by
  rcases hB with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h15, _, _⟩; exact h15

private theorem fb_pos_15_len {s pos w y z n0 m0 n1 m1 n2 m2}
    (hB : FullBounds s pos w y z n0 m0 n1 m1 n2 m2) : pos 15 = s.length := by
  rcases hB with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h15L, _⟩; exact h15L

private theorem fb_pos_le {s pos w y z n0 m0 n1 m1 n2 m2}
    (hB : FullBounds s pos w y z n0 m0 n1 m1 n2 m2) : ∀ j : Fin 24, pos j ≤ s.length := by
  rcases hB with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hL⟩; exact hL

private theorem execs_rectLen16 {R : Type} (s : List EncSym)
    {rS rE cS cE mS mE : Fin 24}
    (hrS : rS.val < 16) (hrE : rE.val < 16) (hcS : cS.val < 16)
    (hcE : cE.val < 16) (hmS : mS.val < 16) (hmE : mE.val < 16)
    (r : R) (p : Fin 24 → ℕ) (hpL : ∀ j, p j ≤ s.length)
    (hr : p rS ≤ p rE) (hc : p cS ≤ p cE) (hm : p mS ≤ p mE) :
    if p mE - p mS = (p rE - p rS) * (p cE - p cS) then
      ∃ t ≤ 10 * (s.length + 1) ^ 2, ∃ p',
        (∀ j, p' j ≤ s.length) ∧
        (∀ j : Fin 24, j.val < 16 → p' j = p j) ∧
        PMStmt.Execs (stmtRectLen rS rE cS cE mS mE 16 17 20 : PMStmt EncSym 24 R) s r p t (.done r p')
    else
      ∃ t ≤ 10 * (s.length + 1) ^ 2, ∃ pout,
        PMStmt.Execs (stmtRectLen rS rE cS cE mS mE 16 17 20 : PMStmt EncSym 24 R) s r p t (.rejected pout) := by
  have h := execs_rectLen (R := R) s
    (rS := rS) (rE := rE) (cS := cS) (cE := cE) (mS := mS) (mE := mE)
    (u := 16) (v := 17) (cur := 20)
    (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega))
    (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) (by decide)
    (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega))
    (fin_ne_of_lt (by omega)) (by decide)
    (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega))
    r p hr (hpL rE) hc (hpL cE) hm (hpL mE) hpL
  by_cases hE : p mE - p mS = (p rE - p rS) * (p cE - p cS)
  · rw [if_pos hE] at h ⊢
    obtain ⟨t, ht, pv, hpvL, hex⟩ := h
    set p' := Function.update (Function.update (Function.update p 17 pv) 16 (p rE)) 20 (p mE)
    refine ⟨t, ht, p', fun j => ?_, fun j hj => ?_, hex⟩
    · by_cases h20 : j = 20
      · subst h20; simp [p', hpL mE]
      · by_cases h16 : j = 16
        · subst h16; simp [p', hpL rE]
        · by_cases h17 : j = 17
          · subst h17; simp [p', hpvL]
          · simp [p', h20, h16, h17, hpL j]
    · simp [p', fin_ne_of_lt' (show j.val < (20 : Fin 24).val by omega),
            fin_ne_of_lt' (show j.val < (16 : Fin 24).val by omega),
            fin_ne_of_lt' (show j.val < (17 : Fin 24).val by omega)]
  · rw [if_neg hE] at h ⊢; exact h

/-- Predicate checked by `M_squareCheck target` on a full-syntax decomposition. -/
def SquareTargetPred (target : Fin 4)
    (n0 : ℕ) (m0 : List GraphSymbol) (n1 : ℕ) (m1 : List GraphSymbol)
    (n2 : ℕ) (m2 : List GraphSymbol) (y : List Bool) : Prop :=
  match target with
  | ⟨0, _⟩ => ValidGraphBlock n0 m0
  | ⟨1, _⟩ => ValidGraphBlock n1 m1
  | ⟨2, _⟩ => ValidGraphBlock n2 m2
  | ⟨3, _⟩ => ValidColoring n0 y

set_option maxHeartbeats 1200000 in
theorem M_squareCheck_spec (target : Fin 4) (s : List EncSym) :
    (M_squareCheck target).HaltsWithin (200 * (s.length + 1) ^ 4) s ∧
    ((M_squareCheck target).Accepts s ↔
      ∃ w y z n0 m0 n1 m1 n2 m2,
        FormatDecomp s w y z ∧ TripleSyntaxDecomp w n0 m0 n1 m1 n2 m2 ∧
        SquareTargetPred target n0 m0 n1 m1 n2 m2 y) := by
  have hfb := execs_findBounds (R := Unit) s ()
  by_cases hsyn : HasFullSyntax s
  · rw [if_pos hsyn] at hfb
    obtain ⟨tF, htF, pos, ⟨w, y, z, n0, m0, n1, m1, n2, m2, hB⟩, hExecF⟩ := hfb
    have hposL : ∀ j, pos j ≤ s.length := fb_pos_le hB
    have huniq_syn : ∀ w' y' z' n0' m0' n1' m1' n2' m2',
        FormatDecomp s w' y' z' → TripleSyntaxDecomp w' n0' m0' n1' m1' n2' m2' →
        w' = w ∧ y' = y ∧ z' = z ∧ n0' = n0 ∧ m0' = m0 ∧ n1' = n1 ∧ m1' = m1 ∧ n2' = n2 ∧ m2' = m2 := by
      intro w' y' z' n0' m0' n1' m1' n2' m2' hfmt' htri'
      obtain ⟨rfl, rfl, rfl⟩ := formatDecomp_unique hfmt' hB.1
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := tripleSyntaxDecomp_unique htri' hB.2.1
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hbound_tot : ∀ tB, tB ≤ 100 * (s.length + 1) ^ 4 → tF + (tB + 1) ≤ 200 * (s.length + 1) ^ 4 := by
      intro tB htB
      have h1 : s.length + 1 ≤ (s.length + 1) ^ 4 := Nat.le_self_pow (by omega) _
      omega
    have hbound_rej : ∀ tB, tB ≤ 100 * (s.length + 1) ^ 4 → tF + tB ≤ 200 * (s.length + 1) ^ 4 := by
      intro tB htB
      have h1 : s.length + 1 ≤ (s.length + 1) ^ 4 := Nat.le_self_pow (by omega) _
      omega
    have hfinish : ∀ (vS vE mS mE : Fin 24) (chk : Bool),
        vS.val < 16 → vE.val < 16 → mS.val < 16 → mE.val < 16 →
        pos vS ≤ pos vE → pos mS ≤ pos mE →
        ((pos mE - pos mS = (pos vE - pos vS) * (pos vE - pos vS) ∧
          (chk = true → ∀ u < pos vE - pos vS, encBit s[pos mS + u * (pos vE - pos vS) + u]? = false) ∧
          (∀ u < pos vE - pos vS, ∀ v < pos vE - pos vS,
            encBit s[pos mS + u * (pos vE - pos vS) + v]? = encBit s[pos mS + v * (pos vE - pos vS) + u]?)) ↔
          SquareTargetPred target n0 m0 n1 m1 n2 m2 y) →
        M_squareCheck target = (PMStmt.seq stmtFindBounds (.seq (stmtSquareBody vS vE mS mE chk) .accept)).toPM () →
        (M_squareCheck target).HaltsWithin (200 * (s.length + 1) ^ 4) s ∧
        ((M_squareCheck target).Accepts s ↔
          ∃ w' y' z' n0' m0' n1' m1' n2' m2',
            FormatDecomp s w' y' z' ∧ TripleSyntaxDecomp w' n0' m0' n1' m1' n2' m2' ∧
            SquareTargetPred target n0' m0' n1' m1' n2' m2' y') := by
      intro vS vE mS mE chk hvS hvE hmS hmE hve hme hiff hMeq
      rw [hMeq]
      have hsq := execs_squareBody s hvS hvE hmS hmE chk pos hposL hve hme
      by_cases hP : SquareTargetPred target n0 m0 n1 m1 n2 m2 y
      · rw [if_pos (hiff.mpr hP)] at hsq
        obtain ⟨tB, htB, p', hExecB⟩ := hsq
        have hAcc := PMStmt.execs_seq_accept_right hExecF (PMStmt.execs_seq_accept_right hExecB (PMStmt.execs_accept s () p'))
        obtain ⟨hhw, hacc⟩ := PMStmt.toPM_of_execs_accept _ () s hAcc
        exact ⟨haltsWithin_mono _ s (hbound_tot tB htB) hhw,
               ⟨fun _ => ⟨w, y, z, n0, m0, n1, m1, n2, m2, hB.1, hB.2.1, hP⟩, fun _ => hacc⟩⟩
      · rw [if_neg (fun h => hP (hiff.mp h))] at hsq
        obtain ⟨tB, htB, pout, hExecB⟩ := hsq
        have hRej := PMStmt.execs_seq_reject_right hExecF (PMStmt.execs_seq_reject_left (s₂ := .accept) hExecB)
        obtain ⟨hhw, hnacc⟩ := PMStmt.toPM_of_execs_reject _ () s hRej
        refine ⟨haltsWithin_mono _ s (hbound_rej tB htB) hhw, ⟨fun h => (hnacc h).elim, ?_⟩⟩
        rintro ⟨w', y', z', n0', m0', n1', m1', n2', m2', hfmt', htri', hP'⟩
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := huniq_syn _ _ _ _ _ _ _ _ _ hfmt' htri'
        exact (hP hP').elim
    rcases hB with ⟨hfmt, htri, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h15L, hL⟩
    have hB_re : FullBounds s pos w y z n0 m0 n1 m1 n2 m2 :=
      ⟨hfmt, htri, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h15L, hL⟩
    fin_cases target
    · apply hfinish 0 1 2 3 true (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ rfl
      have hsub_v : pos 1 - pos 0 = n0 := by omega
      have hsub_m : pos 3 - pos 2 = m0.length := by omega
      simp only [hsub_v, hsub_m, SquareTargetPred, ValidGraphBlock, true_implies]
      constructor
      · rintro ⟨hlen, hirr, hsym⟩
        refine ⟨hlen, htri.2.1, fun u hu => ?_, fun u hu v hv => ?_⟩
        · have hi : u * n0 + u < m0.length := by rw [hlen]; exact mul_add_lt_rect hu hu
          have hg := fullBounds_get_m0 hB_re (u * n0 + u) hi
          rw [← Nat.add_assoc] at hg; rw [← hg]; exact hirr u hu
        · have hi1 : u * n0 + v < m0.length := by rw [hlen]; exact mul_add_lt_rect hu hv
          have hi2 : v * n0 + u < m0.length := by rw [hlen]; exact mul_add_lt_rect hv hu
          have hg1 := fullBounds_get_m0 hB_re (u * n0 + v) hi1
          have hg2 := fullBounds_get_m0 hB_re (v * n0 + u) hi2
          rw [← Nat.add_assoc] at hg1 hg2; rw [← hg1, ← hg2]; exact hsym u hu v hv
      · rintro ⟨hlen, _, hirr, hsym⟩
        refine ⟨hlen, fun u hu => ?_, fun u hu v hv => ?_⟩
        · have hi : u * n0 + u < m0.length := by rw [hlen]; exact mul_add_lt_rect hu hu
          have hg := fullBounds_get_m0 hB_re (u * n0 + u) hi
          rw [← Nat.add_assoc] at hg; rw [hg]; exact hirr u hu
        · have hi1 : u * n0 + v < m0.length := by rw [hlen]; exact mul_add_lt_rect hu hv
          have hi2 : v * n0 + u < m0.length := by rw [hlen]; exact mul_add_lt_rect hv hu
          have hg1 := fullBounds_get_m0 hB_re (u * n0 + v) hi1
          have hg2 := fullBounds_get_m0 hB_re (v * n0 + u) hi2
          rw [← Nat.add_assoc] at hg1 hg2; rw [hg1, hg2]; exact hsym u hu v hv
    · apply hfinish 4 5 6 7 true (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ rfl
      have hsub_v : pos 5 - pos 4 = n1 := by omega
      have hsub_m : pos 7 - pos 6 = m1.length := by omega
      simp only [hsub_v, hsub_m, SquareTargetPred, ValidGraphBlock, true_implies]
      constructor
      · rintro ⟨hlen, hirr, hsym⟩
        refine ⟨hlen, htri.2.2.1, fun u hu => ?_, fun u hu v hv => ?_⟩
        · have hi : u * n1 + u < m1.length := by rw [hlen]; exact mul_add_lt_rect hu hu
          have hg := fullBounds_get_m1 hB_re (u * n1 + u) hi
          rw [← Nat.add_assoc] at hg; rw [← hg]; exact hirr u hu
        · have hi1 : u * n1 + v < m1.length := by rw [hlen]; exact mul_add_lt_rect hu hv
          have hi2 : v * n1 + u < m1.length := by rw [hlen]; exact mul_add_lt_rect hv hu
          have hg1 := fullBounds_get_m1 hB_re (u * n1 + v) hi1
          have hg2 := fullBounds_get_m1 hB_re (v * n1 + u) hi2
          rw [← Nat.add_assoc] at hg1 hg2; rw [← hg1, ← hg2]; exact hsym u hu v hv
      · rintro ⟨hlen, _, hirr, hsym⟩
        refine ⟨hlen, fun u hu => ?_, fun u hu v hv => ?_⟩
        · have hi : u * n1 + u < m1.length := by rw [hlen]; exact mul_add_lt_rect hu hu
          have hg := fullBounds_get_m1 hB_re (u * n1 + u) hi
          rw [← Nat.add_assoc] at hg; rw [hg]; exact hirr u hu
        · have hi1 : u * n1 + v < m1.length := by rw [hlen]; exact mul_add_lt_rect hu hv
          have hi2 : v * n1 + u < m1.length := by rw [hlen]; exact mul_add_lt_rect hv hu
          have hg1 := fullBounds_get_m1 hB_re (u * n1 + v) hi1
          have hg2 := fullBounds_get_m1 hB_re (v * n1 + u) hi2
          rw [← Nat.add_assoc] at hg1 hg2; rw [hg1, hg2]; exact hsym u hu v hv
    · apply hfinish 8 9 10 11 true (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ rfl
      have hsub_v : pos 9 - pos 8 = n2 := by omega
      have hsub_m : pos 11 - pos 10 = m2.length := by omega
      simp only [hsub_v, hsub_m, SquareTargetPred, ValidGraphBlock, true_implies]
      constructor
      · rintro ⟨hlen, hirr, hsym⟩
        refine ⟨hlen, htri.2.2.2, fun u hu => ?_, fun u hu v hv => ?_⟩
        · have hi : u * n2 + u < m2.length := by rw [hlen]; exact mul_add_lt_rect hu hu
          have hg := fullBounds_get_m2 hB_re (u * n2 + u) hi
          rw [← Nat.add_assoc] at hg; rw [← hg]; exact hirr u hu
        · have hi1 : u * n2 + v < m2.length := by rw [hlen]; exact mul_add_lt_rect hu hv
          have hi2 : v * n2 + u < m2.length := by rw [hlen]; exact mul_add_lt_rect hv hu
          have hg1 := fullBounds_get_m2 hB_re (u * n2 + v) hi1
          have hg2 := fullBounds_get_m2 hB_re (v * n2 + u) hi2
          rw [← Nat.add_assoc] at hg1 hg2; rw [← hg1, ← hg2]; exact hsym u hu v hv
      · rintro ⟨hlen, _, hirr, hsym⟩
        refine ⟨hlen, fun u hu => ?_, fun u hu v hv => ?_⟩
        · have hi : u * n2 + u < m2.length := by rw [hlen]; exact mul_add_lt_rect hu hu
          have hg := fullBounds_get_m2 hB_re (u * n2 + u) hi
          rw [← Nat.add_assoc] at hg; rw [hg]; exact hirr u hu
        · have hi1 : u * n2 + v < m2.length := by rw [hlen]; exact mul_add_lt_rect hu hv
          have hi2 : v * n2 + u < m2.length := by rw [hlen]; exact mul_add_lt_rect hv hu
          have hg1 := fullBounds_get_m2 hB_re (u * n2 + v) hi1
          have hg2 := fullBounds_get_m2 hB_re (v * n2 + u) hi2
          rw [← Nat.add_assoc] at hg1 hg2; rw [hg1, hg2]; exact hsym u hu v hv
    · apply hfinish 0 1 12 13 false (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ rfl
      have hsub_v : pos 1 - pos 0 = n0 := by omega
      have hsub_m : pos 13 - pos 12 = y.length := by omega
      simp only [hsub_v, hsub_m, SquareTargetPred, ValidColoring, Bool.false_eq_true, false_implies, true_and]
      constructor
      · rintro ⟨hlen, hsym⟩
        refine ⟨hlen, fun u hu v hv => ?_⟩
        have hi1 : u * n0 + v < y.length := by rw [hlen]; exact mul_add_lt_rect hu hv
        have hi2 : v * n0 + u < y.length := by rw [hlen]; exact mul_add_lt_rect hv hu
        have hg1 := fullBounds_get_y hB_re (u * n0 + v) hi1
        have hg2 := fullBounds_get_y hB_re (v * n0 + u) hi2
        rw [← Nat.add_assoc] at hg1 hg2; unfold matGet; rw [← hg1, ← hg2]; exact hsym u hu v hv
      · rintro ⟨hlen, hsym⟩
        refine ⟨hlen, fun u hu v hv => ?_⟩
        have hi1 : u * n0 + v < y.length := by rw [hlen]; exact mul_add_lt_rect hu hv
        have hi2 : v * n0 + u < y.length := by rw [hlen]; exact mul_add_lt_rect hv hu
        have hg1 := fullBounds_get_y hB_re (u * n0 + v) hi1
        have hg2 := fullBounds_get_y hB_re (v * n0 + u) hi2
        rw [← Nat.add_assoc] at hg1 hg2; rw [hg1, hg2]; exact hsym u hu v hv
  · rw [if_neg hsyn] at hfb
    obtain ⟨tF, htF, pout, hExecF⟩ := hfb
    have hRej : PMStmt.Execs
        (PMStmt.seq stmtFindBounds (.seq (match target with
          | ⟨0, _⟩ => stmtSquareBody 0 1 2 3 true
          | ⟨1, _⟩ => stmtSquareBody 4 5 6 7 true
          | ⟨2, _⟩ => stmtSquareBody 8 9 10 11 true
          | ⟨3, _⟩ => stmtSquareBody 0 1 12 13 false) .accept))
        s () (fun _ => 0) tF (.rejected pout) :=
      PMStmt.execs_seq_reject_left hExecF
    obtain ⟨hhw, hnacc⟩ := PMStmt.toPM_of_execs_reject _ () s hRej
    have htb : tF ≤ 200 * (s.length + 1) ^ 4 := by
      have h1 : s.length + 1 ≤ (s.length + 1) ^ 4 := Nat.le_self_pow (by omega) _
      omega
    refine ⟨haltsWithin_mono _ s htb hhw, ⟨fun h => (hnacc h).elim, ?_⟩⟩
    rintro ⟨w, y, z, n0, m0, n1, m1, n2, m2, hfmt, htri, _⟩
    exact (hsyn ⟨w, y, z, hfmt, n0, m0, n1, m1, n2, m2, htri⟩).elim

/-! ## Part 7: `stmtZHeader` and generic `Z`-check machine wrapper -/

def stmtZHeader {R : Type} (vPS vPE : Fin 24) (col : Bool) : PMStmt EncSym 24 R :=
  .ite (fun _ syms _ sames => !sames 14 15 && (encBit (syms 14) == col))
    (.seq (.move 14 .right) (stmtRectLen vPS vPE 0 1 14 15 16 17 20))
    .reject

theorem execs_zHeader {R : Type} (s : List EncSym)
    {vPS vPE : Fin 24} (hvPS : vPS.val < 14) (hvPE : vPE.val < 14)
    (col : Bool) (r : R) (pos : Fin 24 → ℕ)
    {w y z n0 m0 n1 m1 n2 m2}
    (hB : FullBounds s pos w y z n0 m0 n1 m1 n2 m2) (hvp : pos vPS ≤ pos vPE) :
    let np := pos vPE - pos vPS
    if ∃ z', z = col :: z' ∧ z'.length = np * n0 then
      ∃ t ≤ 10 * (s.length + 1) ^ 2 + 2, ∃ p',
        (∀ j, p' j ≤ s.length) ∧
        (∀ j : Fin 24, j.val < 16 → j ≠ 14 → p' j = pos j) ∧
        p' 14 = pos 14 + 1 ∧
        PMStmt.Execs (stmtZHeader vPS vPE col) s r pos t (.done r p')
    else
      ∃ t ≤ 10 * (s.length + 1) ^ 2 + 2, ∃ pout,
        PMStmt.Execs (stmtZHeader vPS vPE col) s r pos t (.rejected pout) := by
  intro np
  have h0 : pos 0 = 0 := hB.2.2.1
  have h1 : pos 1 = n0 := hB.2.2.2.1
  have h15 : pos 15 = pos 14 + z.length := fb_pos_15_z hB
  have h15L : pos 15 = s.length := fb_pos_15_len hB
  have hposL : ∀ j, pos j ≤ s.length := fb_pos_le hB
  cases hz : z with
  | nil =>
      have hno : ¬ ∃ z', ([] : List Bool) = col :: z' ∧ z'.length = np * n0 := by rintro ⟨_, h, _⟩; cases h
      rw [if_neg hno]
      have h14eq : pos 14 = pos 15 := by rw [h15, hz]; simp
      have hc : (!decide (pos 14 = pos 15) && (encBit s[pos 14]? == col)) = false := by simp [h14eq]
      exact ⟨2, by omega, pos, (PMStmt.execs_ite_false (cond := fun _ syms _ sames => !sames 14 15 && (encBit (syms 14) == col)) hc).2.2 pos (PMStmt.execs_reject s r pos)⟩
  | cons b z' =>
      have h14lt : pos 14 < pos 15 := by rw [h15, hz]; simp
      have hhead : encBit s[pos 14]? = b := by
        have hg := fullBounds_get_z hB 0 (by rw [hz]; simp)
        simpa [hz] using hg
      by_cases hb : b = col
      · subst hb
        have hc : (!decide (pos 14 = pos 15) && (encBit s[pos 14]? == b)) = true := by
          simp [Nat.ne_of_lt h14lt, hhead]
        have hmv := PMStmt.execs_move (R := R) s 14 .right r pos
        set p1 := Function.update pos 14 (Dir.right.apply s.length (pos 14))
        have hp1_14 : p1 14 = pos 14 + 1 := by simp [p1, Dir.apply, show pos 14 < s.length by omega]
        have hp1_other : ∀ j : Fin 24, j ≠ 14 → p1 j = pos j := fun j hj => by simp [p1, hj]
        have hp1L : ∀ j, p1 j ≤ s.length := fun j => by
          by_cases hj : j = 14
          · subst hj; omega
          · rw [hp1_other j hj]; exact hposL j
        have hvPS14 : vPS ≠ 14 := fin_ne_of_lt' (by omega)
        have hvPE14 : vPE ≠ 14 := fin_ne_of_lt' (by omega)
        have hrect := execs_rectLen16 (R := R) s
          (rS := vPS) (rE := vPE) (cS := 0) (cE := 1) (mS := 14) (mE := 15)
          (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
          r p1 hp1L (by rw [hp1_other _ hvPS14, hp1_other _ hvPE14]; exact hvp)
          (by rw [hp1_other 0 (by decide), hp1_other 1 (by decide)]; omega)
          (by rw [hp1_other 15 (by decide)]; omega)
        have hm_sub : p1 15 - p1 14 = z'.length := by
          rw [hp1_other 15 (by decide), hp1_14, h15, hz]; simp; omega
        have hr_sub : p1 vPE - p1 vPS = np := by
          rw [hp1_other _ hvPE14, hp1_other _ hvPS14]
        have hc_sub : p1 1 - p1 0 = n0 := by
          rw [hp1_other 1 (by decide), hp1_other 0 (by decide), h1, h0]; omega
        rw [hm_sub, hr_sub, hc_sub] at hrect
        by_cases hlen : z'.length = np * n0
        · have hex : ∃ z'', (b :: z') = b :: z'' ∧ z''.length = np * n0 := ⟨z', rfl, hlen⟩
          rw [if_pos hex]
          rw [if_pos hlen] at hrect
          obtain ⟨tR, htR, p2, hp2L, hp2O, hExecR⟩ := hrect
          refine ⟨1 + tR + 1, by omega, p2, hp2L, ?_, ?_, (PMStmt.execs_ite_true (cond := fun _ syms _ sames => !sames 14 15 && (encBit (syms 14) == b)) hc).1 r p2 (PMStmt.execs_seq_done hmv hExecR)⟩
          · intro j hj hj14; rw [hp2O j hj, hp1_other j hj14]
          · rw [hp2O 14 (by decide), hp1_14]
        · have hno : ¬ ∃ z'', (b :: z') = b :: z'' ∧ z''.length = np * n0 := by
            rintro ⟨z'', heq, hl⟩; cases heq; exact hlen hl
          rw [if_neg hno]
          rw [if_neg hlen] at hrect
          obtain ⟨tR, htR, pout, hExecR⟩ := hrect
          exact ⟨1 + tR + 1, by omega, pout, (PMStmt.execs_ite_true (cond := fun _ syms _ sames => !sames 14 15 && (encBit (syms 14) == b)) hc).2.2 pout (PMStmt.execs_seq_reject_right hmv hExecR)⟩
      · have hno : ¬ ∃ z'', (b :: z') = col :: z'' ∧ z''.length = np * n0 := by
          rintro ⟨_, heq, _⟩; cases heq; exact hb rfl
        rw [if_neg hno]
        have hc : (!decide (pos 14 = pos 15) && (encBit s[pos 14]? == col)) = false := by
          simp [hhead, hb]
        exact ⟨2, by omega, pos, (PMStmt.execs_ite_false (cond := fun _ syms _ sames => !sames 14 15 && (encBit (syms 14) == col)) hc).2.2 pos (PMStmt.execs_reject s r pos)⟩

theorem fullBounds_get_zTail {s w y col z' n0 m0 n1 m1 n2 m2} {pos p : Fin 24 → ℕ}
    (hB : FullBounds s pos w y (col :: z') n0 m0 n1 m1 n2 m2)
    (hp14 : p 14 = pos 14 + 1) (i : ℕ) (hi : i < z'.length) :
    encBit s[p 14 + i]? = z'.getD i false := by
  have hg := fullBounds_get_z hB (i + 1) (by simp; omega)
  have heq : p 14 + i = pos 14 + (i + 1) := by omega
  rw [heq, hg]
  simp [List.getD_eq_getElem _ _ hi]

theorem execs_zCheckMachine {R : Type} [Fintype R] [DecidableEq R]
    (isRed col : Bool) (r₀ : R) (body : PMStmt EncSym 24 R)
    (B d : ℕ) (hd2 : 2 ≤ d)
    (Q : ℕ → List GraphSymbol → ℕ → List GraphSymbol → List Bool → List Bool → Prop)
    (hbody : ∀ (s : List EncSym) (pos p : Fin 24 → ℕ)
      (w : List GraphSymbol) (y z' : List Bool) (n0 : ℕ) (m0 : List GraphSymbol)
      (n1 : ℕ) (m1 : List GraphSymbol) (n2 : ℕ) (m2 : List GraphSymbol),
      FullBounds s pos w y (col :: z') n0 m0 n1 m1 n2 m2 →
      z'.length = (if isRed then n1 else n2) * n0 →
      (∀ j, p j ≤ s.length) →
      (∀ j : Fin 24, j.val < 16 → j ≠ 14 → p j = pos j) →
      p 14 = pos 14 + 1 →
      let np := if isRed then n1 else n2
      let mp := if isRed then m1 else m2
      if Q n0 m0 np mp y z' then
        ∃ t ≤ B * (s.length + 1) ^ d, ∃ p', PMStmt.Execs body s r₀ p t (.done r₀ p')
      else
        ∃ t ≤ B * (s.length + 1) ^ d, ∃ pout, PMStmt.Execs body s r₀ p t (.rejected pout)) :
    let vPS : Fin 24 := if isRed then 4 else 8
    let vPE : Fin 24 := if isRed then 5 else 9
    let M := (PMStmt.seq stmtFindBounds (.seq (stmtZHeader vPS vPE col) (.seq body .accept))).toPM r₀
    ∀ s : List EncSym,
      M.HaltsWithin ((B + 120) * (s.length + 1) ^ d) s ∧
      (M.Accepts s ↔
        ∃ w y z' n0 m0 n1 m1 n2 m2,
          FormatDecomp s w y (col :: z') ∧ TripleSyntaxDecomp w n0 m0 n1 m1 n2 m2 ∧
          z'.length = (if isRed then n1 else n2) * n0 ∧
          Q n0 m0 (if isRed then n1 else n2) (if isRed then m1 else m2) y z') := by
  intro vPS vPE M s
  have h1d : s.length + 1 ≤ (s.length + 1) ^ d := Nat.le_self_pow (by omega) _
  have h2d : (s.length + 1) ^ 2 ≤ (s.length + 1) ^ d := poly_mono_pow s.length 2 d hd2
  have hvPS_lt : vPS.val < 14 := by cases isRed <;> decide
  have hvPE_lt : vPE.val < 14 := by cases isRed <;> decide
  have hfb := execs_findBounds (R := R) s r₀
  by_cases hsyn : HasFullSyntax s
  · rw [if_pos hsyn] at hfb
    obtain ⟨tF, htF, pos, ⟨w, y, z, n0, m0, n1, m1, n2, m2, hB⟩, hExecF⟩ := hfb
    have hvp : pos vPS ≤ pos vPE := by
      rcases hB with ⟨_, _, _, _, _, _, _, h5, _, _, _, h9, _⟩
      cases isRed <;> simp [vPS, vPE] <;> omega
    have hnp : pos vPE - pos vPS = if isRed then n1 else n2 := by
      rcases hB with ⟨_, _, _, _, _, _, _, h5, _, _, _, h9, _⟩
      cases isRed <;> simp [vPS, vPE] <;> omega
    have hzh := execs_zHeader s hvPS_lt hvPE_lt col r₀ pos hB hvp
    rw [hnp] at hzh
    have huniq_syn : ∀ w' y' z'' n0' m0' n1' m1' n2' m2',
        FormatDecomp s w' y' (col :: z'') → TripleSyntaxDecomp w' n0' m0' n1' m1' n2' m2' →
        w' = w ∧ y' = y ∧ (col :: z'') = z ∧ n0' = n0 ∧ m0' = m0 ∧ n1' = n1 ∧ m1' = m1 ∧ n2' = n2 ∧ m2' = m2 := by
      intro w' y' z'' n0' m0' n1' m1' n2' m2' hfmt' htri'
      obtain ⟨rfl, rfl, hzeq⟩ := formatDecomp_unique hfmt' hB.1
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := tripleSyntaxDecomp_unique htri' hB.2.1
      exact ⟨rfl, rfl, hzeq, rfl, rfl, rfl, rfl, rfl, rfl⟩
    by_cases hhead : ∃ z', z = col :: z' ∧ z'.length = (if isRed then n1 else n2) * n0
    · rw [if_pos hhead] at hzh
      obtain ⟨z', rfl, hzlen⟩ := hhead
      obtain ⟨tH, htH, p1, hp1L, hp1O, hp1_14, hExecH⟩ := hzh
      have hbd := hbody s pos p1 w y z' n0 m0 n1 m1 n2 m2 hB hzlen hp1L hp1O hp1_14
      by_cases hQ : Q n0 m0 (if isRed then n1 else n2) (if isRed then m1 else m2) y z'
      · rw [if_pos hQ] at hbd
        obtain ⟨tB, htB, p2, hExecB⟩ := hbd
        have hAcc := PMStmt.execs_seq_accept_right hExecF (PMStmt.execs_seq_accept_right hExecH
          (PMStmt.execs_seq_accept_right hExecB (PMStmt.execs_accept s r₀ p2)))
        obtain ⟨hhw, hacc⟩ := PMStmt.toPM_of_execs_accept _ r₀ s hAcc
        have htb : tF + (tH + (tB + 1)) ≤ (B + 120) * (s.length + 1) ^ d := by
          have : 1 ≤ (s.length + 1) ^ d := Nat.one_le_pow d _ (by omega)
          have hmul : (B + 120) * (s.length + 1) ^ d = B * (s.length + 1) ^ d + 120 * (s.length + 1) ^ d := by ring
          omega
        exact ⟨haltsWithin_mono _ s htb hhw,
               ⟨fun _ => ⟨w, y, z', n0, m0, n1, m1, n2, m2, hB.1, hB.2.1, hzlen, hQ⟩, fun _ => hacc⟩⟩
      · rw [if_neg hQ] at hbd
        obtain ⟨tB, htB, pout, hExecB⟩ := hbd
        have hRej := PMStmt.execs_seq_reject_right hExecF (PMStmt.execs_seq_reject_right hExecH
          (PMStmt.execs_seq_reject_left (s₂ := .accept) hExecB))
        obtain ⟨hhw, hnacc⟩ := PMStmt.toPM_of_execs_reject _ r₀ s hRej
        have htb : tF + (tH + tB) ≤ (B + 120) * (s.length + 1) ^ d := by
          have : 1 ≤ (s.length + 1) ^ d := Nat.one_le_pow d _ (by omega)
          have hmul : (B + 120) * (s.length + 1) ^ d = B * (s.length + 1) ^ d + 120 * (s.length + 1) ^ d := by ring
          omega
        refine ⟨haltsWithin_mono _ s htb hhw, ⟨fun h => (hnacc h).elim, ?_⟩⟩
        rintro ⟨w', y', z'', n0', m0', n1', m1', n2', m2', hfmt', htri', _, hQ'⟩
        obtain ⟨rfl, rfl, hzeq, rfl, rfl, rfl, rfl, rfl, rfl⟩ := huniq_syn _ _ _ _ _ _ _ _ _ hfmt' htri'
        cases hzeq; exact (hQ hQ').elim
    · rw [if_neg hhead] at hzh
      obtain ⟨tH, htH, pout, hExecH⟩ := hzh
      have hRej := PMStmt.execs_seq_reject_right hExecF (PMStmt.execs_seq_reject_left (s₂ := .seq body .accept) hExecH)
      obtain ⟨hhw, hnacc⟩ := PMStmt.toPM_of_execs_reject _ r₀ s hRej
      have htb : tF + tH ≤ (B + 120) * (s.length + 1) ^ d := by
        have : 1 ≤ (s.length + 1) ^ d := Nat.one_le_pow d _ (by omega)
        have hmul : (B + 120) * (s.length + 1) ^ d = B * (s.length + 1) ^ d + 120 * (s.length + 1) ^ d := by ring
        omega
      refine ⟨haltsWithin_mono _ s htb hhw, ⟨fun h => (hnacc h).elim, ?_⟩⟩
      rintro ⟨w', y', z'', n0', m0', n1', m1', n2', m2', hfmt', htri', hzlen', _⟩
      obtain ⟨rfl, rfl, hzeq, rfl, rfl, rfl, rfl, rfl, rfl⟩ := huniq_syn _ _ _ _ _ _ _ _ _ hfmt' htri'
      exact (hhead ⟨z'', hzeq.symm, hzlen'⟩).elim
  · rw [if_neg hsyn] at hfb
    obtain ⟨tF, htF, pout, hExecF⟩ := hfb
    have hRej := PMStmt.execs_seq_reject_left (s₂ := .seq (stmtZHeader vPS vPE col) (.seq body .accept)) hExecF
    obtain ⟨hhw, hnacc⟩ := PMStmt.toPM_of_execs_reject _ r₀ s hRej
    have htb : tF ≤ (B + 120) * (s.length + 1) ^ d := by
      have hmul : (B + 120) * (s.length + 1) ^ d = B * (s.length + 1) ^ d + 120 * (s.length + 1) ^ d := by ring
      omega
    refine ⟨haltsWithin_mono _ s htb hhw, ⟨fun h => (hnacc h).elim, ?_⟩⟩
    rintro ⟨w, y, z', n0, m0, n1, m1, n2, m2, hfmt, htri, _⟩
    exact (hsyn ⟨w, y, col :: z', hfmt, n0, m0, n1, m1, n2, m2, htri⟩).elim

/-! ## Part 8: `M_zRowUnique`, `M_zRowExists`, `M_zColInj`, `M_zHom` -/

private theorem execs_seek20 {R : Type} (s : List EncSym)
    {segStart rStart rCur cStart cEnd cCur : Fin 24}
    (hseg : segStart.val < 20) (hrS : rStart.val < 20) (hrC : rCur.val < 20)
    (hcS : cStart.val < 20) (hcE : cEnd.val < 20) (hcC : cCur.val < 20)
    (r : R) (p : Fin 24 → ℕ) (hpL : ∀ j, p j ≤ s.length)
    (hr : p rStart ≤ p rCur) (hcE_le : p cStart ≤ p cEnd) (hcC_le : p cStart ≤ p cCur)
    (hfit : p segStart + (p rCur - p rStart) * (p cEnd - p cStart) + (p cCur - p cStart) ≤ s.length) :
    ∃ t ≤ 15 * (s.length + 1) ^ 2, ∃ p',
      (∀ j, p' j ≤ s.length) ∧
      (∀ j : Fin 24, j.val < 20 → p' j = p j) ∧
      p' 20 = p segStart + (p rCur - p rStart) * (p cEnd - p cStart) + (p cCur - p cStart) ∧
      PMStmt.Execs (PMStmt.seekMatPos 20 segStart rStart rCur cStart cEnd cCur 22 23) s r p t (.done r p') := by
  obtain ⟨t, p1, p2, ht, hp1L, hp2L, hex⟩ := PMStmt.execs_seekMatPos (R := R) s
    (out := (20 : Fin 24)) (segStart := segStart) (rStart := rStart) (rCur := rCur)
    (cStart := cStart) (cEnd := cEnd) (cCur := cCur) (tmp1 := (22 : Fin 24)) (tmp2 := (23 : Fin 24))
    (fin_ne_of_lt hseg) (fin_ne_of_lt hrS) (fin_ne_of_lt hrC)
    (fin_ne_of_lt hcS) (fin_ne_of_lt hcE) (fin_ne_of_lt hcC) (by decide) (by decide)
    (fin_ne_of_lt (show rStart.val < (22 : Fin 24).val by omega))
    (fin_ne_of_lt (show rCur.val < (22 : Fin 24).val by omega))
    (fin_ne_of_lt (show cStart.val < (22 : Fin 24).val by omega))
    (fin_ne_of_lt (show cEnd.val < (22 : Fin 24).val by omega))
    (fin_ne_of_lt (show cCur.val < (22 : Fin 24).val by omega)) (by decide)
    (fin_ne_of_lt (show rCur.val < (23 : Fin 24).val by omega))
    (fin_ne_of_lt (show cStart.val < (23 : Fin 24).val by omega))
    (fin_ne_of_lt (show cEnd.val < (23 : Fin 24).val by omega))
    (fin_ne_of_lt (show cCur.val < (23 : Fin 24).val by omega))
    r p (hpL segStart) hr (hpL rCur) hcE_le (hpL cEnd) hcC_le (hpL cCur) hfit hpL
  set p' := Function.update (Function.update (Function.update p 23 p2) 22 p1) 20
    (p segStart + (p rCur - p rStart) * (p cEnd - p cStart) + (p cCur - p cStart))
  refine ⟨t, ht, p', fun j => ?_, fun j hj => ?_, by simp [p'], hex⟩
  · by_cases h20 : j = 20
    · subst h20; simp [p', hfit]
    · by_cases h22 : j = 22
      · subst h22; simp [p', hp1L]
      · by_cases h23 : j = 23
        · subst h23; simp [p', hp2L]
        · simp [p', h20, h22, h23, hpL j]
  · simp [p', fin_ne_of_lt' (show j.val < (20 : Fin 24).val by omega),
          fin_ne_of_lt' (show j.val < (22 : Fin 24).val by omega),
          fin_ne_of_lt' (show j.val < (23 : Fin 24).val by omega)]

/-! ### 8a. `M_zRowUnique` -/

def stmtZRowUniqueBody (vPS vPE : Fin 24) : PMStmt EncSym 24 Unit :=
  stmtForRange vPS vPE 16
    (stmtForRange 0 1 17
      (stmtForRange 0 1 18
        (.ite (fun _ _ _ sames => sames 17 18) .noop
          (.seq (PMStmt.seekMatPos 20 14 vPS 16 0 1 17 22 23)
            (.ite (fun _ syms _ _ => encBit (syms 20))
              (.seq (PMStmt.seekMatPos 20 14 vPS 16 0 1 18 22 23)
                (.ite (fun _ syms _ _ => encBit (syms 20)) .reject .noop))
              .noop)))))

def M_zRowUnique (isRed col : Bool) : PointerMachine EncSym 24 :=
  let vPS : Fin 24 := if isRed then 4 else 8
  let vPE : Fin 24 := if isRed then 5 else 9
  (PMStmt.seq stmtFindBounds (.seq (stmtZHeader vPS vPE col) (.seq (stmtZRowUniqueBody vPS vPE) .accept))).toPM ()

set_option maxHeartbeats 800000 in
theorem M_zRowUnique_spec (isRed col : Bool) (s : List EncSym) :
    (M_zRowUnique isRed col).HaltsWithin (1200 * (s.length + 1) ^ 5) s ∧
    ((M_zRowUnique isRed col).Accepts s ↔
      ∃ w y z' n0 m0 n1 m1 n2 m2,
        FormatDecomp s w y (col :: z') ∧ TripleSyntaxDecomp w n0 m0 n1 m1 n2 m2 ∧
        z'.length = (if isRed then n1 else n2) * n0 ∧
        (∀ u < (if isRed then n1 else n2), ∀ v₁ < n0, ∀ v₂ < n0,
          matGet z' n0 u v₁ = true → matGet z' n0 u v₂ = true → v₁ = v₂)) := by
  have hmain := execs_zCheckMachine (R := Unit) isRed col ()
    (stmtZRowUniqueBody (if isRed then 4 else 8) (if isRed then 5 else 9)) 1000 5 (by omega)
    (fun n0 _ np _ _ z' => ∀ u < np, ∀ v₁ < n0, ∀ v₂ < n0, matGet z' n0 u v₁ = true → matGet z' n0 u v₂ = true → v₁ = v₂)
    (by
      intro s pos p w y z' n0 m0 n1 m1 n2 m2 hB hzlen hpL hpO hp14
      set vPS : Fin 24 := if isRed then 4 else 8
      set vPE : Fin 24 := if isRed then 5 else 9
      set np := if isRed then n1 else n2
      have hvPS_lt : vPS.val < 14 := by cases isRed <;> decide
      have hvPE_lt : vPE.val < 14 := by cases isRed <;> decide
      have hvPS_eq : p vPS = pos vPS := hpO vPS (by omega) (fin_ne_of_lt' hvPS_lt)
      have hvPE_eq : p vPE = pos vPE := hpO vPE (by omega) (fin_ne_of_lt' hvPE_lt)
      have hp0 : p 0 = 0 := by rw [hpO 0 (by decide) (by decide), hB.2.2.1]
      have hp1 : p 1 = n0 := by rw [hpO 1 (by decide) (by decide), hB.2.2.2.1]
      have hnp_eq : p vPE - p vPS = np := by
        rw [hvPE_eq, hvPS_eq]
        rcases hB with ⟨_, _, _, _, _, _, _, h5, _, _, _, h9, _⟩
        cases isRed <;> simp [vPS, vPE, np] <;> omega
      have hvSE : p vPS ≤ p vPE := by
        rw [hvPE_eq, hvPS_eq]
        rcases hB with ⟨_, _, _, _, _, _, _, h5, _, _, _, h9, _⟩
        cases isRed <;> simp [vPS, vPE] <;> omega
      have hfitZ : ∀ u < np, ∀ v < n0, p 14 + u * n0 + v < s.length := by
        intro u hu v hv
        have h15 : pos 15 = pos 14 + (col :: z').length := fb_pos_15_z hB
        have h15L : pos 15 = s.length := fb_pos_15_len hB
        have : u * n0 + v < z'.length := by rw [hzlen]; exact mul_add_lt_rect hu hv
        simp at h15; omega
      have hgetZ : ∀ u < np, ∀ v < n0, encBit s[p 14 + u * n0 + v]? = matGet z' n0 u v := by
        intro u hu v hv
        have hi : u * n0 + v < z'.length := by rw [hzlen]; exact mul_add_lt_rect hu hv
        have hg := fullBounds_get_zTail hB hp14 (u * n0 + v) hi
        rw [← Nat.add_assoc] at hg; exact hg
      have hout := execs_forRange s (iS := vPS) (iE := vPE) (idx := 16)
        (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega))
        (fun j => j.val < 16) (by omega) (by omega) (by decide)
        (stmtForRange 0 1 17 (stmtForRange 0 1 18
          (.ite (fun _ _ _ sames => sames 17 18) .noop
            (.seq (PMStmt.seekMatPos 20 14 vPS 16 0 1 17 22 23)
              (.ite (fun _ syms _ _ => encBit (syms 20))
                (.seq (PMStmt.seekMatPos 20 14 vPS 16 0 1 18 22 23)
                  (.ite (fun _ syms _ _ => encBit (syms 20)) .reject .noop))
                .noop)))))
        () p hpL hvSE (300 * (s.length + 1) ^ 4)
        (fun uVal => ∀ v₁ < n0, ∀ v₂ < n0, matGet z' n0 (uVal - p vPS) v₁ = true → matGet z' n0 (uVal - p vPS) v₂ = true → v₁ = v₂)
        (by
          intro pu hpuL hpuK hu1 hu2
          have hu_lt : pu 16 - p vPS < np := by omega
          have hmid := execs_forRange s (iS := 0) (iE := 1) (idx := 17)
            (by decide) (by decide)
            (fun j => j.val < 17) (by decide) (by decide) (by decide)
            (stmtForRange 0 1 18
              (.ite (fun _ _ _ sames => sames 17 18) .noop
                (.seq (PMStmt.seekMatPos 20 14 vPS 16 0 1 17 22 23)
                  (.ite (fun _ syms _ _ => encBit (syms 20))
                    (.seq (PMStmt.seekMatPos 20 14 vPS 16 0 1 18 22 23)
                      (.ite (fun _ syms _ _ => encBit (syms 20)) .reject .noop))
                    .noop))))
            () pu hpuL (by rw [hpuK 0 (by decide), hpuK 1 (by decide), hp0, hp1]; omega)
            (100 * (s.length + 1) ^ 3)
            (fun v₁ => ∀ v₂ < n0, matGet z' n0 (pu 16 - p vPS) v₁ = true → matGet z' n0 (pu 16 - p vPS) v₂ = true → v₁ = v₂)
            (by
              intro pv1 hpv1L hpv1K hv1a hv1b
              have hv1_lt : pv1 17 < n0 := by rw [hpuK 1 (by decide), hp1] at hv1b; omega
              have hinn := execs_forRange s (iS := 0) (iE := 1) (idx := 18)
                (by decide) (by decide)
                (fun j => j.val < 18) (by decide) (by decide) (by decide)
                (.ite (fun _ _ _ sames => sames 17 18) .noop
                  (.seq (PMStmt.seekMatPos 20 14 vPS 16 0 1 17 22 23)
                    (.ite (fun _ syms _ _ => encBit (syms 20))
                      (.seq (PMStmt.seekMatPos 20 14 vPS 16 0 1 18 22 23)
                        (.ite (fun _ syms _ _ => encBit (syms 20)) .reject .noop))
                      .noop)))
                () pv1 hpv1L (by rw [hpv1K 0 (by decide), hpv1K 1 (by decide), hpuK 0 (by decide), hpuK 1 (by decide), hp0, hp1]; omega)
                (40 * (s.length + 1) ^ 2)
                (fun v₂ => matGet z' n0 (pu 16 - p vPS) (pv1 17) = true → matGet z' n0 (pu 16 - p vPS) v₂ = true → pv1 17 = v₂)
                (by
                  intro pv2 hpv2L hpv2K hv2a hv2b
                  have hpv2_0 : pv2 0 = 0 := by rw [hpv2K 0 (by decide), hpv1K 0 (by decide), hpuK 0 (by decide), hp0]
                  have hpv2_1 : pv2 1 = n0 := by rw [hpv2K 1 (by decide), hpv1K 1 (by decide), hpuK 1 (by decide), hp1]
                  have hpv2_14 : pv2 14 = p 14 := by rw [hpv2K 14 (by decide), hpv1K 14 (by decide), hpuK 14 (by decide)]
                  have hpv2_vPS : pv2 vPS = p vPS := by rw [hpv2K vPS (by omega), hpv1K vPS (by omega), hpuK vPS (by omega)]
                  have hpv2_16 : pv2 16 = pu 16 := by rw [hpv2K 16 (by decide), hpv1K 16 (by decide)]
                  have hpv2_17 : pv2 17 = pv1 17 := hpv2K 17 (by decide)
                  have hv2_lt : pv2 18 < n0 := by rw [hpv1K 1 (by decide), hpuK 1 (by decide), hp1] at hv2b; omega
                  by_cases heq1718 : pv2 17 = pv2 18
                  · have hP : matGet z' n0 (pu 16 - p vPS) (pv1 17) = true → matGet z' n0 (pu 16 - p vPS) (pv2 18) = true → pv1 17 = pv2 18 :=
                      fun _ _ => by omega
                    rw [if_pos hP]
                    have hc : decide (pv2 17 = pv2 18) = true := by simp [heq1718]
                    exact ⟨2, by have : 1 ≤ (s.length + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega); omega, pv2, hpv2L, fun _ _ => rfl, rfl,
                      (PMStmt.execs_ite_true (cond := fun _ _ _ sames => sames 17 18) hc).1 () pv2 (PMStmt.execs_noop s () pv2)⟩
                  · have hc1 : decide (pv2 17 = pv2 18) = false := by simp [heq1718]
                    have hfit1 : pv2 14 + (pv2 16 - pv2 vPS) * (pv2 1 - pv2 0) + (pv2 17 - pv2 0) ≤ s.length := by
                      rw [hpv2_14, hpv2_16, hpv2_vPS, hpv2_1, hpv2_0, hpv2_17]; simp; exact (hfitZ _ hu_lt _ hv1_lt).le
                    obtain ⟨t1, ht1, q1, hq1L, hq1O, hq1_20, hEx1⟩ := execs_seek20 s
                      (by decide) (by omega) (by decide) (by decide) (by decide) (by decide)
                      () pv2 hpv2L (by rw [hpv2_16, hpv2_vPS]; omega) (by rw [hpv2_0, hpv2_1]; omega) (by rw [hpv2_0]; omega) hfit1
                    have hb1 : encBit s[q1 20]? = matGet z' n0 (pu 16 - p vPS) (pv1 17) := by
                      rw [hq1_20, hpv2_14, hpv2_16, hpv2_vPS, hpv2_1, hpv2_0, hpv2_17]; simp; exact hgetZ _ hu_lt _ hv1_lt
                    by_cases hm1 : matGet z' n0 (pu 16 - p vPS) (pv1 17) = true
                    · have hc2 : encBit s[q1 20]? = true := by rw [hb1, hm1]
                      have hfit2 : q1 14 + (q1 16 - q1 vPS) * (q1 1 - q1 0) + (q1 18 - q1 0) ≤ s.length := by
                        rw [hq1O 14 (by decide), hq1O 16 (by decide), hq1O vPS (by omega), hq1O 1 (by decide), hq1O 0 (by decide), hq1O 18 (by decide),
                            hpv2_14, hpv2_16, hpv2_vPS, hpv2_1, hpv2_0]; simp; exact (hfitZ _ hu_lt _ hv2_lt).le
                      obtain ⟨t2, ht2, q2, hq2L, hq2O, hq2_20, hEx2⟩ := execs_seek20 s
                        (by decide) (by omega) (by decide) (by decide) (by decide) (by decide)
                        () q1 hq1L (by rw [hq1O 16 (by decide), hq1O vPS (by omega), hpv2_16, hpv2_vPS]; omega)
                        (by rw [hq1O 0 (by decide), hq1O 1 (by decide), hpv2_0, hpv2_1]; omega)
                        (by rw [hq1O 0 (by decide), hpv2_0]; omega) hfit2
                      have hb2 : encBit s[q2 20]? = matGet z' n0 (pu 16 - p vPS) (pv2 18) := by
                        rw [hq2_20, hq1O 14 (by decide), hq1O 16 (by decide), hq1O vPS (by omega), hq1O 1 (by decide), hq1O 0 (by decide), hq1O 18 (by decide),
                            hpv2_14, hpv2_16, hpv2_vPS, hpv2_1, hpv2_0]; simp; exact hgetZ _ hu_lt _ hv2_lt
                      by_cases hm2 : matGet z' n0 (pu 16 - p vPS) (pv2 18) = true
                      · have hnotP : ¬ (matGet z' n0 (pu 16 - p vPS) (pv1 17) = true → matGet z' n0 (pu 16 - p vPS) (pv2 18) = true → pv1 17 = pv2 18) :=
                          fun h => heq1718 (by rw [hpv2_17]; exact h hm1 hm2)
                        rw [if_neg hnotP]
                        have hc3 : encBit s[q2 20]? = true := by rw [hb2, hm2]
                        exact ⟨_, by have : 1 ≤ (s.length + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega); omega, q2,
                          (PMStmt.execs_ite_false (cond := fun _ _ _ sames => sames 17 18) hc1).2.2 q2
                            (PMStmt.execs_seq_reject_right hEx1
                              ((PMStmt.execs_ite_true (cond := fun _ syms _ _ => encBit (syms 20)) hc2).2.2 q2
                                (PMStmt.execs_seq_reject_right hEx2
                                  ((PMStmt.execs_ite_true (cond := fun _ syms _ _ => encBit (syms 20)) hc3).2.2 q2 (PMStmt.execs_reject s () q2)))))⟩
                      · have hP : matGet z' n0 (pu 16 - p vPS) (pv1 17) = true → matGet z' n0 (pu 16 - p vPS) (pv2 18) = true → pv1 17 = pv2 18 :=
                          fun _ h => (hm2 h).elim
                        rw [if_pos hP]
                        have hc3 : encBit s[q2 20]? = false := by rw [hb2]; exact Bool.eq_false_iff.mpr hm2
                        exact ⟨_, by have : 1 ≤ (s.length + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega); omega, q2, hq2L, fun j hj => by rw [hq2O j (by omega), hq1O j (by omega)],
                               by rw [hq2O 18 (by decide), hq1O 18 (by decide)],
                          (PMStmt.execs_ite_false (cond := fun _ _ _ sames => sames 17 18) hc1).1 () q2
                            (PMStmt.execs_seq_done hEx1
                              ((PMStmt.execs_ite_true (cond := fun _ syms _ _ => encBit (syms 20)) hc2).1 () q2
                                (PMStmt.execs_seq_done hEx2
                                  ((PMStmt.execs_ite_false (cond := fun _ syms _ _ => encBit (syms 20)) hc3).1 () q2 (PMStmt.execs_noop s () q2)))))⟩
                    · have hP : matGet z' n0 (pu 16 - p vPS) (pv1 17) = true → matGet z' n0 (pu 16 - p vPS) (pv2 18) = true → pv1 17 = pv2 18 :=
                        fun h => (hm1 h).elim
                      rw [if_pos hP]
                      have hc2 : encBit s[q1 20]? = false := by rw [hb1]; exact Bool.eq_false_iff.mpr hm1
                      exact ⟨_, by have : 1 ≤ (s.length + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega); omega, q1, hq1L, fun j hj => hq1O j (by omega), hq1O 18 (by decide),
                        (PMStmt.execs_ite_false (cond := fun _ _ _ sames => sames 17 18) hc1).1 () q1
                          (PMStmt.execs_seq_done hEx1 ((PMStmt.execs_ite_false (cond := fun _ syms _ _ => encBit (syms 20)) hc2).1 () q1 (PMStmt.execs_noop s () q1)))⟩)
              have hiff_inn : (∀ v₂, pv1 0 ≤ v₂ → v₂ < pv1 1 →
                  matGet z' n0 (pu 16 - p vPS) (pv1 17) = true → matGet z' n0 (pu 16 - p vPS) v₂ = true → pv1 17 = v₂) ↔
                  (∀ v₂ < n0, matGet z' n0 (pu 16 - p vPS) (pv1 17) = true → matGet z' n0 (pu 16 - p vPS) v₂ = true → pv1 17 = v₂) := by
                rw [hpv1K 0 (by decide), hpv1K 1 (by decide), hpuK 0 (by decide), hpuK 1 (by decide), hp0, hp1]
                exact ⟨fun h v₂ hv₂ => h v₂ (Nat.zero_le _) hv₂, fun h v₂ _ hv₂ => h v₂ hv₂⟩
              have htb_inn : 4 * s.length + 3 + (pv1 1 - pv1 0) * (40 * (s.length + 1) ^ 2 + 3) ≤ 100 * (s.length + 1) ^ 3 := by
                have : pv1 1 - pv1 0 ≤ s.length := by have := hpv1L 1; omega
                exact mul_poly2_le this (by decide)
              by_cases hP : ∀ v₂ < n0, matGet z' n0 (pu 16 - p vPS) (pv1 17) = true → matGet z' n0 (pu 16 - p vPS) v₂ = true → pv1 17 = v₂
              · rw [if_pos hP]; rw [if_pos (hiff_inn.mpr hP)] at hinn
                obtain ⟨t, ht, p', hp'L, hp'K, _, hex⟩ := hinn
                exact ⟨t, by omega, p', hp'L, fun j hj => hp'K j (by omega), hp'K 17 (by decide), hex⟩
              · rw [if_neg hP]; rw [if_neg (fun h => hP (hiff_inn.mp h))] at hinn
                obtain ⟨t, ht, pout, hex⟩ := hinn
                exact ⟨t, by omega, pout, hex⟩)
          have hiff_mid : (∀ v₁, pu 0 ≤ v₁ → v₁ < pu 1 →
              ∀ v₂ < n0, matGet z' n0 (pu 16 - p vPS) v₁ = true → matGet z' n0 (pu 16 - p vPS) v₂ = true → v₁ = v₂) ↔
              (∀ v₁ < n0, ∀ v₂ < n0, matGet z' n0 (pu 16 - p vPS) v₁ = true → matGet z' n0 (pu 16 - p vPS) v₂ = true → v₁ = v₂) := by
            rw [hpuK 0 (by decide), hpuK 1 (by decide), hp0, hp1]
            exact ⟨fun h v₁ hv₁ => h v₁ (Nat.zero_le _) hv₁, fun h v₁ _ hv₁ => h v₁ hv₁⟩
          have htb_mid : 4 * s.length + 3 + (pu 1 - pu 0) * (100 * (s.length + 1) ^ 3 + 3) ≤ 300 * (s.length + 1) ^ 4 := by
            have : pu 1 - pu 0 ≤ s.length := by have := hpuL 1; omega
            have h1 : s.length + 1 ≤ (s.length + 1) ^ 4 := Nat.le_self_pow (by omega) _
            have h3 := poly_mono_pow s.length 3 4 (by omega)
            have hmul : (pu 1 - pu 0) * (100 * (s.length + 1) ^ 3 + 3) ≤ (s.length + 1) * (103 * (s.length + 1) ^ 3) := by
              apply Nat.mul_le_mul (by omega); have : 1 ≤ (s.length + 1) ^ 3 := Nat.one_le_pow 3 _ (by omega); omega
            have heq : (s.length + 1) * (103 * (s.length + 1) ^ 3) = 103 * (s.length + 1) ^ 4 := by ring
            omega
          by_cases hP : ∀ v₁ < n0, ∀ v₂ < n0, matGet z' n0 (pu 16 - p vPS) v₁ = true → matGet z' n0 (pu 16 - p vPS) v₂ = true → v₁ = v₂
          · rw [if_pos hP]; rw [if_pos (hiff_mid.mpr hP)] at hmid
            obtain ⟨t, ht, p', hp'L, hp'K, _, hex⟩ := hmid
            exact ⟨t, by omega, p', hp'L, fun j hj => hp'K j (by omega), hp'K 16 (by decide), hex⟩
          · rw [if_neg hP]; rw [if_neg (fun h => hP (hiff_mid.mp h))] at hmid
            obtain ⟨t, ht, pout, hex⟩ := hmid
            exact ⟨t, by omega, pout, hex⟩)
      have hiff_out : (∀ uVal, p vPS ≤ uVal → uVal < p vPE →
          ∀ v₁ < n0, ∀ v₂ < n0, matGet z' n0 (uVal - p vPS) v₁ = true → matGet z' n0 (uVal - p vPS) v₂ = true → v₁ = v₂) ↔
          (∀ u < np, ∀ v₁ < n0, ∀ v₂ < n0, matGet z' n0 u v₁ = true → matGet z' n0 u v₂ = true → v₁ = v₂) := by
        constructor
        · intro h u hu; simpa [Nat.add_sub_cancel_left] using h (p vPS + u) (by omega) (by omega)
        · intro h uVal h1 h2; exact h (uVal - p vPS) (by omega)
      have htb_out : 4 * s.length + 3 + (p vPE - p vPS) * (300 * (s.length + 1) ^ 4 + 3) ≤ 1000 * (s.length + 1) ^ 5 := by
        have : p vPE - p vPS ≤ s.length := by have := hpL vPE; omega
        have h1 : s.length + 1 ≤ (s.length + 1) ^ 5 := Nat.le_self_pow (by omega) _
        have h4 := poly_mono_pow s.length 4 5 (by omega)
        have hmul : (p vPE - p vPS) * (300 * (s.length + 1) ^ 4 + 3) ≤ (s.length + 1) * (303 * (s.length + 1) ^ 4) := by
          apply Nat.mul_le_mul (by omega); have : 1 ≤ (s.length + 1) ^ 4 := Nat.one_le_pow 4 _ (by omega); omega
        have heq : (s.length + 1) * (303 * (s.length + 1) ^ 4) = 303 * (s.length + 1) ^ 5 := by ring
        omega
      by_cases hP : ∀ u < np, ∀ v₁ < n0, ∀ v₂ < n0, matGet z' n0 u v₁ = true → matGet z' n0 u v₂ = true → v₁ = v₂
      · rw [if_pos hP]; rw [if_pos (hiff_out.mpr hP)] at hout
        obtain ⟨t, ht, p', _, _, _, hex⟩ := hout
        exact ⟨t, by omega, p', hex⟩
      · rw [if_neg hP]; rw [if_neg (fun h => hP (hiff_out.mp h))] at hout
        obtain ⟨t, ht, pout, hex⟩ := hout
        exact ⟨t, by omega, pout, hex⟩) s
  exact ⟨haltsWithin_mono _ s (Nat.mul_le_mul_right _ (by omega)) hmain.1, hmain.2⟩

/-! ### 8b. `M_zRowExists` -/

def stmtExistsRowBit (vPS : Fin 24) : PMStmt EncSym 24 Bool :=
  .seq (.setReg (fun _ _ _ _ => false))
    (.seq (PMStmt.copyHead 0 17)
      (.seq
        (.whileLoop (fun _ _ _ sames => !sames 17 1)
          (.seq (PMStmt.seekMatPos 20 14 vPS 16 0 1 17 22 23)
            (.seq (.ite (fun _ syms _ _ => encBit (syms 20)) (.setReg (fun _ _ _ _ => true)) .noop)
              (.move 17 .right))))
        (.ite (fun r _ _ _ => r) (.setReg (fun _ _ _ _ => false)) .reject)))

def stmtZRowExistsBody (vPS vPE : Fin 24) : PMStmt EncSym 24 Bool :=
  stmtForRange vPS vPE 16 (stmtExistsRowBit vPS)

def M_zRowExists (isRed col : Bool) : PointerMachine EncSym 24 :=
  let vPS : Fin 24 := if isRed then 4 else 8
  let vPE : Fin 24 := if isRed then 5 else 9
  (PMStmt.seq stmtFindBounds (.seq (stmtZHeader vPS vPE col) (.seq (stmtZRowExistsBody vPS vPE) .accept))).toPM false

set_option maxHeartbeats 800000 in
theorem M_zRowExists_spec (isRed col : Bool) (s : List EncSym) :
    (M_zRowExists isRed col).HaltsWithin (1200 * (s.length + 1) ^ 4) s ∧
    ((M_zRowExists isRed col).Accepts s ↔
      ∃ w y z' n0 m0 n1 m1 n2 m2,
        FormatDecomp s w y (col :: z') ∧ TripleSyntaxDecomp w n0 m0 n1 m1 n2 m2 ∧
        z'.length = (if isRed then n1 else n2) * n0 ∧
        (∀ u < (if isRed then n1 else n2), ∃ v < n0, matGet z' n0 u v = true)) := by
  have hmain := execs_zCheckMachine (R := Bool) isRed col false
    (stmtZRowExistsBody (if isRed then 4 else 8) (if isRed then 5 else 9)) 1000 4 (by omega)
    (fun n0 _ np _ _ z' => ∀ u < np, ∃ v < n0, matGet z' n0 u v = true)
    (by
      intro s pos p w y z' n0 m0 n1 m1 n2 m2 hB hzlen hpL hpO hp14
      set vPS : Fin 24 := if isRed then 4 else 8
      set vPE : Fin 24 := if isRed then 5 else 9
      set np := if isRed then n1 else n2
      have hvPS_lt : vPS.val < 14 := by cases isRed <;> decide
      have hvPE_lt : vPE.val < 14 := by cases isRed <;> decide
      have hvPS_eq : p vPS = pos vPS := hpO vPS (by omega) (fin_ne_of_lt' hvPS_lt)
      have hvPE_eq : p vPE = pos vPE := hpO vPE (by omega) (fin_ne_of_lt' hvPE_lt)
      have hp0 : p 0 = 0 := by rw [hpO 0 (by decide) (by decide), hB.2.2.1]
      have hp1 : p 1 = n0 := by rw [hpO 1 (by decide) (by decide), hB.2.2.2.1]
      have hnp_eq : p vPE - p vPS = np := by
        rw [hvPE_eq, hvPS_eq]
        rcases hB with ⟨_, _, _, _, _, _, _, h5, _, _, _, h9, _⟩
        cases isRed <;> simp [vPS, vPE, np] <;> omega
      have hvSE : p vPS ≤ p vPE := by
        rw [hvPE_eq, hvPS_eq]
        rcases hB with ⟨_, _, _, _, _, _, _, h5, _, _, _, h9, _⟩
        cases isRed <;> simp [vPS, vPE] <;> omega
      have hfitZ : ∀ u < np, ∀ v < n0, p 14 + u * n0 + v < s.length := by
        intro u hu v hv
        have h15 : pos 15 = pos 14 + (col :: z').length := fb_pos_15_z hB
        have h15L : pos 15 = s.length := fb_pos_15_len hB
        have : u * n0 + v < z'.length := by rw [hzlen]; exact mul_add_lt_rect hu hv
        simp at h15; omega
      have hgetZ : ∀ u < np, ∀ v < n0, encBit s[p 14 + u * n0 + v]? = matGet z' n0 u v := by
        intro u hu v hv
        have hi : u * n0 + v < z'.length := by rw [hzlen]; exact mul_add_lt_rect hu hv
        have hg := fullBounds_get_zTail hB hp14 (u * n0 + v) hi
        rw [← Nat.add_assoc] at hg; exact hg
      have hout := execs_forRange s (iS := vPS) (iE := vPE) (idx := 16)
        (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega))
        (fun j => j.val < 16) (by omega) (by omega) (by decide)
        (stmtExistsRowBit vPS) false p hpL hvSE (300 * (s.length + 1) ^ 3)
        (fun uVal => ∃ v < n0, matGet z' n0 (uVal - p vPS) v = true)
        (by
          intro pu hpuL hpuK hu1 hu2
          have hu_lt : pu 16 - p vPS < np := by omega
          have hset0 := PMStmt.execs_setReg (R := Bool) s (fun _ _ _ _ => false) false pu
          have hcp := PMStmt.execs_copyHead (R := Bool) s (src := (0 : Fin 24)) (dst := (17 : Fin 24)) (by decide) false pu (hpuL 0)
          set p0 := Function.update pu 17 (pu 0)
          have hp0_17 : p0 17 = 0 := by simp [p0, hpuK 0 (by decide), hp0]
          have hp0_K : ∀ j : Fin 24, j.val < 17 → p0 j = pu j := fun j hj => by simp [p0, fin_ne_of_lt' (show j.val < (17 : Fin 24).val by omega)]
          have hp0_L : ∀ j, p0 j ≤ s.length := fun j => by
            by_cases hj : j = 17
            · subst hj; rw [hp0_17]; exact Nat.zero_le _
            · simp [p0, hj, hpuL j]
          have hloop : ∀ (d : ℕ) (r : Bool) (q : Fin 24 → ℕ),
              n0 - q 17 = d → q 17 ≤ n0 →
              (∀ j, q j ≤ s.length) → (∀ j : Fin 24, j.val < 17 → q j = pu j) →
              ∃ t ≤ d * (15 * (s.length + 1) ^ 2 + 10) + 1, ∃ q',
                (∀ j, q' j ≤ s.length) ∧ (∀ j : Fin 24, j.val < 17 → q' j = pu j) ∧
                PMStmt.Execs
                  (.whileLoop (fun _ _ _ sames => !sames 17 1)
                    (.seq (PMStmt.seekMatPos 20 14 vPS 16 0 1 17 22 23)
                      (.seq (.ite (fun _ syms _ _ => encBit (syms 20)) (.setReg (fun _ _ _ _ => true)) .noop)
                        (.move 17 .right))))
                  s r q t (.done (r || decide (∃ v, q 17 ≤ v ∧ v < n0 ∧ matGet z' n0 (pu 16 - p vPS) v = true)) q') := by
            intro d
            induction d with
            | zero =>
                intro r q hd hq17 hqL hqK
                have heq : q 17 = q 1 := by rw [hqK 1 (by decide), hpuK 1 (by decide), hp1]; omega
                have hcond : (!decide (q 17 = q 1)) = false := by simp [heq]
                have hno : ¬ ∃ v, q 17 ≤ v ∧ v < n0 ∧ matGet z' n0 (pu 16 - p vPS) v = true := by rintro ⟨v, h1, h2, _⟩; omega
                refine ⟨1, by omega, q, hqL, hqK, ?_⟩
                simpa [hno] using PMStmt.execs_while_false (R := Bool)
                  (body := .seq (PMStmt.seekMatPos 20 14 vPS 16 0 1 17 22 23)
                    (.seq (.ite (fun _ syms _ _ => encBit (syms 20)) (.setReg (fun _ _ _ _ => true)) .noop)
                      (.move 17 .right))) hcond
            | succ d ih =>
                intro r q hd hq17 hqL hqK
                have hv_lt : q 17 < n0 := by omega
                have hq0 : q 0 = 0 := by rw [hqK 0 (by decide), hpuK 0 (by decide), hp0]
                have hq1 : q 1 = n0 := by rw [hqK 1 (by decide), hpuK 1 (by decide), hp1]
                have hq14 : q 14 = p 14 := by rw [hqK 14 (by decide), hpuK 14 (by decide)]
                have hqvPS : q vPS = p vPS := by rw [hqK vPS (by omega), hpuK vPS (by omega)]
                have hq16 : q 16 = pu 16 := hqK 16 (by decide)
                have hcond : (!decide (q 17 = q 1)) = true := by simp [hq1, Nat.ne_of_lt hv_lt]
                have hfit : q 14 + (q 16 - q vPS) * (q 1 - q 0) + (q 17 - q 0) ≤ s.length := by
                  rw [hq14, hq16, hqvPS, hq1, hq0]; simp; exact (hfitZ _ hu_lt _ hv_lt).le
                obtain ⟨ts, hts, q1, hq1L, hq1O, hq1_20, hExS⟩ := execs_seek20 s
                  (by decide) (by omega) (by decide) (by decide) (by decide) (by decide)
                  r q hqL (by rw [hq16, hqvPS]; omega) (by rw [hq0, hq1]; omega) (by rw [hq0]; omega) hfit
                have hbit : encBit s[q1 20]? = matGet z' n0 (pu 16 - p vPS) (q 17) := by
                  rw [hq1_20, hq14, hq16, hqvPS, hq1, hq0]; simp; exact hgetZ _ hu_lt _ hv_lt
                let r1 : Bool := if matGet z' n0 (pu 16 - p vPS) (q 17) = true then true else r
                have hExIf : PMStmt.Execs
                    (.ite (fun _ syms _ _ => encBit (syms 20)) (.setReg (fun _ _ _ _ => true)) .noop)
                    s r q1 2 (.done r1 q1) := by
                  by_cases hbm : matGet z' n0 (pu 16 - p vPS) (q 17) = true
                  · simp only [r1, hbm, ↓reduceIte]
                    exact (PMStmt.execs_ite_true (cond := fun _ syms _ _ => encBit (syms 20)) (by rw [hbit, hbm])).1 true q1 (PMStmt.execs_setReg s (fun _ _ _ _ => true) r q1)
                  · simp only [r1, hbm, ↓reduceIte]
                    exact (PMStmt.execs_ite_false (cond := fun _ syms _ _ => encBit (syms 20)) (by rw [hbit]; exact Bool.eq_false_iff.mpr hbm)).1 r q1 (PMStmt.execs_noop s r q1)
                have hmv := PMStmt.execs_move (R := Bool) s 17 .right r1 q1
                set q2 := Function.update q1 17 (Dir.right.apply s.length (q1 17))
                have hq1_17 : q1 17 = q 17 := hq1O 17 (by decide)
                have hq2_17 : q2 17 = q 17 + 1 := by
                  have : q 17 < s.length := by have := hqL 1; omega
                  simp [q2, Dir.apply, hq1_17, this]
                have hq2L : ∀ j, q2 j ≤ s.length := fun j => by
                  by_cases hj : j = 17
                  · subst hj; have := hqL 1; omega
                  · simp [q2, hj, hq1L j]
                have hq2K : ∀ j : Fin 24, j.val < 17 → q2 j = pu j := fun j hj => by
                  rw [show q2 j = q1 j by simp [q2, fin_ne_of_lt' (show j.val < (17 : Fin 24).val by omega)], hq1O j (by omega), hqK j hj]
                have hstep := PMStmt.execs_seq_done hExS (PMStmt.execs_seq_done hExIf hmv)
                obtain ⟨tR, htR, q', hq'L, hq'K, hExR⟩ := ih r1 q2 (by omega) (by omega) hq2L hq2K
                have htot := PMStmt.execs_while_step hcond hstep hExR (fun m => PMStmt.runCfg_done _ s m _ _)
                have hbool : (r1 || decide (∃ v, q2 17 ≤ v ∧ v < n0 ∧ matGet z' n0 (pu 16 - p vPS) v = true)) =
                    (r || decide (∃ v, q 17 ≤ v ∧ v < n0 ∧ matGet z' n0 (pu 16 - p vPS) v = true)) := by
                  apply Bool.eq_iff_iff.mpr
                  simp only [Bool.or_eq_true, decide_eq_true_eq, r1, hq2_17]
                  by_cases hbm : matGet z' n0 (pu 16 - p vPS) (q 17) = true
                  · simp only [hbm, ↓reduceIte, true_or, true_iff]
                    exact Or.inr ⟨q 17, le_refl _, hv_lt, hbm⟩
                  · simp only [hbm, ↓reduceIte]
                    constructor
                    · rintro (hr | ⟨v, h1, h2, h3⟩)
                      · exact Or.inl hr
                      · exact Or.inr ⟨v, by omega, h2, h3⟩
                    · rintro (hr | ⟨v, h1, h2, h3⟩)
                      · exact Or.inl hr
                      · by_cases hvq : v = q 17
                        · subst hvq; exact (hbm h3).elim
                        · exact Or.inr ⟨v, by omega, h2, h3⟩
                rw [hbool] at htot
                have htb : 1 + (ts + (2 + 1)) + tR ≤ (d + 1) * (15 * (s.length + 1) ^ 2 + 10) + 1 := by
                  have : (d + 1) * (15 * (s.length + 1) ^ 2 + 10) + 1 = d * (15 * (s.length + 1) ^ 2 + 10) + 1 + (15 * (s.length + 1) ^ 2 + 10) := by ring
                  omega
                exact ⟨_, htb, q', hq'L, hq'K, htot⟩
          obtain ⟨tL, htL, q', hq'L, hq'K, hExL⟩ := hloop n0 false p0 (by omega) (by omega) hp0_L hp0_K
          have hpre := PMStmt.execs_seq_done hset0 (PMStmt.execs_seq_done hcp hExL)
          have hcp_le : 2 * pu 17 + 2 * pu 0 + 2 ≤ 4 * s.length + 3 := by
            have := hpuL 17; have := hpuL 0; omega
          have htb : 1 + ((2 * pu 17 + 2 * pu 0 + 2) + (tL + 2)) ≤ 300 * (s.length + 1) ^ 3 := by
            have hn0L : n0 ≤ s.length := by have := hpL 1; omega
            have h1 : s.length + 1 ≤ (s.length + 1) ^ 3 := Nat.le_self_pow (by omega) _
            have h2 := poly_mono_pow s.length 2 3 (by omega)
            have hmul : n0 * (15 * (s.length + 1) ^ 2 + 10) ≤ (s.length + 1) * (25 * (s.length + 1) ^ 2) := by
              apply Nat.mul_le_mul (by omega); have : 1 ≤ (s.length + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega); omega
            have heq : (s.length + 1) * (25 * (s.length + 1) ^ 2) = 25 * (s.length + 1) ^ 3 := by ring
            omega
          have hdec_iff : (∃ v, p0 17 ≤ v ∧ v < n0 ∧ matGet z' n0 (pu 16 - p vPS) v = true) ↔
              (∃ v < n0, matGet z' n0 (pu 16 - p vPS) v = true) := by
            rw [hp0_17]; exact ⟨fun ⟨v, _, h1, h2⟩ => ⟨v, h1, h2⟩, fun ⟨v, h1, h2⟩ => ⟨v, Nat.zero_le _, h1, h2⟩⟩
          by_cases hEx : ∃ v < n0, matGet z' n0 (pu 16 - p vPS) v = true
          · rw [if_pos hEx]
            have hrb : (false || decide (∃ v, p0 17 ≤ v ∧ v < n0 ∧ matGet z' n0 (pu 16 - p vPS) v = true)) = true := by
              simp [hdec_iff.mpr hEx]
            rw [hrb] at hExL
            exact ⟨_, htb, q', hq'L, fun j hj => hq'K j (by omega), hq'K 16 (by decide),
              PMStmt.execs_seq_done hset0 (PMStmt.execs_seq_done hcp
                (PMStmt.execs_seq_done hExL
                  ((PMStmt.execs_ite_true (cond := fun r _ _ _ => r) (rfl : true = true)).1 false q'
                    (PMStmt.execs_setReg s (fun _ _ _ _ => false) true q'))))⟩
          · rw [if_neg hEx]
            have hrb : (false || decide (∃ v, p0 17 ≤ v ∧ v < n0 ∧ matGet z' n0 (pu 16 - p vPS) v = true)) = false := by
              simp [hdec_iff, hEx]
            rw [hrb] at hExL
            exact ⟨_, htb, q',
              PMStmt.execs_seq_reject_right hset0 (PMStmt.execs_seq_reject_right hcp
                (PMStmt.execs_seq_reject_right hExL
                  ((PMStmt.execs_ite_false (cond := fun r _ _ _ => r) (rfl : false = false)).2.2 q'
                    (PMStmt.execs_reject s false q'))))⟩)
      have hiff_out : (∀ uVal, p vPS ≤ uVal → uVal < p vPE → ∃ v < n0, matGet z' n0 (uVal - p vPS) v = true) ↔
          (∀ u < np, ∃ v < n0, matGet z' n0 u v = true) := by
        constructor
        · intro h u hu; simpa [Nat.add_sub_cancel_left] using h (p vPS + u) (by omega) (by omega)
        · intro h uVal h1 h2; exact h (uVal - p vPS) (by omega)
      have htb_out : 4 * s.length + 3 + (p vPE - p vPS) * (300 * (s.length + 1) ^ 3 + 3) ≤ 1000 * (s.length + 1) ^ 4 := by
        have : p vPE - p vPS ≤ s.length := by have := hpL vPE; omega
        have h1 : s.length + 1 ≤ (s.length + 1) ^ 4 := Nat.le_self_pow (by omega) _
        have h3 := poly_mono_pow s.length 3 4 (by omega)
        have hmul : (p vPE - p vPS) * (300 * (s.length + 1) ^ 3 + 3) ≤ (s.length + 1) * (303 * (s.length + 1) ^ 3) := by
          apply Nat.mul_le_mul (by omega); have : 1 ≤ (s.length + 1) ^ 3 := Nat.one_le_pow 3 _ (by omega); omega
        have heq : (s.length + 1) * (303 * (s.length + 1) ^ 3) = 303 * (s.length + 1) ^ 4 := by ring
        omega
      by_cases hP : ∀ u < np, ∃ v < n0, matGet z' n0 u v = true
      · rw [if_pos hP]; rw [if_pos (hiff_out.mpr hP)] at hout
        obtain ⟨t, ht, p', _, _, _, hex⟩ := hout
        exact ⟨t, by omega, p', hex⟩
      · rw [if_neg hP]; rw [if_neg (fun h => hP (hiff_out.mp h))] at hout
        obtain ⟨t, ht, pout, hex⟩ := hout
        exact ⟨t, by omega, pout, hex⟩) s
  exact ⟨haltsWithin_mono _ s (Nat.mul_le_mul_right _ (by omega)) hmain.1, hmain.2⟩

/-! ### 8c. `M_zColInj` -/

def stmtZColInjBody (vPS vPE : Fin 24) : PMStmt EncSym 24 Unit :=
  stmtForRange 0 1 16
    (stmtForRange vPS vPE 17
      (stmtForRange vPS vPE 18
        (.ite (fun _ _ _ sames => sames 17 18) .noop
          (.seq (PMStmt.seekMatPos 20 14 vPS 17 0 1 16 22 23)
            (.ite (fun _ syms _ _ => encBit (syms 20))
              (.seq (PMStmt.seekMatPos 20 14 vPS 18 0 1 16 22 23)
                (.ite (fun _ syms _ _ => encBit (syms 20)) .reject .noop))
              .noop)))))

def M_zColInj (isRed col : Bool) : PointerMachine EncSym 24 :=
  let vPS : Fin 24 := if isRed then 4 else 8
  let vPE : Fin 24 := if isRed then 5 else 9
  (PMStmt.seq stmtFindBounds (.seq (stmtZHeader vPS vPE col) (.seq (stmtZColInjBody vPS vPE) .accept))).toPM ()

set_option maxHeartbeats 800000 in
theorem M_zColInj_spec (isRed col : Bool) (s : List EncSym) :
    (M_zColInj isRed col).HaltsWithin (1200 * (s.length + 1) ^ 5) s ∧
    ((M_zColInj isRed col).Accepts s ↔
      ∃ w y z' n0 m0 n1 m1 n2 m2,
        FormatDecomp s w y (col :: z') ∧ TripleSyntaxDecomp w n0 m0 n1 m1 n2 m2 ∧
        z'.length = (if isRed then n1 else n2) * n0 ∧
        (∀ v < n0, ∀ u₁ < (if isRed then n1 else n2), ∀ u₂ < (if isRed then n1 else n2),
          matGet z' n0 u₁ v = true → matGet z' n0 u₂ v = true → u₁ = u₂)) := by
  have hmain := execs_zCheckMachine (R := Unit) isRed col ()
    (stmtZColInjBody (if isRed then 4 else 8) (if isRed then 5 else 9)) 1000 5 (by omega)
    (fun n0 _ np _ _ z' => ∀ v < n0, ∀ u₁ < np, ∀ u₂ < np, matGet z' n0 u₁ v = true → matGet z' n0 u₂ v = true → u₁ = u₂)
    (by
      intro s pos p w y z' n0 m0 n1 m1 n2 m2 hB hzlen hpL hpO hp14
      set vPS : Fin 24 := if isRed then 4 else 8
      set vPE : Fin 24 := if isRed then 5 else 9
      set np := if isRed then n1 else n2
      have hvPS_lt : vPS.val < 14 := by cases isRed <;> decide
      have hvPE_lt : vPE.val < 14 := by cases isRed <;> decide
      have hvPS_eq : p vPS = pos vPS := hpO vPS (by omega) (fin_ne_of_lt' hvPS_lt)
      have hvPE_eq : p vPE = pos vPE := hpO vPE (by omega) (fin_ne_of_lt' hvPE_lt)
      have hp0 : p 0 = 0 := by rw [hpO 0 (by decide) (by decide), hB.2.2.1]
      have hp1 : p 1 = n0 := by rw [hpO 1 (by decide) (by decide), hB.2.2.2.1]
      have hnp_eq : p vPE - p vPS = np := by
        rw [hvPE_eq, hvPS_eq]
        rcases hB with ⟨_, _, _, _, _, _, _, h5, _, _, _, h9, _⟩
        cases isRed <;> simp [vPS, vPE, np] <;> omega
      have hvSE : p vPS ≤ p vPE := by
        rw [hvPE_eq, hvPS_eq]
        rcases hB with ⟨_, _, _, _, _, _, _, h5, _, _, _, h9, _⟩
        cases isRed <;> simp [vPS, vPE] <;> omega
      have hfitZ : ∀ u < np, ∀ v < n0, p 14 + u * n0 + v < s.length := by
        intro u hu v hv
        have h15 : pos 15 = pos 14 + (col :: z').length := fb_pos_15_z hB
        have h15L : pos 15 = s.length := fb_pos_15_len hB
        have : u * n0 + v < z'.length := by rw [hzlen]; exact mul_add_lt_rect hu hv
        simp at h15; omega
      have hgetZ : ∀ u < np, ∀ v < n0, encBit s[p 14 + u * n0 + v]? = matGet z' n0 u v := by
        intro u hu v hv
        have hi : u * n0 + v < z'.length := by rw [hzlen]; exact mul_add_lt_rect hu hv
        have hg := fullBounds_get_zTail hB hp14 (u * n0 + v) hi
        rw [← Nat.add_assoc] at hg; exact hg
      have hout := execs_forRange s (iS := 0) (iE := 1) (idx := 16)
        (by decide) (by decide)
        (fun j => j.val < 16) (by decide) (by decide) (by decide)
        (stmtForRange vPS vPE 17 (stmtForRange vPS vPE 18
          (.ite (fun _ _ _ sames => sames 17 18) .noop
            (.seq (PMStmt.seekMatPos 20 14 vPS 17 0 1 16 22 23)
              (.ite (fun _ syms _ _ => encBit (syms 20))
                (.seq (PMStmt.seekMatPos 20 14 vPS 18 0 1 16 22 23)
                  (.ite (fun _ syms _ _ => encBit (syms 20)) .reject .noop))
                .noop)))))
        () p hpL (by omega) (300 * (s.length + 1) ^ 4)
        (fun v => ∀ u₁ < np, ∀ u₂ < np, matGet z' n0 u₁ v = true → matGet z' n0 u₂ v = true → u₁ = u₂)
        (by
          intro pv hpvL hpvK hv1 hv2
          have hv_lt : pv 16 < n0 := by omega
          have hmid := execs_forRange s (iS := vPS) (iE := vPE) (idx := 17)
            (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega))
            (fun j => j.val < 17) (by omega) (by omega) (by decide)
            (stmtForRange vPS vPE 18
              (.ite (fun _ _ _ sames => sames 17 18) .noop
                (.seq (PMStmt.seekMatPos 20 14 vPS 17 0 1 16 22 23)
                  (.ite (fun _ syms _ _ => encBit (syms 20))
                    (.seq (PMStmt.seekMatPos 20 14 vPS 18 0 1 16 22 23)
                      (.ite (fun _ syms _ _ => encBit (syms 20)) .reject .noop))
                    .noop))))
            () pv hpvL (by rw [hpvK vPS (by omega), hpvK vPE (by omega)]; exact hvSE)
            (100 * (s.length + 1) ^ 3)
            (fun u1Val => ∀ u₂ < np, matGet z' n0 (u1Val - p vPS) (pv 16) = true → matGet z' n0 u₂ (pv 16) = true → u1Val - p vPS = u₂)
            (by
              intro pu1 hpu1L hpu1K hu1a hu1b
              have hu1_lt : pu1 17 - p vPS < np := by
                rw [hpvK vPS (by omega)] at hu1a; rw [hpvK vPE (by omega)] at hu1b; omega
              have hinn := execs_forRange s (iS := vPS) (iE := vPE) (idx := 18)
                (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega))
                (fun j => j.val < 18) (by omega) (by omega) (by decide)
                (.ite (fun _ _ _ sames => sames 17 18) .noop
                  (.seq (PMStmt.seekMatPos 20 14 vPS 17 0 1 16 22 23)
                    (.ite (fun _ syms _ _ => encBit (syms 20))
                      (.seq (PMStmt.seekMatPos 20 14 vPS 18 0 1 16 22 23)
                        (.ite (fun _ syms _ _ => encBit (syms 20)) .reject .noop))
                      .noop)))
                () pu1 hpu1L (by rw [hpu1K vPS (by omega), hpu1K vPE (by omega), hpvK vPS (by omega), hpvK vPE (by omega)]; exact hvSE)
                (40 * (s.length + 1) ^ 2)
                (fun u2Val => matGet z' n0 (pu1 17 - p vPS) (pv 16) = true → matGet z' n0 (u2Val - p vPS) (pv 16) = true → pu1 17 - p vPS = u2Val - p vPS)
                (by
                  intro pu2 hpu2L hpu2K hu2a hu2b
                  have hpu2_0 : pu2 0 = 0 := by rw [hpu2K 0 (by decide), hpu1K 0 (by decide), hpvK 0 (by decide), hp0]
                  have hpu2_1 : pu2 1 = n0 := by rw [hpu2K 1 (by decide), hpu1K 1 (by decide), hpvK 1 (by decide), hp1]
                  have hpu2_14 : pu2 14 = p 14 := by rw [hpu2K 14 (by decide), hpu1K 14 (by decide), hpvK 14 (by decide)]
                  have hpu2_vPS : pu2 vPS = p vPS := by rw [hpu2K vPS (by omega), hpu1K vPS (by omega), hpvK vPS (by omega)]
                  have hpu2_16 : pu2 16 = pv 16 := by rw [hpu2K 16 (by decide), hpu1K 16 (by decide)]
                  have hpu2_17 : pu2 17 = pu1 17 := hpu2K 17 (by decide)
                  have hu2_lt : pu2 18 - p vPS < np := by
                    rw [hpu1K vPS (by omega), hpvK vPS (by omega)] at hu2a
                    rw [hpu1K vPE (by omega), hpvK vPE (by omega)] at hu2b; omega
                  have hu1_ge : p vPS ≤ pu1 17 := by rw [hpvK vPS (by omega)] at hu1a; omega
                  have hu2_ge : p vPS ≤ pu2 18 := by rw [hpu1K vPS (by omega), hpvK vPS (by omega)] at hu2a; omega
                  by_cases heq1718 : pu2 17 = pu2 18
                  · have hP : matGet z' n0 (pu1 17 - p vPS) (pv 16) = true → matGet z' n0 (pu2 18 - p vPS) (pv 16) = true → pu1 17 - p vPS = pu2 18 - p vPS :=
                      fun _ _ => by omega
                    rw [if_pos hP]
                    have hc : decide (pu2 17 = pu2 18) = true := by simp [heq1718]
                    exact ⟨2, by have : 1 ≤ (s.length + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega); omega, pu2, hpu2L, fun _ _ => rfl, rfl,
                      (PMStmt.execs_ite_true (cond := fun _ _ _ sames => sames 17 18) hc).1 () pu2 (PMStmt.execs_noop s () pu2)⟩
                  · have hc1 : decide (pu2 17 = pu2 18) = false := by simp [heq1718]
                    have hfit1 : pu2 14 + (pu2 17 - pu2 vPS) * (pu2 1 - pu2 0) + (pu2 16 - pu2 0) ≤ s.length := by
                      rw [hpu2_14, hpu2_17, hpu2_vPS, hpu2_1, hpu2_0, hpu2_16]; simp; exact (hfitZ _ hu1_lt _ hv_lt).le
                    obtain ⟨t1, ht1, q1, hq1L, hq1O, hq1_20, hEx1⟩ := execs_seek20 s
                      (by decide) (by omega) (by decide) (by decide) (by decide) (by decide)
                      () pu2 hpu2L (by rw [hpu2_17, hpu2_vPS]; omega) (by rw [hpu2_0, hpu2_1]; omega) (by rw [hpu2_0]; omega) hfit1
                    have hb1 : encBit s[q1 20]? = matGet z' n0 (pu1 17 - p vPS) (pv 16) := by
                      rw [hq1_20, hpu2_14, hpu2_17, hpu2_vPS, hpu2_1, hpu2_0, hpu2_16]; simp; exact hgetZ _ hu1_lt _ hv_lt
                    by_cases hm1 : matGet z' n0 (pu1 17 - p vPS) (pv 16) = true
                    · have hc2 : encBit s[q1 20]? = true := by rw [hb1, hm1]
                      have hfit2 : q1 14 + (q1 18 - q1 vPS) * (q1 1 - q1 0) + (q1 16 - q1 0) ≤ s.length := by
                        rw [hq1O 14 (by decide), hq1O 18 (by decide), hq1O vPS (by omega), hq1O 1 (by decide), hq1O 0 (by decide), hq1O 16 (by decide),
                            hpu2_14, hpu2_vPS, hpu2_1, hpu2_0, hpu2_16]; simp; exact (hfitZ _ hu2_lt _ hv_lt).le
                      obtain ⟨t2, ht2, q2, hq2L, hq2O, hq2_20, hEx2⟩ := execs_seek20 s
                        (by decide) (by omega) (by decide) (by decide) (by decide) (by decide)
                        () q1 hq1L (by rw [hq1O 18 (by decide), hq1O vPS (by omega), hpu2_vPS]; omega)
                        (by rw [hq1O 0 (by decide), hq1O 1 (by decide), hpu2_0, hpu2_1]; omega)
                        (by rw [hq1O 0 (by decide), hpu2_0]; omega) hfit2
                      have hb2 : encBit s[q2 20]? = matGet z' n0 (pu2 18 - p vPS) (pv 16) := by
                        rw [hq2_20, hq1O 14 (by decide), hq1O 18 (by decide), hq1O vPS (by omega), hq1O 1 (by decide), hq1O 0 (by decide), hq1O 16 (by decide),
                            hpu2_14, hpu2_vPS, hpu2_1, hpu2_0, hpu2_16]; simp; exact hgetZ _ hu2_lt _ hv_lt
                      by_cases hm2 : matGet z' n0 (pu2 18 - p vPS) (pv 16) = true
                      · have hnotP : ¬ (matGet z' n0 (pu1 17 - p vPS) (pv 16) = true → matGet z' n0 (pu2 18 - p vPS) (pv 16) = true → pu1 17 - p vPS = pu2 18 - p vPS) :=
                          fun h => heq1718 (by have := h hm1 hm2; omega)
                        rw [if_neg hnotP]
                        have hc3 : encBit s[q2 20]? = true := by rw [hb2, hm2]
                        exact ⟨_, by have : 1 ≤ (s.length + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega); omega, q2,
                          (PMStmt.execs_ite_false (cond := fun _ _ _ sames => sames 17 18) hc1).2.2 q2
                            (PMStmt.execs_seq_reject_right hEx1
                              ((PMStmt.execs_ite_true (cond := fun _ syms _ _ => encBit (syms 20)) hc2).2.2 q2
                                (PMStmt.execs_seq_reject_right hEx2
                                  ((PMStmt.execs_ite_true (cond := fun _ syms _ _ => encBit (syms 20)) hc3).2.2 q2 (PMStmt.execs_reject s () q2)))))⟩
                      · have hP : matGet z' n0 (pu1 17 - p vPS) (pv 16) = true → matGet z' n0 (pu2 18 - p vPS) (pv 16) = true → pu1 17 - p vPS = pu2 18 - p vPS :=
                          fun _ h => (hm2 h).elim
                        rw [if_pos hP]
                        have hc3 : encBit s[q2 20]? = false := by rw [hb2]; exact Bool.eq_false_iff.mpr hm2
                        exact ⟨_, by have : 1 ≤ (s.length + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega); omega, q2, hq2L, fun j hj => by rw [hq2O j (by omega), hq1O j (by omega)],
                               by rw [hq2O 18 (by decide), hq1O 18 (by decide)],
                          (PMStmt.execs_ite_false (cond := fun _ _ _ sames => sames 17 18) hc1).1 () q2
                            (PMStmt.execs_seq_done hEx1
                              ((PMStmt.execs_ite_true (cond := fun _ syms _ _ => encBit (syms 20)) hc2).1 () q2
                                (PMStmt.execs_seq_done hEx2
                                  ((PMStmt.execs_ite_false (cond := fun _ syms _ _ => encBit (syms 20)) hc3).1 () q2 (PMStmt.execs_noop s () q2)))))⟩
                    · have hP : matGet z' n0 (pu1 17 - p vPS) (pv 16) = true → matGet z' n0 (pu2 18 - p vPS) (pv 16) = true → pu1 17 - p vPS = pu2 18 - p vPS :=
                        fun h => (hm1 h).elim
                      rw [if_pos hP]
                      have hc2 : encBit s[q1 20]? = false := by rw [hb1]; exact Bool.eq_false_iff.mpr hm1
                      exact ⟨_, by have : 1 ≤ (s.length + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega); omega, q1, hq1L, fun j hj => hq1O j (by omega), hq1O 18 (by decide),
                        (PMStmt.execs_ite_false (cond := fun _ _ _ sames => sames 17 18) hc1).1 () q1
                          (PMStmt.execs_seq_done hEx1 ((PMStmt.execs_ite_false (cond := fun _ syms _ _ => encBit (syms 20)) hc2).1 () q1 (PMStmt.execs_noop s () q1)))⟩)
              have hiff_inn : (∀ u2Val, pu1 vPS ≤ u2Val → u2Val < pu1 vPE →
                  matGet z' n0 (pu1 17 - p vPS) (pv 16) = true → matGet z' n0 (u2Val - p vPS) (pv 16) = true → pu1 17 - p vPS = u2Val - p vPS) ↔
                  (∀ u₂ < np, matGet z' n0 (pu1 17 - p vPS) (pv 16) = true → matGet z' n0 u₂ (pv 16) = true → pu1 17 - p vPS = u₂) := by
                rw [hpu1K vPS (by omega), hpu1K vPE (by omega), hpvK vPS (by omega), hpvK vPE (by omega)]
                constructor
                · intro h u₂ hu₂; simpa [Nat.add_sub_cancel_left] using h (p vPS + u₂) (by omega) (by omega)
                · intro h u2Val h1 h2; exact h (u2Val - p vPS) (by omega)
              have htb_inn : 4 * s.length + 3 + (pu1 vPE - pu1 vPS) * (40 * (s.length + 1) ^ 2 + 3) ≤ 100 * (s.length + 1) ^ 3 := by
                have : pu1 vPE - pu1 vPS ≤ s.length := by have := hpu1L vPE; omega
                exact mul_poly2_le this (by decide)
              by_cases hP : ∀ u₂ < np, matGet z' n0 (pu1 17 - p vPS) (pv 16) = true → matGet z' n0 u₂ (pv 16) = true → pu1 17 - p vPS = u₂
              · rw [if_pos hP]; rw [if_pos (hiff_inn.mpr hP)] at hinn
                obtain ⟨t, ht, p', hp'L, hp'K, _, hex⟩ := hinn
                exact ⟨t, by omega, p', hp'L, fun j hj => hp'K j (by omega), hp'K 17 (by decide), hex⟩
              · rw [if_neg hP]; rw [if_neg (fun h => hP (hiff_inn.mp h))] at hinn
                obtain ⟨t, ht, pout, hex⟩ := hinn
                exact ⟨t, by omega, pout, hex⟩)
          have hiff_mid : (∀ u1Val, pv vPS ≤ u1Val → u1Val < pv vPE →
              ∀ u₂ < np, matGet z' n0 (u1Val - p vPS) (pv 16) = true → matGet z' n0 u₂ (pv 16) = true → u1Val - p vPS = u₂) ↔
              (∀ u₁ < np, ∀ u₂ < np, matGet z' n0 u₁ (pv 16) = true → matGet z' n0 u₂ (pv 16) = true → u₁ = u₂) := by
            rw [hpvK vPS (by omega), hpvK vPE (by omega)]
            constructor
            · intro h u₁ hu₁; simpa [Nat.add_sub_cancel_left] using h (p vPS + u₁) (by omega) (by omega)
            · intro h u1Val h1 h2; exact h (u1Val - p vPS) (by omega)
          have htb_mid : 4 * s.length + 3 + (pv vPE - pv vPS) * (100 * (s.length + 1) ^ 3 + 3) ≤ 300 * (s.length + 1) ^ 4 := by
            have : pv vPE - pv vPS ≤ s.length := by have := hpvL vPE; omega
            have h1 : s.length + 1 ≤ (s.length + 1) ^ 4 := Nat.le_self_pow (by omega) _
            have h3 := poly_mono_pow s.length 3 4 (by omega)
            have hmul : (pv vPE - pv vPS) * (100 * (s.length + 1) ^ 3 + 3) ≤ (s.length + 1) * (103 * (s.length + 1) ^ 3) := by
              apply Nat.mul_le_mul (by omega); have : 1 ≤ (s.length + 1) ^ 3 := Nat.one_le_pow 3 _ (by omega); omega
            have heq : (s.length + 1) * (103 * (s.length + 1) ^ 3) = 103 * (s.length + 1) ^ 4 := by ring
            omega
          by_cases hP : ∀ u₁ < np, ∀ u₂ < np, matGet z' n0 u₁ (pv 16) = true → matGet z' n0 u₂ (pv 16) = true → u₁ = u₂
          · rw [if_pos hP]; rw [if_pos (hiff_mid.mpr hP)] at hmid
            obtain ⟨t, ht, p', hp'L, hp'K, _, hex⟩ := hmid
            exact ⟨t, by omega, p', hp'L, fun j hj => hp'K j (by omega), hp'K 16 (by decide), hex⟩
          · rw [if_neg hP]; rw [if_neg (fun h => hP (hiff_mid.mp h))] at hmid
            obtain ⟨t, ht, pout, hex⟩ := hmid
            exact ⟨t, by omega, pout, hex⟩)
      have hiff_out : (∀ v, p 0 ≤ v → v < p 1 →
          ∀ u₁ < np, ∀ u₂ < np, matGet z' n0 u₁ v = true → matGet z' n0 u₂ v = true → u₁ = u₂) ↔
          (∀ v < n0, ∀ u₁ < np, ∀ u₂ < np, matGet z' n0 u₁ v = true → matGet z' n0 u₂ v = true → u₁ = u₂) := by
        rw [hp0, hp1]
        exact ⟨fun h v hv => h v (Nat.zero_le _) hv, fun h v _ hv => h v hv⟩
      have htb_out : 4 * s.length + 3 + (p 1 - p 0) * (300 * (s.length + 1) ^ 4 + 3) ≤ 1000 * (s.length + 1) ^ 5 := by
        have : p 1 - p 0 ≤ s.length := by have := hpL 1; omega
        have h1 : s.length + 1 ≤ (s.length + 1) ^ 5 := Nat.le_self_pow (by omega) _
        have h4 := poly_mono_pow s.length 4 5 (by omega)
        have hmul : (p 1 - p 0) * (300 * (s.length + 1) ^ 4 + 3) ≤ (s.length + 1) * (303 * (s.length + 1) ^ 4) := by
          apply Nat.mul_le_mul (by omega); have : 1 ≤ (s.length + 1) ^ 4 := Nat.one_le_pow 4 _ (by omega); omega
        have heq : (s.length + 1) * (303 * (s.length + 1) ^ 4) = 303 * (s.length + 1) ^ 5 := by ring
        omega
      by_cases hP : ∀ v < n0, ∀ u₁ < np, ∀ u₂ < np, matGet z' n0 u₁ v = true → matGet z' n0 u₂ v = true → u₁ = u₂
      · rw [if_pos hP]; rw [if_pos (hiff_out.mpr hP)] at hout
        obtain ⟨t, ht, p', _, _, _, hex⟩ := hout
        exact ⟨t, by omega, p', hex⟩
      · rw [if_neg hP]; rw [if_neg (fun h => hP (hiff_out.mp h))] at hout
        obtain ⟨t, ht, pout, hex⟩ := hout
        exact ⟨t, by omega, pout, hex⟩) s
  exact ⟨haltsWithin_mono _ s (Nat.mul_le_mul_right _ (by omega)) hmain.1, hmain.2⟩

/-! ### 8d. `M_zHom` -/

def stmtZHomBody (strong : Bool) (vPS vPE mPS mPE : Fin 24) (col : Bool) : PMStmt EncSym 24 Unit :=
  .seq (stmtRectLen 0 1 0 1 2 3 16 17 20)
    (.seq (stmtRectLen vPS vPE vPS vPE mPS mPE 16 17 20)
      (.seq (stmtRectLen 0 1 0 1 12 13 16 17 20)
        (stmtForRange vPS vPE 16
          (stmtForRange vPS vPE 17
            (stmtForRange 0 1 18
              (stmtForRange 0 1 19
                (.seq (PMStmt.seekMatPos 20 14 vPS 16 0 1 18 22 23)
                  (.ite (fun _ syms _ _ => encBit (syms 20))
                    (.seq (PMStmt.seekMatPos 20 14 vPS 17 0 1 19 22 23)
                      (.ite (fun _ syms _ _ => encBit (syms 20))
                        (.seq (PMStmt.seekMatPos 20 mPS vPS 16 vPS vPE 17 22 23)
                          (.ite (fun _ syms _ _ => encBit (syms 20))
                            (.seq (PMStmt.seekMatPos 20 2 0 18 0 1 19 22 23)
                              (.ite (fun _ syms _ _ => encBit (syms 20))
                                (.seq (PMStmt.seekMatPos 20 12 0 18 0 1 19 22 23)
                                  (.ite (fun _ syms _ _ => encBit (syms 20) == col) .noop .reject))
                                .reject))
                            (if strong then
                              .seq (PMStmt.seekMatPos 20 2 0 18 0 1 19 22 23)
                                (.ite (fun _ syms _ _ => encBit (syms 20)) .reject .noop)
                             else .noop)))
                        .noop))
                    .noop))))))))

def M_zHom (strong isRed col : Bool) : PointerMachine EncSym 24 :=
  let vPS : Fin 24 := if isRed then 4 else 8
  let vPE : Fin 24 := if isRed then 5 else 9
  let mPS : Fin 24 := if isRed then 6 else 10
  let mPE : Fin 24 := if isRed then 7 else 11
  (PMStmt.seq stmtFindBounds (.seq (stmtZHeader vPS vPE col) (.seq (stmtZHomBody strong vPS vPE mPS mPE col) .accept))).toPM ()

def HomPred (strong col : Bool) (n0 : ℕ) (m0 : List GraphSymbol) (np : ℕ) (mp : List GraphSymbol)
    (y z' : List Bool) : Prop :=
  m0.length = n0 * n0 ∧ mp.length = np * np ∧ y.length = n0 * n0 ∧
  (∀ u₁ < np, ∀ u₂ < np, ∀ v₁ < n0, ∀ v₂ < n0,
    matGet z' n0 u₁ v₁ = true → matGet z' n0 u₂ v₂ = true →
    (symToBit (mp.getD (u₁ * np + u₂) .noEdge) = true →
      symToBit (m0.getD (v₁ * n0 + v₂) .noEdge) = true ∧ matGet y n0 v₁ v₂ = col) ∧
    (strong = true → symToBit (mp.getD (u₁ * np + u₂) .noEdge) = false →
      symToBit (m0.getD (v₁ * n0 + v₂) .noEdge) = false))

set_option maxHeartbeats 1200000 in
theorem M_zHom_spec (strong isRed col : Bool) (s : List EncSym) :
    (M_zHom strong isRed col).HaltsWithin (20000 * (s.length + 1) ^ 6) s ∧
    ((M_zHom strong isRed col).Accepts s ↔
      ∃ w y z' n0 m0 n1 m1 n2 m2,
        FormatDecomp s w y (col :: z') ∧ TripleSyntaxDecomp w n0 m0 n1 m1 n2 m2 ∧
        z'.length = (if isRed then n1 else n2) * n0 ∧
        HomPred strong col n0 m0 (if isRed then n1 else n2) (if isRed then m1 else m2) y z') := by
  have hmain := execs_zCheckMachine (R := Unit) isRed col ()
    (stmtZHomBody strong (if isRed then 4 else 8) (if isRed then 5 else 9) (if isRed then 6 else 10) (if isRed then 7 else 11) col)
    18000 6 (by omega)
    (fun n0 m0 np mp y z' => HomPred strong col n0 m0 np mp y z')
    (by
      intro s pos p w y z' n0 m0 n1 m1 n2 m2 hB hzlen hpL hpO hp14
      set vPS : Fin 24 := if isRed then 4 else 8
      set vPE : Fin 24 := if isRed then 5 else 9
      set mPS : Fin 24 := if isRed then 6 else 10
      set mPE : Fin 24 := if isRed then 7 else 11
      set np := if isRed then n1 else n2
      set mp := if isRed then m1 else m2
      have hvPS_lt : vPS.val < 14 := by cases isRed <;> decide
      have hvPE_lt : vPE.val < 14 := by cases isRed <;> decide
      have hmPS_lt : mPS.val < 14 := by cases isRed <;> decide
      have hmPE_lt : mPE.val < 14 := by cases isRed <;> decide
      have hKeep_eq : ∀ j : Fin 24, j.val < 14 → p j = pos j := fun j hj => hpO j (by omega) (fin_ne_of_lt' hj)
      have hp0 : p 0 = 0 := by rw [hKeep_eq 0 (by decide), hB.2.2.1]
      have hp1 : p 1 = n0 := by rw [hKeep_eq 1 (by decide), hB.2.2.2.1]
      have hm0_sub : p 3 - p 2 = m0.length := by
        rw [hKeep_eq 3 (by decide), hKeep_eq 2 (by decide)]
        rcases hB with ⟨_, _, _, _, _, h3, _⟩; omega
      have hnp_sub : p vPE - p vPS = np := by
        rw [hKeep_eq vPE hvPE_lt, hKeep_eq vPS hvPS_lt]
        rcases hB with ⟨_, _, _, _, _, _, _, h5, _, _, _, h9, _⟩
        cases isRed <;> simp [vPS, vPE, np] <;> omega
      have hmp_sub : p mPE - p mPS = mp.length := by
        rw [hKeep_eq mPE hmPE_lt, hKeep_eq mPS hmPS_lt]
        rcases hB with ⟨_, _, _, _, _, _, _, _, _, h7, _, _, _, h11, _⟩
        cases isRed <;> simp [mPS, mPE, mp] <;> omega
      have hy_sub : p 13 - p 12 = y.length := by
        rw [hKeep_eq 13 (by decide), hKeep_eq 12 (by decide)]
        rcases hB with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h13, _⟩; omega
      have hvSE : p vPS ≤ p vPE := by
        rw [hKeep_eq vPE hvPE_lt, hKeep_eq vPS hvPS_lt]
        rcases hB with ⟨_, _, _, _, _, _, _, h5, _, _, _, h9, _⟩
        cases isRed <;> simp [vPS, vPE] <;> omega
      have hmSE : p mPS ≤ p mPE := by
        rw [hKeep_eq mPE hmPE_lt, hKeep_eq mPS hmPS_lt]
        rcases hB with ⟨_, _, _, _, _, _, _, _, _, h7, _, _, _, h11, _⟩
        cases isRed <;> simp [mPS, mPE] <;> omega
      have hm0SE : p 2 ≤ p 3 := by
        rw [hKeep_eq 2 (by decide), hKeep_eq 3 (by decide)]
        rcases hB with ⟨_, _, _, _, _, h3, _⟩; omega
      have hySE : p 12 ≤ p 13 := by
        rw [hKeep_eq 12 (by decide), hKeep_eq 13 (by decide)]
        rcases hB with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h13, _⟩; omega
      have h26 := poly_mono_pow s.length 2 6 (by omega)
      -- Length check 1: m0.length = n0 * n0
      have hr1 := execs_rectLen16 (R := Unit) s (rS := 0) (rE := 1) (cS := 0) (cE := 1) (mS := 2) (mE := 3)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) () p hpL (by omega) (by omega) hm0SE
      rw [hm0_sub, show p 1 - p 0 = n0 by omega] at hr1
      by_cases hm0len : m0.length = n0 * n0
      · rw [if_pos hm0len] at hr1
        obtain ⟨tr1, htr1, p1, hp1L, hp1_16, hExR1⟩ := hr1
        -- Length check 2: mp.length = np * np
        have hr2 := execs_rectLen16 (R := Unit) s (rS := vPS) (rE := vPE) (cS := vPS) (cE := vPE) (mS := mPS) (mE := mPE)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) () p1 hp1L
          (by rw [hp1_16 vPS (by omega), hp1_16 vPE (by omega)]; exact hvSE)
          (by rw [hp1_16 vPS (by omega), hp1_16 vPE (by omega)]; exact hvSE)
          (by rw [hp1_16 mPS (by omega), hp1_16 mPE (by omega)]; exact hmSE)
        rw [hp1_16 mPE (by omega), hp1_16 mPS (by omega), hp1_16 vPE (by omega), hp1_16 vPS (by omega), hmp_sub, hnp_sub] at hr2
        by_cases hmplen : mp.length = np * np
        · rw [if_pos hmplen] at hr2
          obtain ⟨tr2, htr2, p2, hp2L, hp2O, hExR2⟩ := hr2
          have hp2_16 : ∀ j : Fin 24, j.val < 16 → p2 j = p j := fun j hj => by rw [hp2O j hj, hp1_16 j hj]
          -- Length check 3: y.length = n0 * n0
          have hr3 := execs_rectLen16 (R := Unit) s (rS := 0) (rE := 1) (cS := 0) (cE := 1) (mS := 12) (mE := 13)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) () p2 hp2L
            (by rw [hp2_16 0 (by decide), hp2_16 1 (by decide)]; omega)
            (by rw [hp2_16 0 (by decide), hp2_16 1 (by decide)]; omega)
            (by rw [hp2_16 12 (by decide), hp2_16 13 (by decide)]; exact hySE)
          rw [hp2_16 13 (by decide), hp2_16 12 (by decide), hp2_16 1 (by decide), hp2_16 0 (by decide), hy_sub, show p 1 - p 0 = n0 by omega] at hr3
          by_cases hylen : y.length = n0 * n0
          · rw [if_pos hylen] at hr3
            obtain ⟨tr3, htr3, p3, hp3L, hp3O, hExR3⟩ := hr3
            have hp3_16 : ∀ j : Fin 24, j.val < 16 → p3 j = p j := fun j hj => by rw [hp3O j hj, hp2_16 j hj]
            have hfitZ : ∀ u < np, ∀ v < n0, p 14 + u * n0 + v < s.length := by
              intro u hu v hv
              have h15 : pos 15 = pos 14 + (col :: z').length := fb_pos_15_z hB
              have h15L : pos 15 = s.length := fb_pos_15_len hB
              have : u * n0 + v < z'.length := by rw [hzlen]; exact mul_add_lt_rect hu hv
              simp at h15; omega
            have hfitM0 : ∀ v₁ < n0, ∀ v₂ < n0, p 2 + v₁ * n0 + v₂ < s.length := by
              intro v₁ hv₁ v₂ hv₂
              have : v₁ * n0 + v₂ < m0.length := by rw [hm0len]; exact mul_add_lt_rect hv₁ hv₂
              have := hpL 3; omega
            have hfitMP : ∀ u₁ < np, ∀ u₂ < np, p mPS + u₁ * np + u₂ < s.length := by
              intro u₁ hu₁ u₂ hu₂
              have : u₁ * np + u₂ < mp.length := by rw [hmplen]; exact mul_add_lt_rect hu₁ hu₂
              have := hpL mPE; omega
            have hfitY : ∀ v₁ < n0, ∀ v₂ < n0, p 12 + v₁ * n0 + v₂ < s.length := by
              intro v₁ hv₁ v₂ hv₂
              have : v₁ * n0 + v₂ < y.length := by rw [hylen]; exact mul_add_lt_rect hv₁ hv₂
              have := hpL 13; omega
            have hgetZ : ∀ u < np, ∀ v < n0, encBit s[p 14 + u * n0 + v]? = matGet z' n0 u v := by
              intro u hu v hv
              have hg := fullBounds_get_zTail hB hp14 (u * n0 + v) (by rw [hzlen]; exact mul_add_lt_rect hu hv)
              rw [← Nat.add_assoc] at hg; exact hg
            have hgetM0 : ∀ v₁ < n0, ∀ v₂ < n0, encBit s[p 2 + v₁ * n0 + v₂]? = symToBit (m0.getD (v₁ * n0 + v₂) .noEdge) := by
              intro v₁ hv₁ v₂ hv₂
              rw [hKeep_eq 2 (by decide)]
              have hg := fullBounds_get_m0 hB (v₁ * n0 + v₂) (by rw [hm0len]; exact mul_add_lt_rect hv₁ hv₂)
              rw [← Nat.add_assoc] at hg; exact hg
            have hgetMP : ∀ u₁ < np, ∀ u₂ < np, encBit s[p mPS + u₁ * np + u₂]? = symToBit (mp.getD (u₁ * np + u₂) .noEdge) := by
              intro u₁ hu₁ u₂ hu₂
              rw [hKeep_eq mPS hmPS_lt]
              cases isRed
              · simp only [Bool.false_eq_true, ↓reduceIte, mPS, mp, np] at hu₁ hu₂ ⊢
                have hg := fullBounds_get_m2 hB (u₁ * n2 + u₂) (by simp [mp, np] at hmplen; rw [hmplen]; exact mul_add_lt_rect hu₁ hu₂)
                rw [← Nat.add_assoc] at hg; exact hg
              · simp only [↓reduceIte, mPS, mp, np] at hu₁ hu₂ ⊢
                have hg := fullBounds_get_m1 hB (u₁ * n1 + u₂) (by simp [mp, np] at hmplen; rw [hmplen]; exact mul_add_lt_rect hu₁ hu₂)
                rw [← Nat.add_assoc] at hg; exact hg
            have hgetY : ∀ v₁ < n0, ∀ v₂ < n0, encBit s[p 12 + v₁ * n0 + v₂]? = matGet y n0 v₁ v₂ := by
              intro v₁ hv₁ v₂ hv₂
              rw [hKeep_eq 12 (by decide)]
              have hg := fullBounds_get_y hB (v₁ * n0 + v₂) (by rw [hylen]; exact mul_add_lt_rect hv₁ hv₂)
              rw [← Nat.add_assoc] at hg; exact hg
            let CellP (u₁ u₂ v₁ v₂ : ℕ) : Prop :=
              matGet z' n0 u₁ v₁ = true → matGet z' n0 u₂ v₂ = true →
              (symToBit (mp.getD (u₁ * np + u₂) .noEdge) = true →
                symToBit (m0.getD (v₁ * n0 + v₂) .noEdge) = true ∧ matGet y n0 v₁ v₂ = col) ∧
              (strong = true → symToBit (mp.getD (u₁ * np + u₂) .noEdge) = false →
                symToBit (m0.getD (v₁ * n0 + v₂) .noEdge) = false)
            let cellBody : PMStmt EncSym 24 Unit :=
              .seq (PMStmt.seekMatPos 20 14 vPS 16 0 1 18 22 23)
                (.ite (fun _ syms _ _ => encBit (syms 20))
                  (.seq (PMStmt.seekMatPos 20 14 vPS 17 0 1 19 22 23)
                    (.ite (fun _ syms _ _ => encBit (syms 20))
                      (.seq (PMStmt.seekMatPos 20 mPS vPS 16 vPS vPE 17 22 23)
                        (.ite (fun _ syms _ _ => encBit (syms 20))
                          (.seq (PMStmt.seekMatPos 20 2 0 18 0 1 19 22 23)
                            (.ite (fun _ syms _ _ => encBit (syms 20))
                              (.seq (PMStmt.seekMatPos 20 12 0 18 0 1 19 22 23)
                                (.ite (fun _ syms _ _ => encBit (syms 20) == col) .noop .reject))
                              .reject))
                          (if strong then
                            .seq (PMStmt.seekMatPos 20 2 0 18 0 1 19 22 23)
                              (.ite (fun _ syms _ _ => encBit (syms 20)) .reject .noop)
                           else .noop)))
                      .noop))
                  .noop)
            have hcell : ∀ (q : Fin 24 → ℕ),
                (∀ j, q j ≤ s.length) → (∀ j : Fin 24, j.val < 16 → q j = p j) →
                p vPS ≤ q 16 → q 16 < p vPE → p vPS ≤ q 17 → q 17 < p vPE →
                q 18 < n0 → q 19 < n0 →
                if CellP (q 16 - p vPS) (q 17 - p vPS) (q 18) (q 19) then
                  ∃ t ≤ 100 * (s.length + 1) ^ 2, ∃ q',
                    (∀ j, q' j ≤ s.length) ∧ (∀ j : Fin 24, j.val < 20 → q' j = q j) ∧
                    PMStmt.Execs cellBody s () q t (.done () q')
                else
                  ∃ t ≤ 100 * (s.length + 1) ^ 2, ∃ pout,
                    PMStmt.Execs cellBody s () q t (.rejected pout) := by
              intro q hqL hqK hu1a hu1b hu2a hu2b hv1lt hv2lt
              have hu1_lt : q 16 - p vPS < np := by omega
              have hu2_lt : q 17 - p vPS < np := by omega
              have hq0 : q 0 = 0 := by rw [hqK 0 (by decide), hp0]
              have hq1 : q 1 = n0 := by rw [hqK 1 (by decide), hp1]
              have hq2 : q 2 = p 2 := hqK 2 (by decide)
              have hq12 : q 12 = p 12 := hqK 12 (by decide)
              have hq14 : q 14 = p 14 := hqK 14 (by decide)
              have hqvPS : q vPS = p vPS := hqK vPS (by omega)
              have hqvPE : q vPE = p vPE := hqK vPE (by omega)
              have hqmPS : q mPS = p mPS := hqK mPS (by omega)
              have hf1 : q 14 + (q 16 - q vPS) * (q 1 - q 0) + (q 18 - q 0) ≤ s.length := by
                rw [hq14, hqvPS, hq1, hq0]; simp; exact (hfitZ _ hu1_lt _ hv1lt).le
              obtain ⟨t1, ht1, q1, hq1L, hq1O, hq1_20, hEx1⟩ := execs_seek20 s
                (by decide) (by omega) (by decide) (by decide) (by decide) (by decide)
                () q hqL (by omega) (by omega) (by omega) hf1
              have hb1 : encBit s[q1 20]? = matGet z' n0 (q 16 - p vPS) (q 18) := by
                rw [hq1_20, hq14, hqvPS, hq1, hq0]; simp; exact hgetZ _ hu1_lt _ hv1lt
              by_cases hz1 : matGet z' n0 (q 16 - p vPS) (q 18) = true
              · have hc1 : encBit s[q1 20]? = true := by rw [hb1, hz1]
                have hf2 : q1 14 + (q1 17 - q1 vPS) * (q1 1 - q1 0) + (q1 19 - q1 0) ≤ s.length := by
                  rw [hq1O 14 (by decide), hq1O 17 (by decide), hq1O vPS (by omega), hq1O 1 (by decide), hq1O 0 (by decide), hq1O 19 (by decide),
                      hq14, hqvPS, hq1, hq0]; simp; exact (hfitZ _ hu2_lt _ hv2lt).le
                obtain ⟨t2, ht2, q2, hq2L, hq2O, hq2_20, hEx2⟩ := execs_seek20 s
                  (by decide) (by omega) (by decide) (by decide) (by decide) (by decide)
                  () q1 hq1L (by rw [hq1O 17 (by decide), hq1O vPS (by omega)]; omega)
                  (by rw [hq1O 0 (by decide), hq1O 1 (by decide)]; omega) (by rw [hq1O 0 (by decide)]; omega) hf2
                have hq2q : ∀ j : Fin 24, j.val < 20 → q2 j = q j := fun j hj => by rw [hq2O j hj, hq1O j hj]
                have hb2 : encBit s[q2 20]? = matGet z' n0 (q 17 - p vPS) (q 19) := by
                  rw [hq2_20, hq1O 14 (by decide), hq1O 17 (by decide), hq1O vPS (by omega), hq1O 1 (by decide), hq1O 0 (by decide), hq1O 19 (by decide),
                      hq14, hqvPS, hq1, hq0]; simp; exact hgetZ _ hu2_lt _ hv2lt
                by_cases hz2 : matGet z' n0 (q 17 - p vPS) (q 19) = true
                · have hc2 : encBit s[q2 20]? = true := by rw [hb2, hz2]
                  have hf3 : q2 mPS + (q2 16 - q2 vPS) * (q2 vPE - q2 vPS) + (q2 17 - q2 vPS) ≤ s.length := by
                    rw [hq2q mPS (by omega), hq2q 16 (by decide), hq2q vPS (by omega), hq2q vPE (by omega), hq2q 17 (by decide),
                        hqmPS, hqvPS, hqvPE, hnp_sub]; exact (hfitMP _ hu1_lt _ hu2_lt).le
                  obtain ⟨t3, ht3, q3, hq3L, hq3O, hq3_20, hEx3⟩ := execs_seek20 s
                    (by omega) (by omega) (by decide) (by omega) (by omega) (by decide)
                    () q2 hq2L (by rw [hq2q 16 (by decide), hq2q vPS (by omega)]; omega)
                    (by rw [hq2q vPS (by omega), hq2q vPE (by omega)]; omega)
                    (by rw [hq2q vPS (by omega), hq2q 17 (by decide)]; omega) hf3
                  have hq3q : ∀ j : Fin 24, j.val < 20 → q3 j = q j := fun j hj => by rw [hq3O j hj, hq2q j hj]
                  have hb3 : encBit s[q3 20]? = symToBit (mp.getD ((q 16 - p vPS) * np + (q 17 - p vPS)) .noEdge) := by
                    rw [hq3_20, hq2q mPS (by omega), hq2q 16 (by decide), hq2q vPS (by omega), hq2q vPE (by omega), hq2q 17 (by decide),
                        hqmPS, hqvPS, hqvPE, hnp_sub]; exact hgetMP _ hu1_lt _ hu2_lt
                  by_cases hmp_e : symToBit (mp.getD ((q 16 - p vPS) * np + (q 17 - p vPS)) .noEdge) = true
                  · have hc3 : encBit s[q3 20]? = true := by rw [hb3, hmp_e]
                    have hf4 : q3 2 + (q3 18 - q3 0) * (q3 1 - q3 0) + (q3 19 - q3 0) ≤ s.length := by
                      rw [hq3q 2 (by decide), hq3q 18 (by decide), hq3q 0 (by decide), hq3q 1 (by decide), hq3q 19 (by decide),
                          hq2, hq1, hq0]; simp; exact (hfitM0 _ hv1lt _ hv2lt).le
                    obtain ⟨t4, ht4, q4, hq4L, hq4O, hq4_20, hEx4⟩ := execs_seek20 s
                      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                      () q3 hq3L (by rw [hq3q 0 (by decide)]; omega)
                      (by rw [hq3q 0 (by decide), hq3q 1 (by decide)]; omega) (by rw [hq3q 0 (by decide)]; omega) hf4
                    have hq4q : ∀ j : Fin 24, j.val < 20 → q4 j = q j := fun j hj => by rw [hq4O j hj, hq3q j hj]
                    have hb4 : encBit s[q4 20]? = symToBit (m0.getD (q 18 * n0 + q 19) .noEdge) := by
                      rw [hq4_20, hq3q 2 (by decide), hq3q 18 (by decide), hq3q 0 (by decide), hq3q 1 (by decide), hq3q 19 (by decide),
                          hq2, hq1, hq0]; simp; exact hgetM0 _ hv1lt _ hv2lt
                    by_cases hm0_e : symToBit (m0.getD (q 18 * n0 + q 19) .noEdge) = true
                    · have hc4 : encBit s[q4 20]? = true := by rw [hb4, hm0_e]
                      have hf5 : q4 12 + (q4 18 - q4 0) * (q4 1 - q4 0) + (q4 19 - q4 0) ≤ s.length := by
                        rw [hq4q 12 (by decide), hq4q 18 (by decide), hq4q 0 (by decide), hq4q 1 (by decide), hq4q 19 (by decide),
                            hq12, hq1, hq0]; simp; exact (hfitY _ hv1lt _ hv2lt).le
                      obtain ⟨t5, ht5, q5, hq5L, hq5O, hq5_20, hEx5⟩ := execs_seek20 s
                        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                        () q4 hq4L (by rw [hq4q 0 (by decide)]; omega)
                        (by rw [hq4q 0 (by decide), hq4q 1 (by decide)]; omega) (by rw [hq4q 0 (by decide)]; omega) hf5
                      have hq5q : ∀ j : Fin 24, j.val < 20 → q5 j = q j := fun j hj => by rw [hq5O j hj, hq4q j hj]
                      have hb5 : encBit s[q5 20]? = matGet y n0 (q 18) (q 19) := by
                        rw [hq5_20, hq4q 12 (by decide), hq4q 18 (by decide), hq4q 0 (by decide), hq4q 1 (by decide), hq4q 19 (by decide),
                            hq12, hq1, hq0]; simp; exact hgetY _ hv1lt _ hv2lt
                      by_cases hyc : matGet y n0 (q 18) (q 19) = col
                      · have hP : CellP (q 16 - p vPS) (q 17 - p vPS) (q 18) (q 19) := fun _ _ =>
                          ⟨fun _ => ⟨hm0_e, hyc⟩, fun _ hf => by rw [hmp_e] at hf; cases hf⟩
                        rw [if_pos hP]
                        have hc5 : (encBit s[q5 20]? == col) = true := by rw [hb5, hyc]; simp
                        exact ⟨_, by have : 1 ≤ (s.length + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _); omega, q5, hq5L, hq5q,
                          PMStmt.execs_seq_done hEx1 ((PMStmt.execs_ite_true (cond := fun _ syms _ _ => encBit (syms 20)) hc1).1 () q5
                            (PMStmt.execs_seq_done hEx2 ((PMStmt.execs_ite_true (cond := fun _ syms _ _ => encBit (syms 20)) hc2).1 () q5
                              (PMStmt.execs_seq_done hEx3 ((PMStmt.execs_ite_true (cond := fun _ syms _ _ => encBit (syms 20)) hc3).1 () q5
                                (PMStmt.execs_seq_done hEx4 ((PMStmt.execs_ite_true (cond := fun _ syms _ _ => encBit (syms 20)) hc4).1 () q5
                                  (PMStmt.execs_seq_done hEx5 ((PMStmt.execs_ite_true (cond := fun _ syms _ _ => encBit (syms 20) == col) hc5).1 () q5 (PMStmt.execs_noop s () q5))))))))))⟩
                      · have hnP : ¬ CellP (q 16 - p vPS) (q 17 - p vPS) (q 18) (q 19) := fun h =>
                          hyc ((h hz1 hz2).1 hmp_e).2
                        rw [if_neg hnP]
                        have hc5 : (encBit s[q5 20]? == col) = false := by rw [hb5]; simp [hyc]
                        exact ⟨_, by have : 1 ≤ (s.length + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _); omega, q5,
                          PMStmt.execs_seq_reject_right hEx1 ((PMStmt.execs_ite_true (cond := fun _ syms _ _ => encBit (syms 20)) hc1).2.2 q5
                            (PMStmt.execs_seq_reject_right hEx2 ((PMStmt.execs_ite_true (cond := fun _ syms _ _ => encBit (syms 20)) hc2).2.2 q5
                              (PMStmt.execs_seq_reject_right hEx3 ((PMStmt.execs_ite_true (cond := fun _ syms _ _ => encBit (syms 20)) hc3).2.2 q5
                                (PMStmt.execs_seq_reject_right hEx4 ((PMStmt.execs_ite_true (cond := fun _ syms _ _ => encBit (syms 20)) hc4).2.2 q5
                                  (PMStmt.execs_seq_reject_right hEx5 ((PMStmt.execs_ite_false (cond := fun _ syms _ _ => encBit (syms 20) == col) hc5).2.2 q5 (PMStmt.execs_reject s () q5))))))))))⟩
                    · have hnP : ¬ CellP (q 16 - p vPS) (q 17 - p vPS) (q 18) (q 19) := fun h =>
                        hm0_e ((h hz1 hz2).1 hmp_e).1
                      rw [if_neg hnP]
                      have hc4 : encBit s[q4 20]? = false := by rw [hb4]; exact Bool.eq_false_iff.mpr hm0_e
                      exact ⟨_, by have : 1 ≤ (s.length + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _); omega, q4,
                        PMStmt.execs_seq_reject_right hEx1 ((PMStmt.execs_ite_true (cond := fun _ syms _ _ => encBit (syms 20)) hc1).2.2 q4
                          (PMStmt.execs_seq_reject_right hEx2 ((PMStmt.execs_ite_true (cond := fun _ syms _ _ => encBit (syms 20)) hc2).2.2 q4
                            (PMStmt.execs_seq_reject_right hEx3 ((PMStmt.execs_ite_true (cond := fun _ syms _ _ => encBit (syms 20)) hc3).2.2 q4
                              (PMStmt.execs_seq_reject_right hEx4 ((PMStmt.execs_ite_false (cond := fun _ syms _ _ => encBit (syms 20)) hc4).2.2 q4 (PMStmt.execs_reject s () q4))))))))⟩
                  · have hc3 : encBit s[q3 20]? = false := by rw [hb3]; exact Bool.eq_false_iff.mpr hmp_e
                    have hmp_f : symToBit (mp.getD ((q 16 - p vPS) * np + (q 17 - p vPS)) .noEdge) = false := Bool.eq_false_iff.mpr hmp_e
                    cases strong
                    · have hP : CellP (q 16 - p vPS) (q 17 - p vPS) (q 18) (q 19) := fun _ _ =>
                        ⟨fun ht => (hmp_e ht).elim, fun hs => by cases hs⟩
                      rw [if_pos hP]
                      exact ⟨_, by have : 1 ≤ (s.length + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _); omega, q3, hq3L, hq3q,
                        PMStmt.execs_seq_done hEx1 ((PMStmt.execs_ite_true (cond := fun _ syms _ _ => encBit (syms 20)) hc1).1 () q3
                          (PMStmt.execs_seq_done hEx2 ((PMStmt.execs_ite_true (cond := fun _ syms _ _ => encBit (syms 20)) hc2).1 () q3
                            (PMStmt.execs_seq_done hEx3 ((PMStmt.execs_ite_false (cond := fun _ syms _ _ => encBit (syms 20)) hc3).1 () q3 (PMStmt.execs_noop s () q3))))))⟩
                    · have hf4 : q3 2 + (q3 18 - q3 0) * (q3 1 - q3 0) + (q3 19 - q3 0) ≤ s.length := by
                        rw [hq3q 2 (by decide), hq3q 18 (by decide), hq3q 0 (by decide), hq3q 1 (by decide), hq3q 19 (by decide),
                            hq2, hq1, hq0]; simp; exact (hfitM0 _ hv1lt _ hv2lt).le
                      obtain ⟨t4, ht4, q4, hq4L, hq4O, hq4_20, hEx4⟩ := execs_seek20 s
                        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                        () q3 hq3L (by rw [hq3q 0 (by decide)]; omega)
                        (by rw [hq3q 0 (by decide), hq3q 1 (by decide)]; omega) (by rw [hq3q 0 (by decide)]; omega) hf4
                      have hq4q : ∀ j : Fin 24, j.val < 20 → q4 j = q j := fun j hj => by rw [hq4O j hj, hq3q j hj]
                      have hb4 : encBit s[q4 20]? = symToBit (m0.getD (q 18 * n0 + q 19) .noEdge) := by
                        rw [hq4_20, hq3q 2 (by decide), hq3q 18 (by decide), hq3q 0 (by decide), hq3q 1 (by decide), hq3q 19 (by decide),
                            hq2, hq1, hq0]; simp; exact hgetM0 _ hv1lt _ hv2lt
                      by_cases hm0_e : symToBit (m0.getD (q 18 * n0 + q 19) .noEdge) = true
                      · have hnP : ¬ CellP (q 16 - p vPS) (q 17 - p vPS) (q 18) (q 19) := fun h => by
                          have := (h hz1 hz2).2 rfl hmp_f; rw [hm0_e] at this; cases this
                        rw [if_neg hnP]
                        have hc4 : encBit s[q4 20]? = true := by rw [hb4, hm0_e]
                        exact ⟨_, by have : 1 ≤ (s.length + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _); omega, q4,
                          PMStmt.execs_seq_reject_right hEx1 ((PMStmt.execs_ite_true (cond := fun _ syms _ _ => encBit (syms 20)) hc1).2.2 q4
                            (PMStmt.execs_seq_reject_right hEx2 ((PMStmt.execs_ite_true (cond := fun _ syms _ _ => encBit (syms 20)) hc2).2.2 q4
                              (PMStmt.execs_seq_reject_right hEx3 ((PMStmt.execs_ite_false (cond := fun _ syms _ _ => encBit (syms 20)) hc3).2.2 q4
                                (PMStmt.execs_seq_reject_right hEx4 ((PMStmt.execs_ite_true (cond := fun _ syms _ _ => encBit (syms 20)) hc4).2.2 q4 (PMStmt.execs_reject s () q4))))))))⟩
                      · have hm0_f : symToBit (m0.getD (q 18 * n0 + q 19) .noEdge) = false := Bool.eq_false_iff.mpr hm0_e
                        have hP : CellP (q 16 - p vPS) (q 17 - p vPS) (q 18) (q 19) := fun _ _ =>
                          ⟨fun ht => (hmp_e ht).elim, fun _ _ => hm0_f⟩
                        rw [if_pos hP]
                        have hc4 : encBit s[q4 20]? = false := by rw [hb4, hm0_f]
                        exact ⟨_, by have : 1 ≤ (s.length + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _); omega, q4, hq4L, hq4q,
                          PMStmt.execs_seq_done hEx1 ((PMStmt.execs_ite_true (cond := fun _ syms _ _ => encBit (syms 20)) hc1).1 () q4
                            (PMStmt.execs_seq_done hEx2 ((PMStmt.execs_ite_true (cond := fun _ syms _ _ => encBit (syms 20)) hc2).1 () q4
                              (PMStmt.execs_seq_done hEx3 ((PMStmt.execs_ite_false (cond := fun _ syms _ _ => encBit (syms 20)) hc3).1 () q4
                                (PMStmt.execs_seq_done hEx4 ((PMStmt.execs_ite_false (cond := fun _ syms _ _ => encBit (syms 20)) hc4).1 () q4 (PMStmt.execs_noop s () q4))))))))⟩
                · have hP : CellP (q 16 - p vPS) (q 17 - p vPS) (q 18) (q 19) := fun _ h => (hz2 h).elim
                  rw [if_pos hP]
                  have hc2 : encBit s[q2 20]? = false := by rw [hb2]; exact Bool.eq_false_iff.mpr hz2
                  exact ⟨_, by have : 1 ≤ (s.length + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _); omega, q2, hq2L, hq2q,
                    PMStmt.execs_seq_done hEx1 ((PMStmt.execs_ite_true (cond := fun _ syms _ _ => encBit (syms 20)) hc1).1 () q2
                      (PMStmt.execs_seq_done hEx2 ((PMStmt.execs_ite_false (cond := fun _ syms _ _ => encBit (syms 20)) hc2).1 () q2 (PMStmt.execs_noop s () q2))))⟩
              · have hP : CellP (q 16 - p vPS) (q 17 - p vPS) (q 18) (q 19) := fun h => (hz1 h).elim
                rw [if_pos hP]
                have hc1 : encBit s[q1 20]? = false := by rw [hb1]; exact Bool.eq_false_iff.mpr hz1
                exact ⟨_, by have : 1 ≤ (s.length + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _); omega, q1, hq1L, hq1O,
                  PMStmt.execs_seq_done hEx1 ((PMStmt.execs_ite_false (cond := fun _ syms _ _ => encBit (syms 20)) hc1).1 () q1 (PMStmt.execs_noop s () q1))⟩
            have hL1 := execs_forRange s (iS := vPS) (iE := vPE) (idx := 16)
              (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega))
              (fun j => j.val < 16) (by omega) (by omega) (by decide)
              (stmtForRange vPS vPE 17 (stmtForRange 0 1 18 (stmtForRange 0 1 19 cellBody)))
              () p3 hp3L (by rw [hp3_16 vPS (by omega), hp3_16 vPE (by omega)]; exact hvSE)
              (5000 * (s.length + 1) ^ 5)
              (fun u1Val => ∀ u₂ < np, ∀ v₁ < n0, ∀ v₂ < n0, CellP (u1Val - p vPS) u₂ v₁ v₂)
              (by
                intro q1 hq1L hq1K hq1a hq1b
                have hq1_16 : ∀ j : Fin 24, j.val < 16 → q1 j = p j := fun j hj => by rw [hq1K j hj, hp3_16 j hj]
                have hL2 := execs_forRange s (iS := vPS) (iE := vPE) (idx := 17)
                  (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega))
                  (fun j => j.val < 17) (by omega) (by omega) (by decide)
                  (stmtForRange 0 1 18 (stmtForRange 0 1 19 cellBody))
                  () q1 hq1L (by rw [hq1_16 vPS (by omega), hq1_16 vPE (by omega)]; exact hvSE)
                  (1500 * (s.length + 1) ^ 4)
                  (fun u2Val => ∀ v₁ < n0, ∀ v₂ < n0, CellP (q1 16 - p vPS) (u2Val - p vPS) v₁ v₂)
                  (by
                    intro q2 hq2L hq2K hq2a hq2b
                    have hq2_16 : ∀ j : Fin 24, j.val < 16 → q2 j = p j := fun j hj => by rw [hq2K j (by omega), hq1_16 j hj]
                    have hL3 := execs_forRange s (iS := 0) (iE := 1) (idx := 18)
                      (by decide) (by decide)
                      (fun j => j.val < 18) (by decide) (by decide) (by decide)
                      (stmtForRange 0 1 19 cellBody)
                      () q2 hq2L (by rw [hq2_16 0 (by decide), hq2_16 1 (by decide)]; omega)
                      (400 * (s.length + 1) ^ 3)
                      (fun v₁ => ∀ v₂ < n0, CellP (q1 16 - p vPS) (q2 17 - p vPS) v₁ v₂)
                      (by
                        intro q3 hq3L hq3K hq3a hq3b
                        have hq3_16 : ∀ j : Fin 24, j.val < 16 → q3 j = p j := fun j hj => by rw [hq3K j (by omega), hq2_16 j hj]
                        have hL4 := execs_forRange s (iS := 0) (iE := 1) (idx := 19)
                          (by decide) (by decide)
                          (fun j => j.val < 19) (by decide) (by decide) (by decide)
                          cellBody () q3 hq3L (by rw [hq3_16 0 (by decide), hq3_16 1 (by decide)]; omega)
                          (100 * (s.length + 1) ^ 2)
                          (fun v₂ => CellP (q1 16 - p vPS) (q2 17 - p vPS) (q3 18) v₂)
                          (by
                            intro q4 hq4L hq4K hq4a hq4b
                            have hq4_16 : ∀ j : Fin 24, j.val < 16 → q4 j = p j := fun j hj => by rw [hq4K j (by omega), hq3_16 j hj]
                            have hq4_16v : q4 16 = q1 16 := by rw [hq4K 16 (by decide), hq3K 16 (by decide), hq2K 16 (by decide)]
                            have hq4_17v : q4 17 = q2 17 := by rw [hq4K 17 (by decide), hq3K 17 (by decide)]
                            have hq4_18v : q4 18 = q3 18 := hq4K 18 (by decide)
                            have hc := hcell q4 hq4L hq4_16
                              (by rw [hq4_16v, hp3_16 vPS (by omega)] at *; omega)
                              (by rw [hq4_16v, hp3_16 vPE (by omega)] at *; omega)
                              (by rw [hq4_17v, hq1_16 vPS (by omega)] at *; omega)
                              (by rw [hq4_17v, hq1_16 vPE (by omega)] at *; omega)
                              (by rw [hq4_18v, hq2_16 1 (by decide)] at *; omega)
                              (by rw [hq3_16 1 (by decide)] at *; omega)
                            rw [hq4_16v, hq4_17v, hq4_18v] at hc
                            by_cases hP : CellP (q1 16 - p vPS) (q2 17 - p vPS) (q3 18) (q4 19)
                            · rw [if_pos hP] at hc ⊢
                              obtain ⟨t, ht, q', hq'L, hq'O, hex⟩ := hc
                              exact ⟨t, ht, q', hq'L, fun j hj => hq'O j (by omega), hq'O 19 (by decide), hex⟩
                            · rw [if_neg hP] at hc ⊢; exact hc)
                        have hiff4 : (∀ v₂, q3 0 ≤ v₂ → v₂ < q3 1 → CellP (q1 16 - p vPS) (q2 17 - p vPS) (q3 18) v₂) ↔
                            (∀ v₂ < n0, CellP (q1 16 - p vPS) (q2 17 - p vPS) (q3 18) v₂) := by
                          rw [hq3_16 0 (by decide), hq3_16 1 (by decide), hp0, hp1]
                          exact ⟨fun h v₂ hv₂ => h v₂ (Nat.zero_le _) hv₂, fun h v₂ _ hv₂ => h v₂ hv₂⟩
                        have htb4 : 4 * s.length + 3 + (q3 1 - q3 0) * (100 * (s.length + 1) ^ 2 + 3) ≤ 400 * (s.length + 1) ^ 3 := by
                          have : q3 1 - q3 0 ≤ s.length := by have := hq3L 1; omega
                          exact mul_poly2_le this (by decide)
                        by_cases hP : ∀ v₂ < n0, CellP (q1 16 - p vPS) (q2 17 - p vPS) (q3 18) v₂
                        · rw [if_pos hP]; rw [if_pos (hiff4.mpr hP)] at hL4
                          obtain ⟨t, ht, q', hq'L, hq'K, _, hex⟩ := hL4
                          exact ⟨t, by omega, q', hq'L, fun j hj => hq'K j (by omega), hq'K 18 (by decide), hex⟩
                        · rw [if_neg hP]; rw [if_neg (fun h => hP (hiff4.mp h))] at hL4
                          obtain ⟨t, ht, pout, hex⟩ := hL4; exact ⟨t, by omega, pout, hex⟩)
                    have hiff3 : (∀ v₁, q2 0 ≤ v₁ → v₁ < q2 1 → ∀ v₂ < n0, CellP (q1 16 - p vPS) (q2 17 - p vPS) v₁ v₂) ↔
                        (∀ v₁ < n0, ∀ v₂ < n0, CellP (q1 16 - p vPS) (q2 17 - p vPS) v₁ v₂) := by
                      rw [hq2_16 0 (by decide), hq2_16 1 (by decide), hp0, hp1]
                      exact ⟨fun h v₁ hv₁ => h v₁ (Nat.zero_le _) hv₁, fun h v₁ _ hv₁ => h v₁ hv₁⟩
                    have htb3 : 4 * s.length + 3 + (q2 1 - q2 0) * (400 * (s.length + 1) ^ 3 + 3) ≤ 1500 * (s.length + 1) ^ 4 := by
                      have : q2 1 - q2 0 ≤ s.length := by have := hq2L 1; omega
                      have h1 : s.length + 1 ≤ (s.length + 1) ^ 4 := Nat.le_self_pow (by omega) _
                      have h3 := poly_mono_pow s.length 3 4 (by omega)
                      have hm : (q2 1 - q2 0) * (400 * (s.length + 1) ^ 3 + 3) ≤ (s.length + 1) * (403 * (s.length + 1) ^ 3) := by
                        apply Nat.mul_le_mul (by omega); have : 1 ≤ (s.length + 1) ^ 3 := Nat.one_le_pow 3 _ (by omega); omega
                      have heq : (s.length + 1) * (403 * (s.length + 1) ^ 3) = 403 * (s.length + 1) ^ 4 := by ring
                      omega
                    by_cases hP : ∀ v₁ < n0, ∀ v₂ < n0, CellP (q1 16 - p vPS) (q2 17 - p vPS) v₁ v₂
                    · rw [if_pos hP]; rw [if_pos (hiff3.mpr hP)] at hL3
                      obtain ⟨t, ht, q', hq'L, hq'K, _, hex⟩ := hL3
                      exact ⟨t, by omega, q', hq'L, fun j hj => hq'K j (by omega), hq'K 17 (by decide), hex⟩
                    · rw [if_neg hP]; rw [if_neg (fun h => hP (hiff3.mp h))] at hL3
                      obtain ⟨t, ht, pout, hex⟩ := hL3; exact ⟨t, by omega, pout, hex⟩)
                have hiff2 : (∀ u2Val, q1 vPS ≤ u2Val → u2Val < q1 vPE → ∀ v₁ < n0, ∀ v₂ < n0, CellP (q1 16 - p vPS) (u2Val - p vPS) v₁ v₂) ↔
                    (∀ u₂ < np, ∀ v₁ < n0, ∀ v₂ < n0, CellP (q1 16 - p vPS) u₂ v₁ v₂) := by
                  rw [hq1_16 vPS (by omega), hq1_16 vPE (by omega)]
                  constructor
                  · intro h u₂ hu₂; simpa [Nat.add_sub_cancel_left] using h (p vPS + u₂) (by omega) (by omega)
                  · intro h u2Val h1 h2; exact h (u2Val - p vPS) (by omega)
                have htb2 : 4 * s.length + 3 + (q1 vPE - q1 vPS) * (1500 * (s.length + 1) ^ 4 + 3) ≤ 5000 * (s.length + 1) ^ 5 := by
                  have : q1 vPE - q1 vPS ≤ s.length := by have := hq1L vPE; omega
                  have h1 : s.length + 1 ≤ (s.length + 1) ^ 5 := Nat.le_self_pow (by omega) _
                  have h4 := poly_mono_pow s.length 4 5 (by omega)
                  have hm : (q1 vPE - q1 vPS) * (1500 * (s.length + 1) ^ 4 + 3) ≤ (s.length + 1) * (1503 * (s.length + 1) ^ 4) := by
                    apply Nat.mul_le_mul (by omega); have : 1 ≤ (s.length + 1) ^ 4 := Nat.one_le_pow 4 _ (by omega); omega
                  have heq : (s.length + 1) * (1503 * (s.length + 1) ^ 4) = 1503 * (s.length + 1) ^ 5 := by ring
                  omega
                by_cases hP : ∀ u₂ < np, ∀ v₁ < n0, ∀ v₂ < n0, CellP (q1 16 - p vPS) u₂ v₁ v₂
                · rw [if_pos hP]; rw [if_pos (hiff2.mpr hP)] at hL2
                  obtain ⟨t, ht, q', hq'L, hq'K, _, hex⟩ := hL2
                  exact ⟨t, by omega, q', hq'L, fun j hj => hq'K j (by omega), hq'K 16 (by decide), hex⟩
                · rw [if_neg hP]; rw [if_neg (fun h => hP (hiff2.mp h))] at hL2
                  obtain ⟨t, ht, pout, hex⟩ := hL2; exact ⟨t, by omega, pout, hex⟩)
            have hiff1 : (∀ u1Val, p3 vPS ≤ u1Val → u1Val < p3 vPE → ∀ u₂ < np, ∀ v₁ < n0, ∀ v₂ < n0, CellP (u1Val - p vPS) u₂ v₁ v₂) ↔
                (∀ u₁ < np, ∀ u₂ < np, ∀ v₁ < n0, ∀ v₂ < n0, CellP u₁ u₂ v₁ v₂) := by
              rw [hp3_16 vPS (by omega), hp3_16 vPE (by omega)]
              constructor
              · intro h u₁ hu₁; simpa [Nat.add_sub_cancel_left] using h (p vPS + u₁) (by omega) (by omega)
              · intro h u1Val h1 h2; exact h (u1Val - p vPS) (by omega)
            have htb1 : tr1 + (tr2 + (tr3 + (4 * s.length + 3 + (p3 vPE - p3 vPS) * (5000 * (s.length + 1) ^ 5 + 3)))) ≤ 18000 * (s.length + 1) ^ 6 := by
              have : p3 vPE - p3 vPS ≤ s.length := by have := hp3L vPE; omega
              have h1 : s.length + 1 ≤ (s.length + 1) ^ 6 := Nat.le_self_pow (by omega) _
              have h5 := poly_mono_pow s.length 5 6 (by omega)
              have hm : (p3 vPE - p3 vPS) * (5000 * (s.length + 1) ^ 5 + 3) ≤ (s.length + 1) * (5003 * (s.length + 1) ^ 5) := by
                apply Nat.mul_le_mul (by omega); have : 1 ≤ (s.length + 1) ^ 5 := Nat.one_le_pow 5 _ (by omega); omega
              have heq : (s.length + 1) * (5003 * (s.length + 1) ^ 5) = 5003 * (s.length + 1) ^ 6 := by ring
              omega
            by_cases hP : ∀ u₁ < np, ∀ u₂ < np, ∀ v₁ < n0, ∀ v₂ < n0, CellP u₁ u₂ v₁ v₂
            · have hHom : HomPred strong col n0 m0 np mp y z' := ⟨hm0len, hmplen, hylen, hP⟩
              rw [if_pos hHom]; rw [if_pos (hiff1.mpr hP)] at hL1
              obtain ⟨t, ht, q', _, _, _, hex⟩ := hL1
              exact ⟨_, by omega, q', PMStmt.execs_seq_done hExR1 (PMStmt.execs_seq_done hExR2 (PMStmt.execs_seq_done hExR3 hex))⟩
            · have hnHom : ¬ HomPred strong col n0 m0 np mp y z' := fun h => hP h.2.2.2
              rw [if_neg hnHom]; rw [if_neg (fun h => hP (hiff1.mp h))] at hL1
              obtain ⟨t, ht, pout, hex⟩ := hL1
              exact ⟨_, by omega, pout, PMStmt.execs_seq_reject_right hExR1 (PMStmt.execs_seq_reject_right hExR2 (PMStmt.execs_seq_reject_right hExR3 hex))⟩
          · have hnHom : ¬ HomPred strong col n0 m0 np mp y z' := fun h => hylen h.2.2.1
            rw [if_neg hnHom]; rw [if_neg hylen] at hr3
            obtain ⟨tr3, htr3, pout, hExR3⟩ := hr3
            exact ⟨_, by omega, pout, PMStmt.execs_seq_reject_right hExR1 (PMStmt.execs_seq_reject_right hExR2 (PMStmt.execs_seq_reject_left hExR3))⟩
        · have hnHom : ¬ HomPred strong col n0 m0 np mp y z' := fun h => hmplen h.2.1
          rw [if_neg hnHom]; rw [if_neg hmplen] at hr2
          obtain ⟨tr2, htr2, pout, hExR2⟩ := hr2
          exact ⟨_, by omega, pout, PMStmt.execs_seq_reject_right hExR1 (PMStmt.execs_seq_reject_left hExR2)⟩
      · have hnHom : ¬ HomPred strong col n0 m0 np mp y z' := fun h => hm0len h.1
        rw [if_neg hnHom]; rw [if_neg hm0len] at hr1
        obtain ⟨tr1, htr1, pout, hExR1⟩ := hr1
        exact ⟨_, by omega, pout, PMStmt.execs_seq_reject_left hExR1⟩) s
  exact ⟨haltsWithin_mono _ s (Nat.mul_le_mul_right _ (by omega)) hmain.1, hmain.2⟩

/-! ## Part 9: Combine machines and prove `arrowing_in_pi2` & `strongArrowing_in_pi2`! -/

def M_tri : PointerMachine EncSym (24 + (24 + 24)) :=
  (M_squareCheck 0).and ((M_squareCheck 1).and (M_squareCheck 2))

def M_zCopy (strong isRed col : Bool) : PointerMachine EncSym (24 + (24 + (24 + 24))) :=
  (M_zRowUnique isRed col).and ((M_zRowExists isRed col).and ((M_zColInj isRed col).and (M_zHom strong isRed col)))

def M_checkRel (strong : Bool) :=
  M_format.and
    ((M_tri.compl).or
      ((M_squareCheck 3).and
        (((M_zCopy strong true true).compl).and ((M_zCopy strong false false).compl))))

theorem checkLang_checkRel_in_P (strong : Bool) :
    checkLang₂ (CheckRel strong) ∈ CookPvsNP.P EncSym := by
  have hTri : ∀ s : List EncSym,
      M_tri.HaltsWithin (1000 * (s.length + 1) ^ 4) s ∧
      (M_tri.Accepts s ↔
        ∃ w y z n0 m0 n1 m1 n2 m2,
          FormatDecomp s w y z ∧ ValidTripleDecomp w n0 m0 n1 m1 n2 m2) := by
    intro s
    have h0 := M_squareCheck_spec 0 s
    have h1 := M_squareCheck_spec 1 s
    have h2 := M_squareCheck_spec 2 s
    have h12 := (M_squareCheck 1).and_spec (M_squareCheck 2) s h1.1 h2.1
    have h012 := (M_squareCheck 0).and_spec _ s h0.1 h12.1
    have htb : 200 * (s.length + 1) ^ 4 + 1 + (200 * (s.length + 1) ^ 4 + 1 + 200 * (s.length + 1) ^ 4) ≤ 1000 * (s.length + 1) ^ 4 := by
      have : 1 ≤ (s.length + 1) ^ 4 := Nat.one_le_pow 4 _ (by omega)
      omega
    refine ⟨haltsWithin_mono _ s htb h012.1, ?_⟩
    dsimp only [M_tri]
    rw [h012.2, h12.2, h0.2, h1.2, h2.2]
    constructor
    · rintro ⟨⟨w, y, z, n0, m0, n1, m1, n2, m2, hf0, ht0, hv0⟩,
              ⟨w1, y1, z1, n01, m01, n11, m11, n21, m21, hf1, ht1, hv1⟩,
              ⟨w2, y2, z2, n02, m02, n12, m12, n22, m22, hf2, ht2, hv2⟩⟩
      obtain ⟨rfl, rfl, rfl⟩ := formatDecomp_unique hf0 hf1
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := tripleSyntaxDecomp_unique ht0 ht1
      obtain ⟨rfl, rfl, rfl⟩ := formatDecomp_unique hf0 hf2
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := tripleSyntaxDecomp_unique ht0 ht2
      exact ⟨w, y, z, n0, m0, n1, m1, n2, m2, hf0, ⟨ht0.1, hv0, hv1, hv2⟩⟩
    · rintro ⟨w, y, z, n0, m0, n1, m1, n2, m2, hf, ⟨hw, hv0, hv1, hv2⟩⟩
      have ht : TripleSyntaxDecomp w n0 m0 n1 m1 n2 m2 := ⟨hw, hv0.2.1, hv1.2.1, hv2.2.1⟩
      exact ⟨⟨w, y, z, n0, m0, n1, m1, n2, m2, hf, ht, hv0⟩,
             ⟨w, y, z, n0, m0, n1, m1, n2, m2, hf, ht, hv1⟩,
             ⟨w, y, z, n0, m0, n1, m1, n2, m2, hf, ht, hv2⟩⟩
  have hZCopy : ∀ (isRed col : Bool) (s : List EncSym),
      (M_zCopy strong isRed col).HaltsWithin (25000 * (s.length + 1) ^ 6) s ∧
      ((M_zCopy strong isRed col).Accepts s ↔
        ∃ w y z n0 m0 n1 m1 n2 m2,
          FormatDecomp s w y z ∧ TripleSyntaxDecomp w n0 m0 n1 m1 n2 m2 ∧
          m0.length = n0 * n0 ∧
          (if isRed then m1 else m2).length = (if isRed then n1 else n2) * (if isRed then n1 else n2) ∧
          y.length = n0 * n0 ∧
          ZIsCopy strong n0 m0 (if isRed then n1 else n2) (if isRed then m1 else m2) y col z) := by
    intro isRed col s
    have hu := M_zRowUnique_spec isRed col s
    have he := M_zRowExists_spec isRed col s
    have hc := M_zColInj_spec isRed col s
    have hh := M_zHom_spec strong isRed col s
    have hch := (M_zColInj isRed col).and_spec (M_zHom strong isRed col) s hc.1 hh.1
    have hech := (M_zRowExists isRed col).and_spec _ s he.1 hch.1
    have hall := (M_zRowUnique isRed col).and_spec _ s hu.1 hech.1
    have h46 := poly_mono_pow s.length 4 6 (by omega)
    have h56 := poly_mono_pow s.length 5 6 (by omega)
    have h16 : 1 ≤ (s.length + 1) ^ 6 := Nat.one_le_pow 6 _ (by omega)
    have htb : 1200 * (s.length + 1) ^ 5 + 1 + (1200 * (s.length + 1) ^ 4 + 1 +
        (1200 * (s.length + 1) ^ 5 + 1 + 20000 * (s.length + 1) ^ 6)) ≤ 25000 * (s.length + 1) ^ 6 := by omega
    refine ⟨haltsWithin_mono _ s htb hall.1, ?_⟩
    dsimp only [M_zCopy]
    rw [hall.2, hech.2, hch.2, hu.2, he.2, hc.2, hh.2]
    constructor
    · rintro ⟨⟨w, y, z', n0, m0, n1, m1, n2, m2, hf1, ht1, hzl1, huniq⟩,
              ⟨_, _, _, _, _, _, _, _, _, hf2, ht2, _, hex⟩,
              ⟨_, _, _, _, _, _, _, _, _, hf3, ht3, _, hcinj⟩,
              ⟨_, _, _, _, _, _, _, _, _, hf4, ht4, _, hhom⟩⟩
      obtain ⟨rfl, rfl, hze2⟩ := formatDecomp_unique hf1 hf2; cases hze2
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := tripleSyntaxDecomp_unique ht1 ht2
      obtain ⟨rfl, rfl, hze3⟩ := formatDecomp_unique hf1 hf3; cases hze3
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := tripleSyntaxDecomp_unique ht1 ht3
      obtain ⟨rfl, rfl, hze4⟩ := formatDecomp_unique hf1 hf4; cases hze4
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := tripleSyntaxDecomp_unique ht1 ht4
      refine ⟨w, y, col :: z', n0, m0, n1, m1, n2, m2, hf1, ht1, hhom.1, hhom.2.1, hhom.2.2.1,
              z', rfl, hzl1, fun u hu => ?_, hcinj, hhom.2.2.2⟩
      obtain ⟨v, hv, hmv⟩ := hex u hu
      exact ⟨v, ⟨hv, hmv⟩, fun v' ⟨hv', hmv'⟩ => (huniq u hu v hv v' hv' hmv hmv').symm⟩
    · rintro ⟨w, y, z, n0, m0, n1, m1, n2, m2, hf, ht, hm0l, hmpl, hyl, z', rfl, hzl, hrow, hcinj, hpres⟩
      refine ⟨⟨w, y, z', n0, m0, n1, m1, n2, m2, hf, ht, hzl, fun u hu v₁ hv₁ v₂ hv₂ hm1 hm2 => ?_⟩,
              ⟨w, y, z', n0, m0, n1, m1, n2, m2, hf, ht, hzl, fun u hu => ?_⟩,
              ⟨w, y, z', n0, m0, n1, m1, n2, m2, hf, ht, hzl, hcinj⟩,
              ⟨w, y, z', n0, m0, n1, m1, n2, m2, hf, ht, hzl, hm0l, hmpl, hyl, hpres⟩⟩
      · obtain ⟨v, _, hv_uniq⟩ := hrow u hu
        rw [hv_uniq v₁ ⟨hv₁, hm1⟩, hv_uniq v₂ ⟨hv₂, hm2⟩]
      · obtain ⟨v, ⟨hv, hmv⟩, _⟩ := hrow u hu
        exact ⟨v, hv, hmv⟩
  obtain ⟨d, hd⟩ := poly6_le_pow_add 60000
  apply PointerMachine.inP_of_pointerMachine (M_checkRel strong) (checkLang₂ (CheckRel strong)) d
  · intro s
    have hf := M_format_spec s
    have ht := hTri s
    have hc := M_squareCheck_spec 3 s
    have hzr := hZCopy true true s
    have hzb := hZCopy false false s
    have hzrb := (M_zCopy strong true true).compl.and_spec (M_zCopy strong false false).compl s
      ((M_zCopy strong true true).compl_haltsWithin hzr.1)
      ((M_zCopy strong false false).compl_haltsWithin hzb.1)
    have hrhs := (M_squareCheck 3).and_spec _ s hc.1 hzrb.1
    have hor := M_tri.compl.or_spec _ s (M_tri.compl_haltsWithin ht.1) hrhs.1
    have hall := M_format.and_spec _ s hf.1 hor.1
    have h16 : s.length + 1 ≤ (s.length + 1) ^ 6 := Nat.le_self_pow (by omega) _
    have h46 := poly_mono_pow s.length 4 6 (by omega)
    have h1 : 1 ≤ (s.length + 1) ^ 6 := Nat.one_le_pow 6 _ (by omega)
    have htb : (2 * s.length + 10) + 1 + (1000 * (s.length + 1) ^ 4 + 1 +
        (200 * (s.length + 1) ^ 4 + 1 + (25000 * (s.length + 1) ^ 6 + 1 + 25000 * (s.length + 1) ^ 6))) ≤
        60000 * (s.length + 1) ^ 6 := by omega
    exact haltsWithin_mono _ s (htb.trans (hd s.length)) hall.1
  · intro s
    have hf := M_format_spec s
    have ht := hTri s
    have hc := M_squareCheck_spec 3 s
    have hzr := hZCopy true true s
    have hzb := hZCopy false false s
    have hzrb := (M_zCopy strong true true).compl.and_spec (M_zCopy strong false false).compl s
      ((M_zCopy strong true true).compl_haltsWithin hzr.1)
      ((M_zCopy strong false false).compl_haltsWithin hzb.1)
    have hrhs := (M_squareCheck 3).and_spec _ s hc.1 hzrb.1
    have hor := M_tri.compl.or_spec _ s (M_tri.compl_haltsWithin ht.1) hrhs.1
    have hall := M_format.and_spec _ s hf.1 hor.1
    change s ∈ checkLang₂ (CheckRel strong) ↔ (M_checkRel strong).Accepts s
    dsimp only [M_checkRel]
    rw [hall.2, hf.2, hor.2, M_tri.compl_accepts_iff ht.1, ht.2, hrhs.2, hc.2, hzrb.2,
        (M_zCopy strong true true).compl_accepts_iff hzr.1, hzr.2,
        (M_zCopy strong false false).compl_accepts_iff hzb.1, hzb.2]
    constructor
    · rintro ⟨w, y, z, hR, hfmt⟩
      refine ⟨⟨w, y, z, hfmt⟩, ?_⟩
      by_cases htri : ∃ w' y' z' n0 m0 n1 m1 n2 m2, FormatDecomp s w' y' z' ∧ ValidTripleDecomp w' n0 m0 n1 m1 n2 m2
      · right
        obtain ⟨w', y', z', n0, m0, n1, m1, n2, m2, hfmt', hvtri⟩ := htri
        obtain ⟨rfl, rfl, rfl⟩ := formatDecomp_unique hfmt hfmt'
        obtain ⟨hvc, hnoR, hnoB⟩ := hR n0 m0 n1 m1 n2 m2 hvtri
        have htsyn : TripleSyntaxDecomp w n0 m0 n1 m1 n2 m2 := ⟨hvtri.1, hvtri.2.1.2.1, hvtri.2.2.1.2.1, hvtri.2.2.2.2.1⟩
        refine ⟨⟨w, y, z, n0, m0, n1, m1, n2, m2, hfmt, htsyn, hvc⟩, ?_, ?_⟩
        · rintro ⟨w1, y1, z1, n01, m01, n11, m11, n21, m21, hf1, ht1, _, _, _, hcopy⟩
          obtain ⟨rfl, rfl, rfl⟩ := formatDecomp_unique hfmt hf1
          obtain ⟨hn0, hm0, hn1, hm1, hn2, hm2⟩ := tripleSyntaxDecomp_unique ht1 htsyn
          simp only [↓reduceIte, Bool.false_eq_true, hn0, hm0, hn1, hm1, hn2, hm2] at hcopy
          exact hnoR hcopy
        · rintro ⟨w1, y1, z1, n01, m01, n11, m11, n21, m21, hf1, ht1, _, _, _, hcopy⟩
          obtain ⟨rfl, rfl, rfl⟩ := formatDecomp_unique hfmt hf1
          obtain ⟨hn0, hm0, hn1, hm1, hn2, hm2⟩ := tripleSyntaxDecomp_unique ht1 htsyn
          simp only [↓reduceIte, Bool.false_eq_true, hn0, hm0, hn1, hm1, hn2, hm2] at hcopy
          exact hnoB hcopy
      · exact Or.inl htri
    · rintro ⟨⟨w, y, z, hfmt⟩, hnotTri | ⟨⟨w1, y1, z1, n01, m01, n11, m11, n21, m21, hf1, ht1, hvc1⟩, hnoR, hnoB⟩⟩
      · refine ⟨w, y, z, fun n0 m0 n1 m1 n2 m2 hvtri => (hnotTri ⟨w, y, z, n0, m0, n1, m1, n2, m2, hfmt, hvtri⟩).elim, hfmt⟩
      · obtain ⟨rfl, rfl, rfl⟩ := formatDecomp_unique hfmt hf1
        refine ⟨w, y, z, fun n0 m0 n1 m1 n2 m2 hvtri => ?_, hfmt⟩
        have htsyn : TripleSyntaxDecomp w n0 m0 n1 m1 n2 m2 := ⟨hvtri.1, hvtri.2.1.2.1, hvtri.2.2.1.2.1, hvtri.2.2.2.2.1⟩
        obtain ⟨hn0, hm0, hn1, hm1, hn2, hm2⟩ := tripleSyntaxDecomp_unique htsyn ht1
        simp only [SquareTargetPred] at hvc1
        rw [← hn0] at hvc1
        refine ⟨hvc1, ?_, ?_⟩
        · intro hcopy
          exact hnoR ⟨w, y, z, n0, m0, n1, m1, n2, m2, hfmt, htsyn, hvtri.2.1.1, hvtri.2.2.1.1, hvc1.1, hcopy⟩
        · intro hcopy
          exact hnoB ⟨w, y, z, n0, m0, n1, m1, n2, m2, hfmt, htsyn, hvtri.2.1.1, hvtri.2.2.2.1, hvc1.1, hcopy⟩

end SchaeferGraphRamseyCheck

namespace SchaeferGraphRamsey

theorem arrowing_in_pi2 : arrowingLanguage ∈ Pi2P GraphSymbol :=
  SchaeferGraphRamseyPi2P.arrowing_in_pi2_of_checkLang
    (SchaeferGraphRamseyCheck.checkLang_checkRel_in_P false)

theorem strongArrowing_in_pi2 : strongArrowingLanguage ∈ Pi2P GraphSymbol :=
  SchaeferGraphRamseyPi2P.strongArrowing_in_pi2_of_checkLang
    (SchaeferGraphRamseyCheck.checkLang_checkRel_in_P true)

end SchaeferGraphRamsey

theorem solution : SchaeferGraphRamsey.strongArrowingLanguage ∈ SchaeferGraphRamsey.Pi2P SchaeferGraphRamsey.GraphSymbol :=
  SchaeferGraphRamsey.strongArrowing_in_pi2
