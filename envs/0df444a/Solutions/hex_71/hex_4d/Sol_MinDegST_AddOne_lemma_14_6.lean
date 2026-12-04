-- Prove2me | solution 1 for MinDegST.AddOne.lemma_14_6
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T13:42:51.970337+00:00
-- url     : https://prove2.me/submissions/271316e0-3fd3-43c3-96b8-5bbd0a17aec1

import Mathlib.Tactic
import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt
import Definitions.hex_3b.hex_0b.Def_CongruencyTU_Machine
import Definitions.hex_70.hex_f7.Def_MinDegST_AddOne_Machine
import Definitions.hex_5c.hex_df.Def_MinDegST_RegionProgram
import Mathlib
import Definitions.hex_0f.hex_30.Def_MinDegST_AddOne_Graph
import Definitions.hex_14.hex_aa.Def_MinDegST_AddOne_Molecules
import Definitions.hex_c6.hex_c7.Def_MinDegST_AddOne_Inputs
import Theorems.hex_81.hex_72.Thm_MinDegST_Reg_prog1_spec
import Theorems.hex_23.hex_4d.Thm_MinDegST_Reg_prog2_spec

set_option maxHeartbeats 2000000

section
set_option autoImplicit false

namespace MinDegST.RAM

open Function

theorem bounded_update {V : ℕ} {σ : Regs} (h : Bounded V σ) (d : ℕ) {v : ℤ}
    (hv : v.natAbs ≤ V) : Bounded V (Function.update σ d v) := by
  intro j
  rw [Function.update_apply]
  split_ifs
  · exact hv
  · exact h j

section rules
variable {V : ℕ} {σ : Regs} {Q : ℕ → Regs → Prop}

theorem r_mono {s : Stmt} {Q' : ℕ → Regs → Prop} (h : Runs V s σ Q)
    (hQ : ∀ k σ', Q k σ' → Q' k σ') : Runs V s σ Q' := by
  obtain ⟨k, σ', h1, h2⟩ := h
  exact ⟨k, σ', h1, hQ _ _ h2⟩

end rules

/-! ### Rules for natural-number values -/

section natRules
variable {V : ℕ} {σ : Regs} {Q : ℕ → Regs → Prop}

end natRules

end MinDegST.RAM
end

section
set_option autoImplicit false

namespace MinDegST.RAM
open CongruencyTU MinDegST.AddOne Function

/-! ## The compiler -/

def Stmt.size : Stmt → ℕ
  | .skip => 0
  | .seq s t => s.size + t.size
  | .ifle _ _ s t => s.size + t.size + 2
  | .whilelt _ _ body => body.size + 2
  | _ => 1

/-- Code for a statement placed at absolute address `base`; `jle 0 0` is the unconditional jump. -/
def Stmt.comp : ℕ → Stmt → Program
  | _, .skip => []
  | _, .const d c => [.const d c]
  | _, .copy d s => [.copy d s]
  | _, .add d a b => [.add d a b]
  | _, .sub d a b => [.sub d a b]
  | _, .mul d a b => [.mul d a b]
  | _, .div d a b => [.div d a b]
  | _, .mod d a b => [.mod d a b]
  | _, .load d a => [.load d a]
  | _, .store a s => [.store a s]
  | base, .seq s t => s.comp base ++ t.comp (base + s.size)
  | base, .ifle x y s t =>
      [.jle x y (base + t.size + 2)] ++ t.comp (base + 1) ++
        [.jle 0 0 (base + t.size + 2 + s.size)] ++ s.comp (base + t.size + 2)
  | base, .whilelt x y body =>
      [.jle y x (base + body.size + 2)] ++ body.comp (base + 1) ++ [.jle 0 0 base]

/-- The whole program: the statement, then `halt`. -/
def program (s : Stmt) : Program := s.comp 0 ++ [.halt]

/-! ## Compiler correctness -/

/-- The machine state of a deterministic run. -/
def mk (pc : ℕ) (σ : Regs) (cost : ℕ) : State := ⟨pc, σ, 0, cost, 0, 0⟩

abbrev stepD (P : Program) : State → State := step P noOracle noCoins

/-- From registers `σ` at `pc`, `k` steps reach `σ'` at `pc'`; all registers on the way are
bounded by `V` provided the initial ones are. -/
def Reach (P : Program) (V : ℕ) (pc : ℕ) (σ : Regs) (k : ℕ) (pc' : ℕ) (σ' : Regs) : Prop :=
  Bounded V σ → Bounded V σ' ∧ ∀ c, (stepD P)^[k] (mk pc σ c) = mk pc' σ' (c + k) ∧
    ∀ t ≤ k, Bounded V ((stepD P)^[t] (mk pc σ c)).reg

theorem Reach.refl (P : Program) (V pc : ℕ) (σ : Regs) : Reach P V pc σ 0 pc σ := by
  intro hb
  refine ⟨hb, fun c => ⟨rfl, fun t ht => ?_⟩⟩
  obtain rfl : t = 0 := by omega
  exact hb

theorem Reach.trans {P : Program} {V pc₀ pc₁ pc₂ k₁ k₂ : ℕ} {σ₀ σ₁ σ₂ : Regs}
    (h₁ : Reach P V pc₀ σ₀ k₁ pc₁ σ₁) (h₂ : Reach P V pc₁ σ₁ k₂ pc₂ σ₂) :
    Reach P V pc₀ σ₀ (k₁ + k₂) pc₂ σ₂ := by
  intro hb
  obtain ⟨hb1, h1⟩ := h₁ hb
  obtain ⟨hb2, h2⟩ := h₂ hb1
  refine ⟨hb2, fun c => ?_⟩
  obtain ⟨e1, d1⟩ := h1 c
  obtain ⟨e2, d2⟩ := h2 (c + k₁)
  refine ⟨?_, fun t ht => ?_⟩
  · rw [add_comm k₁ k₂, Function.iterate_add_apply, e1, e2, add_assoc, add_comm k₂ k₁]
  · by_cases h : t ≤ k₁
    · exact d1 t h
    · obtain ⟨u, rfl⟩ : ∃ u, t = u + k₁ := ⟨t - k₁, by omega⟩
      rw [Function.iterate_add_apply, e1]
      exact d2 u (by omega)

theorem Reach.one {P : Program} {V pc pc' : ℕ} {σ σ' : Regs}
    (h : ∀ c, stepD P (mk pc σ c) = mk pc' σ' (c + 1))
    (hb' : Bounded V σ → Bounded V σ') : Reach P V pc σ 1 pc' σ' := by
  intro hb
  refine ⟨hb' hb, fun c => ⟨by simpa using h c, fun t ht => ?_⟩⟩
  rcases t with _ | t
  · exact hb
  · obtain rfl : t = 0 := by omega
    simp only [zero_add, Function.iterate_one, h c]
    exact hb' hb

theorem comp_length (s : Stmt) : ∀ base, (s.comp base).length = s.size := by
  induction s with
  | seq s t ihs iht => intro base; simp [Stmt.comp, Stmt.size, ihs, iht]
  | ifle x y s t ihs iht => intro base; simp [Stmt.comp, Stmt.size, ihs, iht]; omega
  | whilelt x y body ih => intro base; simp [Stmt.comp, Stmt.size, ih]
  | _ => intro base; simp [Stmt.comp, Stmt.size]

theorem get_head {P pre post l : Program} {base : ℕ} {ins : Instr}
    (hP : P = pre ++ (ins :: l) ++ post) (hpre : pre.length = base) : P[base]? = some ins := by
  subst hP hpre
  rw [List.append_assoc, List.getElem?_append_right (le_refl _)]
  simp

/-- One data instruction. -/
theorem reach_ins {P pre post : Program} {base d : ℕ} {ins : Instr} {V : ℕ} {σ : Regs} {v : ℤ}
    (hP : P = pre ++ [ins] ++ post) (hpre : pre.length = base)
    (hstep : ∀ c, P[base]? = some ins →
      stepD P (mk base σ c) = (mk base σ c).setNext d v)
    (hv : Bounded V σ → v.natAbs ≤ V) :
    Reach P V base σ 1 (base + 1) (Function.update σ d v) := by
  refine Reach.one (fun c => ?_) (fun hb => bounded_update hb d (hv hb))
  rw [hstep c (get_head hP hpre)]
  rfl

/-- One conditional jump. -/
theorem reach_jle {P : Program} {V base a b target : ℕ} {σ : Regs}
    (h : P[base]? = some (.jle a b target)) :
    Reach P V base σ 1 (if σ a ≤ σ b then target else base + 1) σ := by
  refine Reach.one (fun c => ?_) id
  simp [stepD, step, mk, h]
  congr

theorem sim {V : ℕ} {P : Program} {s : Stmt} {σ σ' : Regs} {k : ℕ} (h : Exec V s σ k σ') :
    ∀ (base : ℕ) (pre post : Program), P = pre ++ s.comp base ++ post →
      pre.length = base → Reach P V base σ k (base + s.size) σ' := by
  induction h with
  | skip σ => intro base pre post _ _; exact Reach.refl _ _ _ _
  | const d c σ hv =>
    intro base pre post hP hpre
    exact reach_ins hP hpre (fun c' h => by simp [stepD, step, mk, h]) (fun _ => hv)
  | copy d s σ =>
    intro base pre post hP hpre
    exact reach_ins hP hpre (fun c' h => by simp [stepD, step, mk, h]) (fun hb => hb s)
  | add d a b σ hv =>
    intro base pre post hP hpre
    exact reach_ins hP hpre (fun c' h => by simp [stepD, step, mk, h]) (fun _ => hv)
  | sub d a b σ hv =>
    intro base pre post hP hpre
    exact reach_ins hP hpre (fun c' h => by simp [stepD, step, mk, h]) (fun _ => hv)
  | mul d a b σ hv =>
    intro base pre post hP hpre
    exact reach_ins hP hpre (fun c' h => by simp [stepD, step, mk, h]) (fun _ => hv)
  | div d a b σ hv =>
    intro base pre post hP hpre
    exact reach_ins hP hpre (fun c' h => by simp [stepD, step, mk, h]) (fun _ => hv)
  | mod d a b σ hv =>
    intro base pre post hP hpre
    exact reach_ins hP hpre (fun c' h => by simp [stepD, step, mk, h]) (fun _ => hv)
  | load d a σ =>
    intro base pre post hP hpre
    exact reach_ins hP hpre (fun c' h => by simp [stepD, step, mk, h]) (fun hb => hb _)
  | store a s σ =>
    intro base pre post hP hpre
    exact reach_ins hP hpre (fun c' h => by simp [stepD, step, mk, h]) (fun hb => hb s)
  | seq s t σ σ₁ σ₂ k₁ k₂ _ _ ihs iht =>
    intro base pre post hP hpre
    have h1 := ihs base pre (t.comp (base + s.size) ++ post)
      (by rw [hP]; simp [Stmt.comp]) hpre
    have h2 := iht (base + s.size) (pre ++ s.comp base) post
      (by rw [hP]; simp [Stmt.comp]) (by simp [hpre, comp_length])
    simpa [Stmt.size, add_assoc] using h1.trans h2
  | ifle_t x y s t σ σ' k hle _ ihs =>
    intro base pre post hP hpre
    have hP0 : P = pre ++ (Instr.jle x y (base + t.size + 2) :: (t.comp (base + 1) ++
        [Instr.jle 0 0 (base + t.size + 2 + s.size)] ++ s.comp (base + t.size + 2))) ++
        post := by rw [hP]; simp [Stmt.comp]
    have h0 : Reach P V base σ 1 (base + t.size + 2) σ := by
      have := reach_jle (V := V) (σ := σ) (get_head hP0 hpre)
      rwa [if_pos hle] at this
    have h1 := ihs (base + t.size + 2)
      (pre ++ [Instr.jle x y (base + t.size + 2)] ++ t.comp (base + 1) ++
        [Instr.jle 0 0 (base + t.size + 2 + s.size)]) post
      (by rw [hP]; simp [Stmt.comp]) (by simp [hpre, comp_length]; omega)
    have := h0.trans h1
    rw [show 1 + k = k + 1 by omega] at this
    rwa [show base + (Stmt.ifle x y s t).size = base + t.size + 2 + s.size by
      simp [Stmt.size]; omega]
  | ifle_f x y s t σ σ' k hle _ iht =>
    intro base pre post hP hpre
    have hP0 : P = pre ++ (Instr.jle x y (base + t.size + 2) :: (t.comp (base + 1) ++
        [Instr.jle 0 0 (base + t.size + 2 + s.size)] ++ s.comp (base + t.size + 2))) ++
        post := by rw [hP]; simp [Stmt.comp]
    have h0 : Reach P V base σ 1 (base + 1) σ := by
      have := reach_jle (V := V) (σ := σ) (get_head hP0 hpre)
      rwa [if_neg hle] at this
    have h1 := iht (base + 1) (pre ++ [Instr.jle x y (base + t.size + 2)])
      ([Instr.jle 0 0 (base + t.size + 2 + s.size)] ++ s.comp (base + t.size + 2) ++ post)
      (by rw [hP]; simp [Stmt.comp]) (by simp [hpre])
    have hP2 : P = (pre ++ [Instr.jle x y (base + t.size + 2)] ++ t.comp (base + 1)) ++
        (Instr.jle 0 0 (base + t.size + 2 + s.size) :: s.comp (base + t.size + 2)) ++
        post := by
      rw [hP]; simp [Stmt.comp]
    have hl2 : (pre ++ [Instr.jle x y (base + t.size + 2)] ++ t.comp (base + 1)).length =
        base + 1 + t.size := by simp [hpre, comp_length]; omega
    have h2 : Reach P V (base + 1 + t.size) σ' 1 (base + (Stmt.ifle x y s t).size) σ' := by
      have := reach_jle (V := V) (σ := σ') (get_head hP2 hl2)
      rw [if_pos (le_refl (σ' 0))] at this
      rwa [show base + (Stmt.ifle x y s t).size = base + t.size + 2 + s.size by
        simp [Stmt.size]; omega]
    have := (h0.trans h1).trans h2
    rwa [show 1 + k + 1 = k + 2 by omega] at this
  | while_done x y body σ hlt =>
    intro base pre post hP hpre
    have hP0 : P = pre ++ (Instr.jle y x (base + body.size + 2) :: (body.comp (base + 1) ++
        [Instr.jle 0 0 base])) ++ post := by rw [hP]; simp [Stmt.comp]
    have := reach_jle (V := V) (σ := σ) (get_head hP0 hpre)
    rw [if_pos (not_lt.mp hlt)] at this
    rwa [show base + (Stmt.whilelt x y body).size = base + body.size + 2 by
      simp [Stmt.size]; omega]
  | while_step x y body σ σ₁ σ₂ k₁ k₂ hlt _ _ ihb ihr =>
    intro base pre post hP hpre
    have hP0 : P = pre ++ (Instr.jle y x (base + body.size + 2) :: (body.comp (base + 1) ++
        [Instr.jle 0 0 base])) ++ post := by rw [hP]; simp [Stmt.comp]
    have h0 : Reach P V base σ 1 (base + 1) σ := by
      have := reach_jle (V := V) (σ := σ) (get_head hP0 hpre)
      rwa [if_neg (not_le.mpr hlt)] at this
    have h1 := ihb (base + 1) (pre ++ [Instr.jle y x (base + body.size + 2)])
      ([Instr.jle 0 0 base] ++ post) (by rw [hP]; simp [Stmt.comp]) (by simp [hpre])
    have hP2 : P = (pre ++ [Instr.jle y x (base + body.size + 2)] ++ body.comp (base + 1)) ++
        [Instr.jle 0 0 base] ++ post := by
      rw [hP]; simp [Stmt.comp]
    have hl2 : (pre ++ [Instr.jle y x (base + body.size + 2)] ++ body.comp (base + 1)).length =
        base + 1 + body.size := by simp [hpre, comp_length]; omega
    have h2 : Reach P V (base + 1 + body.size) σ₁ 1 base σ₁ := by
      have := reach_jle (V := V) (σ := σ₁) (get_head hP2 hl2)
      rwa [if_pos (le_refl (σ₁ 0))] at this
    have h3 := ihr base pre post hP hpre
    have := ((h0.trans h1).trans h2).trans h3
    rwa [show 1 + k₁ + 1 + k₂ = k₁ + k₂ + 2 by omega] at this

/-- Neither coins nor queries occur in compiled code. -/
theorem comp_det (s : Stmt) : ∀ base, ∀ i ∈ s.comp base,
    (∀ d, i ≠ .coin d) ∧ ∀ a, i ≠ .query a := by
  induction s with
  | skip => intro base i hi; simp [Stmt.comp] at hi
  | seq s t ihs iht =>
    intro base i hi
    simp only [Stmt.comp, List.mem_append] at hi
    rcases hi with hi | hi
    · exact ihs _ i hi
    · exact iht _ i hi
  | ifle x y s t ihs iht =>
    intro base i hi
    simp only [Stmt.comp, List.mem_append, List.mem_singleton] at hi
    rcases hi with ((hi | hi) | hi) | hi
    · subst hi; simp
    · exact iht _ i hi
    · subst hi; simp
    · exact ihs _ i hi
  | whilelt x y body ih =>
    intro base i hi
    simp only [Stmt.comp, List.mem_append, List.mem_singleton] at hi
    rcases hi with (hi | hi) | hi
    · subst hi; simp
    · exact ih _ i hi
    · subst hi; simp
  | _ =>
    intro base i hi
    simp [Stmt.comp] at hi
    subst hi
    simp

theorem program_det (s : Stmt) :
    (∀ d, Instr.coin d ∉ program s) ∧ ∀ a, Instr.query a ∉ program s := by
  have key : ∀ i ∈ program s, (∀ d, i ≠ .coin d) ∧ ∀ a, i ≠ .query a := by
    intro i hi
    simp only [program, List.mem_append, List.mem_singleton] at hi
    rcases hi with hi | hi
    · exact comp_det s 0 i hi
    · subst hi; simp
  exact ⟨fun d h => (key _ h).1 d rfl, fun a h => (key _ h).2 a rfl⟩

theorem run_eq_iterate (P : Program) (I : List ℤ) (t : ℕ) :
    run P noOracle noCoins I t = (stepD P)^[t] (initState I) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ← ih]; rfl

/-- **Compiler correctness.** A terminating execution of cost `k` from the input registers is a
machine run that is halted after `k` steps with cost `k` and the same registers, and every register
at every step of the (infinite) run is bounded by `V`. -/
theorem program_correct {V k : ℕ} {s : Stmt} {I : List ℤ} {σ' : Regs}
    (hb : Bounded V (initState I).reg) (h : Exec V s (initState I).reg k σ') :
    isHalted (program s) (run (program s) noOracle noCoins I k) = true ∧
      (run (program s) noOracle noCoins I k).cost = k ∧
      (run (program s) noOracle noCoins I k).reg = σ' ∧
      ∀ t j, ((run (program s) noOracle noCoins I t).reg j).natAbs ≤ V := by
  have hR := sim (P := program s) h 0 [] [.halt] (by simp [program]) rfl
  obtain ⟨_, h1⟩ := hR hb
  obtain ⟨he, hd⟩ := h1 0
  have hinit : initState I = mk 0 (initState I).reg 0 := rfl
  have hk : run (program s) noOracle noCoins I k = mk s.size σ' k := by
    rw [run_eq_iterate, hinit, he]; simp
  have hhalt : (program s)[s.size]? = some .halt := by
    rw [program, List.getElem?_append_right (by rw [comp_length])]
    simp [comp_length]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hk]; simp [isHalted, mk, hhalt]
  · rw [hk]; rfl
  · rw [hk]; rfl
  · intro t j
    by_cases ht : t ≤ k
    · rw [run_eq_iterate, hinit]; exact hd t ht j
    · have hfix : ∀ u, (stepD (program s))^[u] (mk s.size σ' k) = mk s.size σ' k := by
        intro u
        refine Function.iterate_fixed ?_ u
        simp [stepD, step, mk, hhalt]
      obtain ⟨u, rfl⟩ : ∃ u, t = u + k := ⟨t - k, by omega⟩
      rw [run_eq_iterate, Function.iterate_add_apply, ← run_eq_iterate _ _ k, hk, hfix]
      have := hd k le_rfl
      rw [he] at this
      exact this j

def outputRegs (σ : Regs) : List ℤ := readBlock σ 0 (σ 0).toNat

theorem outputRegs_eq {σ : Regs} {l : List ℤ} (h0 : σ 0 = l.length)
    (h : ∀ i (hi : i < l.length), σ (i + 1) = l[i]) : outputRegs σ = l := by
  unfold outputRegs readBlock
  rw [h0, Int.toNat_natCast]
  refine List.ext_getElem (by simp) (fun i h1 h2 => ?_)
  simp only [List.getElem_map, List.getElem_range, zero_add]
  rw [add_comm]
  exact h i h2

/-- The initial registers of an input of natural numbers below `M` are bounded. -/
theorem bounded_init {V : ℕ} (I : List ℤ) (hL : I.length ≤ V) (h : ∀ z ∈ I, z.natAbs ≤ V) :
    Bounded V (initState I).reg := by
  intro j
  simp only [initState]
  split_ifs
  · simpa using hL
  · rw [List.getD_eq_getElem?_getD]
    cases hj : I[j - 1]? with
    | none => simp
    | some z => exact h z (List.mem_of_getElem? hj)

/-- A value bounded by `C · (scale + 2)` fits in a word of width `Nat.size C + 1`. -/
theorem size_le_word {v C scale : ℕ} (h : v ≤ C * (scale + 2)) :
    Nat.size v ≤ (Nat.size C + 1) * (1 + Nat.log2 (2 + scale)) := by
  have h1 : scale + 2 < 2 ^ (Nat.log2 (2 + scale) + 1) := by
    rw [add_comm scale 2, Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by norm_num) _
  have h2 : C < 2 ^ Nat.size C := Nat.lt_size_self C
  have h3 : v < 2 ^ (Nat.size C + (Nat.log2 (2 + scale) + 1)) := by
    rw [pow_add]
    exact lt_of_le_of_lt h (Nat.mul_lt_mul'' h2 h1)
  refine le_trans (Nat.size_le.mpr h3) ?_
  have : (Nat.size C + 1) * (1 + Nat.log2 (2 + scale)) =
      Nat.size C + (Nat.log2 (2 + scale) + 1) + Nat.size C * Nat.log2 (2 + scale) := by ring
  omega

/-- **Packaging.** From a `Runs` statement about `s` on the input registers to the mission's
`WordBounded` and `HaltsWithin` for the compiled program. -/
theorem haltsWithin_of_runs {V : ℕ} {s : Stmt} {I : List ℤ} {C scale : ℕ} {Bd : ℝ}
    {Good : List ℤ → Prop} (hb : Bounded V (initState I).reg) (hV : V ≤ C * (scale + 2))
    (h : Runs V s (initState I).reg (fun k σ' => (k : ℝ) ≤ Bd ∧ Good (outputRegs σ'))) :
    WordBounded (program s) I (Nat.size C + 1) scale ∧ HaltsWithin (program s) I Bd Good := by
  obtain ⟨k, σ', hex, hk, hg⟩ := h
  obtain ⟨hh, hc, hr, hbd⟩ := program_correct hb hex
  refine ⟨fun t j => size_le_word (le_trans (hbd t j) hV), k, hh, ?_, ?_⟩
  · rw [hc]; exact hk
  · have : outputOf (run (program s) noOracle noCoins I k) = outputRegs σ' := by
      unfold outputOf outputRegs; rw [hr]
    rw [this]; exact hg

theorem deterministic_program (s : Stmt) : Deterministic (program s) := program_det s

end MinDegST.RAM
end

section
/-! The abstract model of the region procedure on a rooted tree: connected node sets, the merge
step, and the union-find state with union by size. -/

set_option autoImplicit false

namespace MinDegST.Reg

open Function

/-! ## Rooted trees -/

/-! ## The merge step -/

/-! ## The family of classes -/

/-! ## The union-find state -/

section uf
variable {T cov : Finset ℕ} {pr up rep sz top : ℕ → ℕ}

end uf

/-! ## Ancestors, and the parent of the deeper top -/

section anc
variable {T S : Finset ℕ} {r : ℕ} {pr dep : ℕ → ℕ}

end anc

/-! ## One merge step from the invariant of the merge loop -/

end MinDegST.Reg
end

section
set_option autoImplicit false

namespace MinDegST.Reg

open MinDegST.RAM Function

theorem eadj_snoc (es : List (ℕ × ℕ)) (e : ℕ × ℕ) : eadj (es ++ [e]) = addEdge (eadj es) e := by
  simp [eadj]

theorem pairs_length (es : List (ℕ × ℕ)) : (pairs es).length = 2 * es.length := by
  induction es with
  | nil => rfl
  | cons e t ih =>
    simp only [pairs, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
      at ih ⊢
    omega

theorem recs_length (dF : ℕ → ℕ) (nb : ℕ → List ℕ) (l : List ℕ) :
    (l.flatMap (rec1 dF nb)).length = 3 * l.length + (l.map fun v => (nb v).length).sum := by
  induction l with
  | nil => rfl
  | cons v t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.map_cons,
      List.sum_cons, rec1] at ih ⊢
    omega

theorem mem_eadj (es : List (ℕ × ℕ)) (v w : ℕ) : w ∈ eadj es v ↔ (v, w) ∈ es ∨ (w, v) ∈ es := by
  induction es using List.reverseRecOn with
  | nil => simp [eadj]
  | append_singleton es e ih =>
    have step : ∀ (g : ℕ → List ℕ) (x y v w : ℕ), w ∈ add1 g x y v ↔ (v = x ∧ w = y) ∨ w ∈ g v := by
      intro g x y v w
      unfold add1
      by_cases h : v = x
      · subst h; simp
      · simp [h]
    obtain ⟨a, b⟩ := e
    rw [eadj_snoc]
    unfold addEdge
    rw [step, step, ih]
    simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq]
    tauto

theorem triples_length (ms : List (ℕ × ℕ × ℕ)) : (triples ms).length = 3 * ms.length := by
  induction ms with
  | nil => rfl
  | cons e t ih =>
    simp only [triples, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
      at ih ⊢
    omega

theorem add1_length (g : ℕ → List ℕ) (x w v : ℕ) :
    (add1 g x w v).length = (g v).length + (if v = x then 1 else 0) := by
  by_cases h : v = x
  · subst h; simp [add1]
  · simp [add1, h]

theorem sum_card_le {n N : ℕ} (T : ℕ → Finset ℕ) (hlt : ∀ j < N, ∀ v ∈ T j, v < n)
    (hd : ∀ i < N, ∀ j < N, i ≠ j → Disjoint (T i) (T j)) :
    ∑ j ∈ Finset.range N, (T j).card ≤ n := by
  rw [← Finset.card_biUnion (fun i hi j hj h =>
    hd i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj) h)]
  have : (Finset.range N).biUnion T ⊆ Finset.range n := by
    intro v hv
    obtain ⟨j, hj, hvj⟩ := Finset.mem_biUnion.1 hv
    exact Finset.mem_range.2 (hlt j (Finset.mem_range.1 hj) v hvj)
  simpa using Finset.card_le_card this

end MinDegST.Reg
end

section
/-! Relating the abstract model on natural numbers to the region procedure of the mission. -/

set_option autoImplicit false

open Classical

namespace MinDegST.Reg

open MinDegST.AddOne SimpleGraph

variable {n : ℕ}

/-! ## Connected sets of a forest -/

def FConn (F : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ∃ p : F.Walk u v, ∀ a ∈ p.support, a ∈ S

lemma mem_pathVerts {F : SimpleGraph (Fin n)} {x y v : Fin n} :
    v ∈ pathVerts F x y ↔ ∃ p : F.Walk x y, p.IsPath ∧ v ∈ p.support := by
  simp [pathVerts]

lemma path_sub_walk {F : SimpleGraph (Fin n)} (hF : F.IsAcyclic) {u v : Fin n}
    {p q : F.Walk u v} (hp : p.IsPath) : ∀ a ∈ p.support, a ∈ q.support := by
  intro a ha
  have h : (⟨p, hp⟩ : F.Path u v) = q.toPath := hF.path_unique _ _
  have h' : p = (q.toPath : F.Walk u v) := congrArg Subtype.val h
  rw [h'] at ha
  exact SimpleGraph.Walk.support_toPath_subset q ha

lemma walk_eq {F : SimpleGraph (Fin n)} (hF : F.IsAcyclic) {u v : Fin n}
    {p q : F.Walk u v} (hp : p.IsPath) (hq : q.IsPath) : p = q :=
  congrArg Subtype.val (hF.path_unique ⟨p, hp⟩ ⟨q, hq⟩)

lemma pathVerts_sub_conn {F : SimpleGraph (Fin n)} (hF : F.IsAcyclic) {S : Finset (Fin n)}
    (hS : FConn F S) {u v : Fin n} (hu : u ∈ S) (hv : v ∈ S) : pathVerts F u v ⊆ S := by
  intro a ha
  obtain ⟨p, hp, hap⟩ := mem_pathVerts.1 ha
  obtain ⟨q, hq⟩ := hS u hu v hv
  exact hq a (path_sub_walk hF hp a hap)

lemma conn_of_center {F : SimpleGraph (Fin n)} {S : Finset (Fin n)} (c : Fin n)
    (h : ∀ u ∈ S, ∃ p : F.Walk u c, ∀ a ∈ p.support, a ∈ S) : FConn F S := by
  intro u hu v hv
  obtain ⟨p, hp⟩ := h u hu
  obtain ⟨q, hq⟩ := h v hv
  refine ⟨p.append q.reverse, fun a ha => ?_⟩
  rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
    List.mem_reverse] at ha
  exact ha.elim (hp a) (hq a)

lemma conn_reach (F H : SimpleGraph (Fin n)) (hHF : H ≤ F) (x : Fin n) (S : Finset (Fin n))
    (hS : ∀ v, v ∈ S ↔ H.Reachable x v) : FConn F S := by
  refine conn_of_center x (fun u hu => ?_)
  obtain ⟨p⟩ := ((hS u).1 hu).symm
  refine ⟨p.mapLe hHF, fun a ha => ?_⟩
  rw [SimpleGraph.Walk.support_mapLe_eq_support] at ha
  exact (hS a).2 (((hS u).1 hu).trans ⟨p.takeUntil a ha⟩)

lemma conn_verts (F : SimpleGraph (Fin n)) (μ : Molecule n) : FConn F (μ.verts F) := by
  cases μ with
  | normal x y =>
    exact conn_reach F (F.deleteEdges {s(x, y)}) (SimpleGraph.deleteEdges_le _) x _
      (fun v => by simp [Molecule.verts])
  | special r =>
    exact conn_reach F F le_rfl r _ (fun v => by simp [Molecule.verts])

lemma conn_pathVerts {F : SimpleGraph (Fin n)} (hF : F.IsAcyclic) (x y : Fin n) :
    FConn F (pathVerts F x y) := by
  intro u hu v hv
  obtain ⟨p, hp, hup⟩ := mem_pathVerts.1 hu
  have hvp : v ∈ p.support := by
    obtain ⟨p', hp', hvp'⟩ := mem_pathVerts.1 hv
    exact path_sub_walk hF hp' v hvp'
  refine ⟨(p.takeUntil u hup).reverse.append (p.takeUntil v hvp), fun a ha => ?_⟩
  refine mem_pathVerts.2 ⟨p, hp, ?_⟩
  rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
    List.mem_reverse] at ha
  rcases ha with ha | ha
  · exact p.support_takeUntil_subset hup ha
  · exact p.support_takeUntil_subset hvp ha

/-! ## Names -/

def valSet (T : Finset (Fin n)) : Finset ℕ := T.image Fin.val

def lift (n : ℕ) (R : Finset ℕ) : Finset (Fin n) := Finset.univ.filter fun v => v.val ∈ R

lemma mem_lift {R : Finset ℕ} {v : Fin n} : v ∈ lift n R ↔ v.val ∈ R := by simp [lift]

lemma mem_valSet {T : Finset (Fin n)} {a : ℕ} : a ∈ valSet T ↔ ∃ v ∈ T, v.val = a := by
  simp [valSet]

lemma val_mem_valSet {T : Finset (Fin n)} {v : Fin n} : v.val ∈ valSet T ↔ v ∈ T := by
  rw [mem_valSet]
  exact ⟨fun ⟨w, hw, e⟩ => Fin.val_injective e ▸ hw, fun h => ⟨v, h, rfl⟩⟩

lemma lt_of_mem_valSet {T : Finset (Fin n)} {a : ℕ} (h : a ∈ valSet T) : a < n := by
  obtain ⟨v, _, rfl⟩ := mem_valSet.1 h
  exact v.isLt

lemma lift_inj {R S : Finset ℕ} (hR : ∀ a ∈ R, a < n) (hS : ∀ a ∈ S, a < n)
    (h : lift n R = lift n S) : R = S := by
  ext a
  constructor
  · intro ha
    have : (⟨a, hR a ha⟩ : Fin n) ∈ lift n R := mem_lift.2 ha
    rw [h] at this
    exact mem_lift.1 this
  · intro ha
    have : (⟨a, hS a ha⟩ : Fin n) ∈ lift n S := mem_lift.2 ha
    rw [← h] at this
    exact mem_lift.1 this

/-! ## Distances from a root in a forest -/

variable {F : SimpleGraph (Fin n)} {r : Fin n}

lemma length_eq_dist (hF : F.IsAcyclic) {v : Fin n} {p : F.Walk r v} (hp : p.IsPath) :
    p.length = F.dist r v := by
  obtain ⟨q, hq, hl⟩ := (show F.Reachable r v from ⟨p⟩).exists_path_of_dist
  rw [walk_eq hF hp hq, hl]

lemma exists_path {v : Fin n} (h : F.Reachable r v) : ∃ p : F.Walk r v, p.IsPath := by
  obtain ⟨p, hp, _⟩ := h.exists_path_of_dist
  exact ⟨p, hp⟩

/-- Along an edge, either one end extends the path to the other. -/
lemma adj_path (hF : F.IsAcyclic) {a b : Fin n} (h : F.Adj a b) {p : F.Walk r b}
    (hp : p.IsPath) (ha : a ∈ p.support) :
    ∃ q : F.Walk r a, q.IsPath ∧ p = q.concat h := by
  refine ⟨p.takeUntil a ha, hp.takeUntil ha, ?_⟩
  have h1 : (p.dropUntil a ha).IsPath := hp.dropUntil ha
  have h2 : (Walk.cons h Walk.nil : F.Walk a b).IsPath := by
    rw [Walk.cons_isPath_iff]
    exact ⟨Walk.IsPath.nil, by simpa using h.ne⟩
  have e := walk_eq hF h1 h2
  conv_lhs => rw [← p.take_spec ha, e]
  rw [Walk.concat_eq_append]

lemma adj_dist (hF : F.IsAcyclic) {a b : Fin n} (h : F.Adj a b) (ha : F.Reachable r a) :
    F.dist r b = F.dist r a + 1 ∨ F.dist r a = F.dist r b + 1 := by
  have hb : F.Reachable r b := ha.trans h.reachable
  obtain ⟨p, hp⟩ := exists_path hb
  by_cases hm : a ∈ p.support
  · obtain ⟨q, hq, e⟩ := adj_path hF h hp hm
    left
    rw [← length_eq_dist hF hp, ← length_eq_dist hF hq, e, Walk.length_concat]
  · right
    have hq : (p.concat h.symm).IsPath := hp.concat hm h.symm
    rw [← length_eq_dist hF hp, ← length_eq_dist hF hq, Walk.length_concat]

lemma par_unique (hF : F.IsAcyclic) {a a' b : Fin n} (h : F.Adj a b) (h' : F.Adj a' b)
    (hr : F.Reachable r a) (hr' : F.Reachable r a') (d : F.dist r a + 1 = F.dist r b)
    (d' : F.dist r a' + 1 = F.dist r b) : a = a' := by
  have hb : F.Reachable r b := hr.trans h.reachable
  obtain ⟨p, hp⟩ := exists_path hb
  have key : ∀ c : Fin n, F.Adj c b → F.Reachable r c → F.dist r c + 1 = F.dist r b →
      c = p.penultimate := by
    intro c hc hrc hd
    by_cases hm : c ∈ p.support
    · obtain ⟨q, _, e⟩ := adj_path hF hc hp hm
      rw [e, Walk.penultimate_concat]
    · have hq : (p.concat hc.symm).IsPath := hp.concat hm hc.symm
      have := length_eq_dist hF hq
      rw [Walk.length_concat, length_eq_dist hF hp] at this
      omega
  rw [key a h hr d, key a' h' hr' d']

/-- Once a path steps away from the root it keeps going away. -/
lemma down_path (hF : F.IsAcyclic) {t : Fin n} : ∀ {v : Fin n} (p : F.Walk v t), p.IsPath →
    F.Reachable r v → ∀ {u : Fin n} (h : F.Adj v u) (q : F.Walk u t), p = .cons h q →
    F.dist r u = F.dist r v + 1 → F.dist r v < F.dist r t := by
  intro v p
  induction p with
  | nil => intro _ _ u h q e; cases e
  | @cons v w t h q ih =>
    intro hp hv u h' q' e hd
    cases e
    rw [Walk.cons_isPath_iff] at hp
    have hw : F.Reachable r w := hv.trans h.reachable
    cases hq : q with
    | nil => omega
    | @cons _ x _ h2 q2 =>
      have hxv : x ≠ v := by
        intro e
        apply hp.2
        rw [hq, ← e, Walk.support_cons]
        exact List.mem_cons_of_mem _ (Walk.start_mem_support _)
      have hx : F.dist r x = F.dist r w + 1 := by
        rcases adj_dist hF h2 hw with c | c
        · exact c
        · exact absurd (par_unique hF h2.symm h (hw.trans h2.reachable) hv c.symm hd.symm) hxv
      have := ih hp.1 hw h2 q2 hq hx
      omega

/-! ## The rooted tree of a connected set -/

/-- The parent of `v` towards the root `r`. -/
noncomputable def par (F : SimpleGraph (Fin n)) (r v : Fin n) : Fin n :=
  if h : ∃ w, F.Adj w v ∧ F.Reachable r w ∧ F.dist r w + 1 = F.dist r v then Classical.choose h
  else v

/-- The parent code: the root gets the code `c`. -/
noncomputable def prF (F : SimpleGraph (Fin n)) (r : Fin n) (c : ℕ) (a : ℕ) : ℕ :=
  if h : a < n then (if (⟨a, h⟩ : Fin n) = r then c else (par F r ⟨a, h⟩).val + 1) else 0

noncomputable def depF (F : SimpleGraph (Fin n)) (r : Fin n) (a : ℕ) : ℕ :=
  if h : a < n then F.dist r ⟨a, h⟩ else 0

noncomputable def pathF (F : SimpleGraph (Fin n)) (x y : ℕ) : Finset ℕ :=
  if h : x < n ∧ y < n then valSet (pathVerts F ⟨x, h.1⟩ ⟨y, h.2⟩) else ∅

lemma prF_val (c : ℕ) (v : Fin n) : prF F r c v.val = if v = r then c else (par F r v).val + 1 := by
  simp [prF, v.isLt]

lemma depF_val (v : Fin n) : depF F r v.val = F.dist r v := by simp [depF, v.isLt]

lemma pathF_val (x y : Fin n) : pathF F x.val y.val = valSet (pathVerts F x y) := by
  simp [pathF, x.isLt, y.isLt]

lemma par_eq (hF : F.IsAcyclic) {v w : Fin n} (h : F.Adj w v) (hw : F.Reachable r w)
    (d : F.dist r w + 1 = F.dist r v) : par F r v = w := by
  have he : ∃ w, F.Adj w v ∧ F.Reachable r w ∧ F.dist r w + 1 = F.dist r v := ⟨w, h, hw, d⟩
  unfold par
  rw [dif_pos he]
  obtain ⟨a1, a2, a3⟩ := Classical.choose_spec he
  exact par_unique hF a1 h a2 hw a3 d

/-- A connected set `T` containing the root, with the root's code `c` pointing outside `T`. -/
structure Tree (F : SimpleGraph (Fin n)) (T : Finset (Fin n)) (r : Fin n) (c : ℕ) : Prop where
  acyc : F.IsAcyclic
  conn : FConn F T
  mem : r ∈ T
  code : c = 0 ∨ ∃ y : Fin n, y ∉ T ∧ c = y.val + 1

namespace Tree

variable {T : Finset (Fin n)} {c : ℕ}

lemma reach (h : Tree F T r c) {v : Fin n} (hv : v ∈ T) : F.Reachable r v := by
  obtain ⟨p, _⟩ := h.conn r h.mem v hv
  exact ⟨p⟩

lemma parent (h : Tree F T r c) {v : Fin n} (hv : v ∈ T) (hne : v ≠ r) :
    ∃ w ∈ T, F.Adj w v ∧ F.dist r w + 1 = F.dist r v ∧ par F r v = w := by
  obtain ⟨q, hq⟩ := h.conn r h.mem v hv
  have hp : (q.toPath : F.Walk r v).IsPath := q.toPath.2
  have hnil : ¬ (q.toPath : F.Walk r v).Nil := fun e => hne e.eq.symm
  have hadj := Walk.adj_penultimate hnil
  have hwm : (q.toPath : F.Walk r v).penultimate ∈ (q.toPath : F.Walk r v).support :=
    Walk.getVert_mem_support _ _
  obtain ⟨q', hq', e⟩ := adj_path h.acyc hadj hp hwm
  have hwT : (q.toPath : F.Walk r v).penultimate ∈ T :=
    hq _ (Walk.support_toPath_subset q hwm)
  have hd : F.dist r (q.toPath : F.Walk r v).penultimate + 1 = F.dist r v := by
    rw [← length_eq_dist h.acyc hq', ← length_eq_dist h.acyc hp]
    conv_rhs => rw [e]
    rw [Walk.length_concat]
  exact ⟨_, hwT, hadj, hd, par_eq h.acyc hadj (h.reach hwT) hd⟩

lemma dist_lt (h : Tree F T r c) {v : Fin n} (hv : v ∈ T) : F.dist r v < n := by
  obtain ⟨p, hp⟩ := exists_path (h.reach hv)
  rw [← length_eq_dist h.acyc hp]
  simpa using hp.length_lt

lemma pr_le (h : Tree F T r c) (hc : c ≤ n) {a : ℕ} (ha : a ∈ valSet T) : prF F r c a ≤ n := by
  obtain ⟨v, _, rfl⟩ := mem_valSet.1 ha
  rw [prF_val]
  split_ifs
  · exact hc
  · exact (par F r v).isLt

lemma dep_le (h : Tree F T r c) {a : ℕ} (ha : a ∈ valSet T) : depF F r a ≤ n := by
  obtain ⟨v, hv, rfl⟩ := mem_valSet.1 ha
  rw [depF_val]
  exact (h.dist_lt hv).le

lemma rooted (h : Tree F T r c) : IsRooted (valSet T) r.val (prF F r c) (depF F r) := by
  refine ⟨val_mem_valSet.2 h.mem, by rw [depF_val, SimpleGraph.dist_self], ?_, ?_⟩
  · rw [prF_val, if_pos rfl]
    rcases h.code with e | ⟨y, hy, e⟩
    · exact Or.inl e
    · exact Or.inr ⟨y.val, fun m => hy (val_mem_valSet.1 m), e⟩
  · intro a ha hne
    obtain ⟨v, hv, rfl⟩ := mem_valSet.1 ha
    have hvr : v ≠ r := fun e => hne (by rw [e])
    obtain ⟨w, hw, _, hd, hp⟩ := h.parent hv hvr
    refine ⟨w.val, val_mem_valSet.2 hw, ?_, ?_⟩
    · rw [prF_val, if_neg hvr, hp]
    · rw [depF_val, depF_val, hd]

/-- A connected subset of `T` is connected in the rooted tree. -/
lemma conn_of_fconn (h : Tree F T r c) {S : Finset (Fin n)} (hS : S ⊆ T) (hc : FConn F S)
    (hne : S.Nonempty) : Conn (prF F r c) (valSet S) := by
  obtain ⟨t, ht, hmin⟩ := S.exists_min_image (fun v => F.dist r v) hne
  refine ⟨t.val, val_mem_valSet.2 ht, fun a ha hat => ?_⟩
  obtain ⟨v, hv, rfl⟩ := mem_valSet.1 ha
  have hvt : v ≠ t := fun e => hat (by rw [e])
  obtain ⟨q, hq⟩ := hc v hv t ht
  have hp : (q.toPath : F.Walk v t).IsPath := q.toPath.2
  have hsub : ∀ a ∈ (q.toPath : F.Walk v t).support, a ∈ S := fun a ha =>
    hq a (Walk.support_toPath_subset q ha)
  have hrv := h.reach (hS hv)
  cases e : (q.toPath : F.Walk v t) with
  | nil => exact absurd rfl hvt
  | @cons _ u _ hadj q' =>
    have huS : u ∈ S := hsub u (by rw [e, Walk.support_cons]; simp)
    rcases adj_dist h.acyc hadj hrv with d | d
    · have := down_path h.acyc _ hp hrv hadj q' e d
      have := hmin v hv
      omega
    · have hvr : v ≠ r := fun e => by
        rw [e, SimpleGraph.dist_self] at d
        omega
      refine ⟨u.val, val_mem_valSet.2 huS, ?_⟩
      rw [prF_val, if_neg hvr, par_eq h.acyc hadj.symm (h.reach (hS huS)) d.symm]

/-- A subset of `T` that is connected in the rooted tree is connected. -/
lemma fconn_of_conn (h : Tree F T r c) {S : Finset (Fin n)} (hS : S ⊆ T)
    (hc : Conn (prF F r c) (valSet S)) : FConn F S := by
  obtain ⟨t, ht, hpar⟩ := hc
  obtain ⟨t', ht', rfl⟩ := mem_valSet.1 ht
  refine conn_of_center t' (fun u => ?_)
  induction hd : F.dist r u using Nat.strong_induction_on generalizing u with
  | _ d ih =>
    intro hu
    by_cases hut : u = t'
    · subst hut
      exact ⟨Walk.nil, by simpa using hu⟩
    · obtain ⟨p, hp, e⟩ := hpar u.val (val_mem_valSet.2 hu)
        (fun e => hut (Fin.val_injective e))
      obtain ⟨w, hw, rfl⟩ := mem_valSet.1 hp
      have hur : u ≠ r := by
        intro eur
        rw [prF_val, if_pos eur] at e
        rcases h.code with c0 | ⟨y, hy, cy⟩
        · omega
        · have : y = w := Fin.val_injective (by omega)
          exact hy (this ▸ hS hw)
      obtain ⟨w', _, hadj, hdist, hpe⟩ := h.parent (hS hu) hur
      rw [prF_val, if_neg hur, hpe] at e
      have : w' = w := Fin.val_injective (by omega)
      subst this
      obtain ⟨q, hq⟩ := ih (F.dist r w') (by omega) w' rfl hw
      refine ⟨.cons hadj.symm q, fun a ha => ?_⟩
      rw [Walk.support_cons] at ha
      rcases List.mem_cons.1 ha with rfl | ha
      · exact hu
      · exact hq a ha

lemma pathFun (h : Tree F T r c) : IsPathFun (valSet T) (prF F r c) (pathF F) := by
  have ends : ∀ x ∈ T, ∀ y ∈ T, x ∈ pathVerts F x y ∧ y ∈ pathVerts F x y := by
    intro x hx y hy
    obtain ⟨q, _⟩ := h.conn x hx y hy
    exact ⟨mem_pathVerts.2 ⟨q.toPath, q.toPath.2, Walk.start_mem_support _⟩,
      mem_pathVerts.2 ⟨q.toPath, q.toPath.2, Walk.end_mem_support _⟩⟩
  have sub : ∀ x ∈ T, ∀ y ∈ T, pathVerts F x y ⊆ T := fun x hx y hy =>
    pathVerts_sub_conn h.acyc h.conn hx hy
  refine ⟨fun a ha b hb => ?_, fun a ha b hb => ?_, fun a ha b hb => ?_, fun a ha b hb => ?_,
    fun S hS hc a ha b hb => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := mem_valSet.1 ha
    obtain ⟨y, hy, rfl⟩ := mem_valSet.1 hb
    rw [pathF_val]
    exact h.conn_of_fconn (sub x hx y hy) (conn_pathVerts h.acyc x y) ⟨x, (ends x hx y hy).1⟩
  · obtain ⟨x, hx, rfl⟩ := mem_valSet.1 ha
    obtain ⟨y, hy, rfl⟩ := mem_valSet.1 hb
    rw [pathF_val]
    exact val_mem_valSet.2 (ends x hx y hy).1
  · obtain ⟨x, hx, rfl⟩ := mem_valSet.1 ha
    obtain ⟨y, hy, rfl⟩ := mem_valSet.1 hb
    rw [pathF_val]
    exact val_mem_valSet.2 (ends x hx y hy).2
  · obtain ⟨x, hx, rfl⟩ := mem_valSet.1 ha
    obtain ⟨y, hy, rfl⟩ := mem_valSet.1 hb
    rw [pathF_val]
    exact Finset.image_subset_image (sub x hx y hy)
  · have hST : lift n S ⊆ T := fun v hv => val_mem_valSet.1 (hS (mem_lift.1 hv))
    have hSl : valSet (lift n S) = S := by
      ext z
      rw [mem_valSet]
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact mem_lift.1 hv
      · intro hz
        exact ⟨⟨z, lt_of_mem_valSet (hS hz)⟩, mem_lift.2 hz, rfl⟩
    have hf : FConn F (lift n S) := h.fconn_of_conn hST (by rw [hSl]; exact hc)
    rw [← hSl] at ha hb
    obtain ⟨x, hx, rfl⟩ := mem_valSet.1 ha
    obtain ⟨y, hy, rfl⟩ := mem_valSet.1 hb
    rw [pathF_val]
    conv_rhs => rw [← hSl]
    exact Finset.image_subset_image (pathVerts_sub_conn h.acyc hf hx hy)

/-- The forest neighbours of a node of `T`, inside `T`, read off the parent codes. -/
lemma nbr (h : Tree F T r c) {a : Fin n} (ha : a ∈ T) (w : ℕ) :
    (∃ b ∈ T, b.val = w ∧ F.Adj a b) ↔
      (w ∈ valSet T ∧ prF F r c w = a.val + 1) ∨ (a ≠ r ∧ prF F r c a.val = w + 1) := by
  constructor
  · rintro ⟨b, hb, rfl, hab⟩
    rcases adj_dist h.acyc hab (h.reach ha) with d | d
    · left
      have hbr : b ≠ r := fun e => by rw [e, SimpleGraph.dist_self] at d; omega
      refine ⟨val_mem_valSet.2 hb, ?_⟩
      rw [prF_val, if_neg hbr, par_eq h.acyc hab (h.reach ha) d.symm]
    · right
      have har : a ≠ r := fun e => by rw [e, SimpleGraph.dist_self] at d; omega
      refine ⟨har, ?_⟩
      rw [prF_val, if_neg har, par_eq h.acyc hab.symm (h.reach hb) d.symm]
  · rintro (⟨hw, e⟩ | ⟨har, e⟩)
    · obtain ⟨b, hb, rfl⟩ := mem_valSet.1 hw
      have hbr : b ≠ r := by
        intro ebr
        rw [prF_val, if_pos ebr] at e
        rcases h.code with c0 | ⟨y, hy, cy⟩
        · omega
        · have : y = a := Fin.val_injective (by omega)
          exact hy (this ▸ ha)
      obtain ⟨w', _, hadj, _, hpe⟩ := h.parent hb hbr
      rw [prF_val, if_neg hbr, hpe] at e
      have : w' = a := Fin.val_injective (by omega)
      subst this
      exact ⟨b, hb, rfl, hadj⟩
    · obtain ⟨w', hw', hadj, _, hpe⟩ := h.parent ha har
      rw [prF_val, if_neg har, hpe] at e
      exact ⟨w', hw', by omega, hadj.symm⟩

end Tree

/-! ## Transferring the outcome -/

lemma lift_merged {Q : Finset (Finset ℕ)} {P : Finset ℕ} {PF : Finset (Fin n)}
    (hP : PF = lift n P) (hQ : ∀ R ∈ Q, ∀ a ∈ R, a < n) :
    (∀ R ∈ Q, (lift n R ∩ PF).Nonempty ↔ (R ∩ P).Nonempty) := by
  intro R hR
  subst hP
  constructor
  · rintro ⟨v, hv⟩
    rw [Finset.mem_inter, mem_lift, mem_lift] at hv
    exact ⟨v.val, Finset.mem_inter.2 hv⟩
  · rintro ⟨a, ha⟩
    rw [Finset.mem_inter] at ha
    exact ⟨⟨a, hQ R hR a ha.1⟩,
      Finset.mem_inter.2 ⟨mem_lift.2 ha.1, mem_lift.2 ha.2⟩⟩

lemma outcome_transfer {G F : SimpleGraph (Fin n)} {k : ℕ} {T : Finset (Fin n)}
    {adj : ℕ → List ℕ} {slk : ℕ → Prop} [DecidablePred slk] {Q : Finset (Finset ℕ)}
    (hF : F.IsAcyclic) (hT : FConn F T)
    (hadj : ∀ a ∈ T, ∀ b ∈ T, b.val ∈ adj a.val ↔ G.Adj a b)
    (hslk : ∀ v ∈ T, slk v.val ↔ Slack k F v)
    (h : Outcome adj (pathF F) (init (valSet T) slk) Q) :
    RegionOutcome G F k T (Q.image (lift n)) := by
  have hlt : ∀ R : Finset ℕ, R ⊆ valSet T → ∀ a ∈ R, a < n := fun R hR a ha =>
    lt_of_mem_valSet (hR ha)
  have inT : ∀ R : Finset ℕ, R ⊆ valSet T → ∀ v : Fin n, v.val ∈ R → v ∈ T := fun R hR v hv =>
    val_mem_valSet.1 (hR hv)
  have hinit : (init (valSet T) slk).image (lift n) = regionInit k F T := by
    ext S
    simp only [init, regionInit, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨R, ⟨a, ⟨ha, hs⟩, rfl⟩, rfl⟩
      obtain ⟨v, hv, rfl⟩ := mem_valSet.1 ha
      refine ⟨v, ⟨hv, (hslk v hv).1 hs⟩, ?_⟩
      ext w
      simp [lift, Fin.val_inj]
    · rintro ⟨v, ⟨hv, hs⟩, rfl⟩
      refine ⟨{v.val}, ⟨v.val, ⟨val_mem_valSet.2 hv, (hslk v hv).2 hs⟩, rfl⟩, ?_⟩
      ext w
      simp [lift, Fin.val_inj]
  have hstep : ∀ Q1 Q2, (∀ R ∈ Q1, R ⊆ valSet T) → Step adj (pathF F) Q1 Q2 →
      (∀ R ∈ Q2, R ⊆ valSet T) ∧ RegionStep G F (Q1.image (lift n)) (Q2.image (lift n)) := by
    intro Q1 Q2 hinv ⟨x, y, R1, R2, h1, h2, hne, hx, hy, hxy, e⟩
    obtain ⟨x', hx', rfl⟩ := mem_valSet.1 (hinv R1 h1 hx)
    obtain ⟨y', hy', rfl⟩ := mem_valSet.1 (hinv R2 h2 hy)
    have hPT : pathVerts F x' y' ⊆ T := pathVerts_sub_conn hF hT hx' hy'
    rw [pathF_val] at e
    have hPV : valSet (pathVerts F x' y') ⊆ valSet T := Finset.image_subset_image hPT
    have hPl : pathVerts F x' y' = lift n (valSet (pathVerts F x' y')) := by
      ext v
      rw [mem_lift, val_mem_valSet]
    have hinter := lift_merged (Q := Q1) hPl (fun R hR => hlt R (hinv R hR))
    have hmer : merged Q1 (valSet (pathVerts F x' y')) ⊆ valSet T := by
      intro a ha
      rcases Finset.mem_union.1 ha with ha | ha
      · obtain ⟨R, hR, haR⟩ := Finset.mem_biUnion.1 ha
        exact hinv R (Finset.mem_filter.1 hR).1 haR
      · exact hPV ha
    refine ⟨?_, x', y', lift n R1, lift n R2, Finset.mem_image_of_mem _ h1,
      Finset.mem_image_of_mem _ h2, fun c => hne (lift_inj (hlt R1 (hinv R1 h1))
        (hlt R2 (hinv R2 h2)) c), mem_lift.2 hx, mem_lift.2 hy, (hadj x' hx' y' hy').1 hxy, ?_⟩
    · intro R hR
      rw [e] at hR
      rcases Finset.mem_insert.1 hR with rfl | hR
      · exact hmer
      · exact hinv R (Finset.mem_filter.1 hR).1
    · have hfil : (Q1.image (lift n)).filter (fun R => (R ∩ pathVerts F x' y').Nonempty)
          = (Q1.filter fun R => (R ∩ valSet (pathVerts F x' y')).Nonempty).image (lift n) := by
        rw [Finset.filter_image]
        congr 1
        exact Finset.filter_congr (fun R hR => hinter R hR)
      have hfil' : (Q1.image (lift n)).filter (fun R => ¬ (R ∩ pathVerts F x' y').Nonempty)
          = (Q1.filter fun R => ¬ (R ∩ valSet (pathVerts F x' y')).Nonempty).image (lift n) := by
        rw [Finset.filter_image]
        congr 1
        exact Finset.filter_congr (fun R hR => not_congr (hinter R hR))
      rw [e, Finset.image_insert, hfil, hfil']
      congr 1
      ext v
      rw [mem_lift]
      unfold merged
      rw [Finset.mem_union, Finset.mem_union, Finset.mem_biUnion, Finset.mem_biUnion,
        val_mem_valSet]
      simp only [id, Finset.mem_image]
      constructor
      · rintro (⟨R, hR, hv⟩ | hv)
        · exact Or.inl ⟨lift n R, ⟨R, hR, rfl⟩, mem_lift.2 hv⟩
        · exact Or.inr hv
      · rintro (⟨S, ⟨R, hR, rfl⟩, hv⟩ | hv)
        · exact Or.inl ⟨R, hR, mem_lift.1 hv⟩
        · exact Or.inr hv
  have hchain : ∀ Q', Relation.ReflTransGen (Step adj (pathF F)) (init (valSet T) slk) Q' →
      (∀ R ∈ Q', R ⊆ valSet T) ∧ Relation.ReflTransGen (RegionStep G F) (regionInit k F T)
        (Q'.image (lift n)) := by
    intro Q' hQ'
    induction hQ' with
    | refl =>
      refine ⟨fun R hR => ?_, by rw [hinit]⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hR
      rw [Finset.singleton_subset_iff]
      exact (Finset.mem_filter.1 ha).1
    | tail _ hs ih =>
      obtain ⟨a, b⟩ := hstep _ _ ih.1 hs
      exact ⟨a, ih.2.tail b⟩
  obtain ⟨hinv, hreach⟩ := hchain Q h.1
  refine ⟨hreach, ?_⟩
  rintro ⟨Q', x, y, S1, S2, h1, h2, hne, hx, hy, hxy, _⟩
  obtain ⟨R1, hR1, rfl⟩ := Finset.mem_image.1 h1
  obtain ⟨R2, hR2, rfl⟩ := Finset.mem_image.1 h2
  rw [mem_lift] at hx hy
  have hxT := inT R1 (hinv R1 hR1) x hx
  have hyT := inT R2 (hinv R2 hR2) y hy
  exact hne (by rw [h.2 x.val y.val R1 R2 hR1 hR2 hx hy ((hadj x hxT y hyT).2 hxy)])

/-! ## The output -/

def toF (n : ℕ) (R : List ℕ) : List (Fin n) :=
  R.filterMap fun v => if h : v < n then some ⟨v, h⟩ else none

lemma toF_val {R : List ℕ} (h : ∀ v ∈ R, v < n) : (toF n R).map Fin.val = R := by
  induction R with
  | nil => rfl
  | cons a t ih =>
    have ha := h a (by simp)
    have e : toF n (a :: t) = ⟨a, ha⟩ :: toF n t := by simp [toF, ha]
    rw [e, List.map_cons, ih (fun v hv => h v (List.mem_cons_of_mem _ hv))]

lemma toF_toFinset {R : List ℕ} (h : ∀ v ∈ R, v < n) : (toF n R).toFinset = lift n R.toFinset := by
  ext v
  rw [mem_lift, List.mem_toFinset, List.mem_toFinset]
  conv_rhs => rw [← toF_val h]
  exact (List.mem_map_of_injective Fin.val_injective).symm

lemma encodes_family {L : List (List ℕ)} (hlt : ∀ R ∈ L, R.Nodup ∧ ∀ v ∈ R, v < n)
    (hnd : (L.map List.toFinset).Nodup) {out : List ℤ}
    (hout : out = ((L.length :: L.flatMap fun S => S.length :: S).map fun a : ℕ => (a : ℤ))) :
    EncodesFamily out ((L.map List.toFinset).toFinset.image (lift n)) := by
  have hmap : (L.map (toF n)).map List.toFinset = (L.map List.toFinset).map (lift n) := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left (fun R hR => toF_toFinset (hlt R hR).2)
  refine ⟨L.map (toF n), ?_, ?_, ?_, ?_⟩
  · intro S hS
    obtain ⟨R, hR, rfl⟩ := List.mem_map.1 hS
    refine List.Nodup.of_map Fin.val ?_
    rw [toF_val (hlt R hR).2]
    exact (hlt R hR).1
  · rw [hmap]
    refine hnd.map_on (fun A hA B hB e => ?_)
    obtain ⟨R, hR, rfl⟩ := List.mem_map.1 hA
    obtain ⟨R', hR', rfl⟩ := List.mem_map.1 hB
    exact lift_inj (fun a ha => (hlt R hR).2 a (List.mem_toFinset.1 ha))
      (fun a ha => (hlt R' hR').2 a (List.mem_toFinset.1 ha)) e
  · rw [hmap]
    ext S
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]
  · rw [hout]
    unfold encFamily
    rw [List.map_cons, List.length_map, List.map_flatMap, List.flatMap_map]
    congr 1
    refine List.flatMap_congr (fun R hR => ?_)
    have e := toF_val (n := n) (hlt R hR).2
    have el : (toF n R).length = R.length := by
      conv_rhs => rw [← e]
      rw [List.length_map]
    rw [List.map_cons, el]
    congr 1
    conv_lhs => rw [← e]
    rw [List.map_map]
    rfl

end MinDegST.Reg
end

section
/-! Lemma 14.6: the two programs. -/

set_option autoImplicit false

open Classical

namespace MinDegST.Reg

open MinDegST.AddOne SimpleGraph CongruencyTU

variable {n : ℕ}

/-! ## Edge lists -/

def valPairs (l : List (Fin n × Fin n)) : List (ℕ × ℕ) := l.map fun p => (p.1.val, p.2.val)

lemma valPairs_length (l : List (Fin n × Fin n)) : (valPairs l).length = l.length :=
  List.length_map _

lemma valPairs_lt (l : List (Fin n × Fin n)) : ∀ e ∈ valPairs l, e.1 < n ∧ e.2 < n := by
  intro e he
  obtain ⟨p, _, rfl⟩ := List.mem_map.1 he
  exact ⟨p.1.isLt, p.2.isLt⟩

lemma pairs_cast (l : List (Fin n × Fin n)) :
    (pairs (valPairs l)).map (fun a : ℕ => (a : ℤ)) = encPairs l := by
  unfold pairs valPairs encPairs
  rw [List.flatMap_map, List.map_flatMap]
  exact List.flatMap_congr (fun p _ => rfl)

lemma eadj_mem {H : SimpleGraph (Fin n)} {l : List (Fin n × Fin n)} (h : IsEdgeListOf H l)
    (a : Fin n) (w : ℕ) : w ∈ eadj (valPairs l) a.val ↔ ∃ b : Fin n, b.val = w ∧ H.Adj a b := by
  rw [mem_eadj]
  have key : ∀ x y : ℕ, (x, y) ∈ valPairs l ↔ ∃ p ∈ l, p.1.val = x ∧ p.2.val = y := by
    intro x y
    simp [valPairs]
  rw [key, key]
  constructor
  · rintro (⟨p, hp, e1, e2⟩ | ⟨p, hp, e1, e2⟩)
    · have := h.1 p hp
      have e : p.1 = a := Fin.val_injective e1
      exact ⟨p.2, e2, e ▸ this⟩
    · have := (h.1 p hp).symm
      have e : p.2 = a := Fin.val_injective e2
      exact ⟨p.1, e1, e ▸ this⟩
  · rintro ⟨b, rfl, hab⟩
    obtain ⟨p, hp, e⟩ := List.mem_map.1 (h.2.2 s(a, b) hab)
    rcases Sym2.eq_iff.1 e with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Or.inl ⟨p, hp, by rw [e1], by rw [e2]⟩
    · exact Or.inr ⟨p, hp, by rw [e1], by rw [e2]⟩

lemma eadj_nodup (es : List (ℕ × ℕ)) (hne : ∀ e ∈ es, e.1 ≠ e.2)
    (hnd : (es.map fun e => s(e.1, e.2)).Nodup) (v : ℕ) : (eadj es v).Nodup := by
  induction es using List.reverseRecOn generalizing v with
  | nil => simp [eadj]
  | append_singleton es e ih =>
    obtain ⟨a, b⟩ := e
    rw [List.map_append, List.nodup_append] at hnd
    have hab : a ≠ b := hne (a, b) (by simp)
    have ih' := ih (fun e he => hne e (List.mem_append_left _ he)) hnd.1
    have fresh : (a, b) ∉ es ∧ (b, a) ∉ es := by
      constructor
      · intro h
        exact hnd.2.2 s(a, b) (List.mem_map.2 ⟨_, h, rfl⟩) s(a, b) (by simp) rfl
      · intro h
        exact hnd.2.2 s(a, b) (List.mem_map.2 ⟨_, h, Sym2.eq_swap⟩) s(a, b) (by simp) rfl
    have na : b ∉ eadj es a := fun h => by
      rcases (mem_eadj es a b).1 h with h | h
      exacts [fresh.1 h, fresh.2 h]
    have nb : a ∉ eadj es b := fun h => by
      rcases (mem_eadj es b a).1 h with h | h
      exacts [fresh.2 h, fresh.1 h]
    rw [eadj_snoc]
    unfold addEdge add1
    simp only
    by_cases h1 : v = b
    · subst h1
      rw [Function.update_self, Function.update_of_ne hab.symm]
      exact List.nodup_cons.2 ⟨nb, ih' _⟩
    · rw [Function.update_of_ne h1]
      by_cases h2 : v = a
      · subst h2
        rw [Function.update_self]
        exact List.nodup_cons.2 ⟨na, ih' _⟩
      · rw [Function.update_of_ne h2]
        exact ih' _

lemma eadj_nodup_of {H : SimpleGraph (Fin n)} {l : List (Fin n × Fin n)} (h : IsEdgeListOf H l)
    (v : ℕ) : (eadj (valPairs l) v).Nodup := by
  refine eadj_nodup _ (fun e he => ?_) ?_ v
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
    exact fun e => (h.1 p hp).ne (Fin.val_injective e)
  · have : (valPairs l).map (fun e => s(e.1, e.2))
        = (l.map fun p => s(p.1, p.2)).map (Sym2.map Fin.val) := by
      simp [valPairs, Function.comp_def]
    rw [this]
    exact h.2.1.map (Sym2.map.injective Fin.val_injective)

lemma eadj_length {H : SimpleGraph (Fin n)} {l : List (Fin n × Fin n)} (h : IsEdgeListOf H l)
    (a : Fin n) : (eadj (valPairs l) a.val).length = deg H a := by
  rw [← List.toFinset_card_of_nodup (eadj_nodup_of h a.val)]
  have : (eadj (valPairs l) a.val).toFinset
      = (Finset.univ.filter fun w => H.Adj a w).image Fin.val := by
    ext w
    rw [List.mem_toFinset, eadj_mem h, Finset.mem_image]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨b, e, hb⟩ => ⟨b, hb, e⟩, fun ⟨b, hb, e⟩ => ⟨b, e, hb⟩⟩
  rw [this, Finset.card_image_of_injective _ Fin.val_injective]
  rfl

lemma sum_eadj_eq (es : List (ℕ × ℕ)) (T : Finset ℕ) (h : ∀ e ∈ es, e.1 ∈ T ∧ e.2 ∈ T) :
    ∑ v ∈ T, (eadj es v).length = 2 * es.length := by
  induction es using List.reverseRecOn with
  | nil => simp [eadj]
  | append_singleton es e ih =>
    obtain ⟨a, b⟩ := e
    have ha := (h (a, b) (by simp)).1
    have hb := (h (a, b) (by simp)).2
    rw [eadj_snoc]
    unfold addEdge
    simp only [add1_length, Finset.sum_add_distrib]
    rw [ih (fun e he => h e (List.mem_append_left _ he)), Finset.sum_ite_eq' T a,
      Finset.sum_ite_eq' T b, if_pos ha, if_pos hb, List.length_append]
    simp
    omega

lemma deg_le (H : SimpleGraph (Fin n)) (v : Fin n) : deg H v ≤ n := by
  unfold deg
  exact le_trans (Finset.card_filter_le _ _) (by simp)

lemma deg_pos {G : SimpleGraph (Fin n)} (hG : G.Connected) (hn : 2 ≤ n) (v : Fin n) :
    1 ≤ deg G v := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  obtain ⟨w, hw⟩ := exists_ne v
  obtain ⟨p⟩ := hG.preconnected v w
  cases p with
  | nil => exact absurd rfl hw
  | cons h _ =>
    unfold deg
    exact Finset.card_pos.2 ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩

/-! ## Logarithms and words -/

lemma one_le_logb (n : ℕ) : (1 : ℝ) ≤ Real.logb 2 ((n : ℝ) + 2) := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]
  have : (0 : ℝ) ≤ n := by positivity
  linarith

lemma size_le_logb (n : ℕ) : (Nat.size n : ℝ) + 2 ≤ 4 * Real.logb 2 ((n : ℝ) + 2) := by
  have h1 := one_le_logb n
  have h2 : (Nat.size n : ℝ) ≤ Real.logb 2 ((n : ℝ) + 2) + 1 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp
    · have hs : 0 < Nat.size n := Nat.size_pos.2 h
      have hp : 2 ^ (Nat.size n - 1) ≤ n := Nat.lt_size.1 (by omega)
      have : ((Nat.size n - 1 : ℕ) : ℝ) ≤ Real.logb 2 ((n : ℝ) + 2) := by
        rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast]
        have : ((2 ^ (Nat.size n - 1) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hp
        push_cast at this
        linarith
      rw [Nat.cast_sub (by omega)] at this
      push_cast at this
      linarith
  linarith

lemma size_sq {v n : ℕ} (h : v ≤ 2000 * (n + 2) ^ 2) :
    Nat.size v ≤ 13 * (1 + Nat.log2 (2 + n)) := by
  have h1 : n + 2 < 2 ^ (Nat.log2 (2 + n) + 1) := by
    rw [add_comm n 2, Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by norm_num) _
  have h3 : v < 2 ^ (11 + (Nat.log2 (2 + n) + 1) * 2) := by
    rw [pow_add, pow_mul]
    exact lt_of_le_of_lt h (Nat.mul_lt_mul'' (by norm_num) (Nat.pow_lt_pow_left h1 (by norm_num)))
  refine le_trans (Nat.size_le.mpr h3) ?_
  omega

lemma getD_zero {I : List ℤ} {a : ℕ} (h : I.length < a) : I.getD (a - 1) 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
  rfl

/-- The initial registers of a natural input. -/
lemma init_facts (I : List ℕ) (σ : RAM.Regs)
    (hσ : σ = (initState (I.map fun a : ℕ => (a : ℤ))).reg) :
    σ 0 = (I.length : ℤ) ∧ Seg σ 1 I ∧ ∀ a, I.length < a → σ a = 0 := by
  subst hσ
  refine ⟨by simp [initState], fun i hi => ?_, fun a ha => ?_⟩
  · have : 1 + i ≠ 0 := by omega
    simp only [initState, if_neg this, show 1 + i - 1 = i by omega]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]
    rfl
  · have : a ≠ 0 := by omega
    simp only [initState, if_neg this]
    exact getD_zero (by rw [List.length_map]; exact ha)

lemma out_facts {σ : RAM.Regs} {l : List ℕ} (h0 : σ 0 = (l.length : ℤ)) (h : Seg σ 1 l) :
    RAM.outputRegs σ = l.map fun a : ℕ => (a : ℤ) := by
  refine RAM.outputRegs_eq (by rw [h0, List.length_map]) (fun i hi => ?_)
  rw [List.length_map] at hi
  rw [List.getElem_map, Nat.add_comm i 1]
  exact h i hi

/-! ## Part 1 -/

theorem part1 :
    ∃ (P : CongruencyTU.Program) (width : ℕ) (K : ℝ) (c : ℕ), Deterministic P ∧ 0 < K ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (k : ℕ) (F : SimpleGraph (Fin n)) (μ : Molecule n)
        (vs : List (Fin n)) (nb : Fin n → List (Fin n)) (fs : List (Fin n × Fin n)),
        G.Connected → HasSpanningTreeLE G k → k < n →
        IsForestOf G F → Feasible k F → μ.IsOf F →
        vs.Nodup → vs.toFinset = μ.verts F → IsAdjListsOf G nb →
        IsEdgeListOf (inside F (μ.verts F)) fs →
          WordBounded P (encMoleculeInput n k F vs nb fs) width n ∧
          HaltsWithin P (encMoleculeInput n k F vs nb fs)
            (K * ((∑ v ∈ μ.verts F, deg G v : ℕ) : ℝ) * (Real.logb 2 ((n : ℝ) + 2)) ^ c + K)
            (fun out => ∃ 𝓡 : Finset (Finset (Fin n)), EncodesFamily out 𝓡 ∧
              RegionOutcome G F k (μ.verts F) 𝓡) := by
  refine ⟨RAM.program prog1, 13, 500000, 1, RAM.deterministic_program _, by norm_num, ?_⟩
  intro n G k F μ vs nb fs hG _ hk hF _ _ hnd hvs hnb hfs
  obtain ⟨T, hTd⟩ : ∃ T, T = μ.verts F := ⟨_, rfl⟩
  rw [← hTd] at hvs hfs ⊢
  have hTne : T.Nonempty := by
    rw [hTd]
    cases μ with
    | normal x y => exact ⟨x, by simp [Molecule.verts]⟩
    | special r => exact ⟨r, by simp [Molecule.verts]⟩
  have hTconn : FConn F T := hTd ▸ conn_verts F μ
  obtain ⟨r, tl, hr⟩ : ∃ r tl, vs = r :: tl := by
    cases vs with
    | nil =>
      rw [← hvs] at hTne
      simp at hTne
    | cons a t => exact ⟨a, t, rfl⟩
  have hrT : r ∈ T := by rw [← hvs, hr]; simp
  have tree : Tree F T r 0 := ⟨hF.2, hTconn, hrT, Or.inl rfl⟩
  obtain ⟨vsN, hvsN⟩ : ∃ l : List ℕ, l = vs.map Fin.val := ⟨_, rfl⟩
  obtain ⟨nbN, hnbN⟩ : ∃ g : ℕ → List ℕ,
      g = fun a => if h : a < n then (nb ⟨a, h⟩).map Fin.val else [] := ⟨_, rfl⟩
  obtain ⟨dFN, hdFN⟩ : ∃ g : ℕ → ℕ, g = fun a => if h : a < n then deg F ⟨a, h⟩ else 0 :=
    ⟨_, rfl⟩
  have nbv : ∀ a : Fin n, nbN a.val = (nb a).map Fin.val := fun a => by simp [hnbN, a.isLt]
  have dFv : ∀ a : Fin n, dFN a.val = deg F a := fun a => by simp [hdFN, a.isLt]
  have hset : vsN.toFinset = valSet T := by
    rw [← hvs, hvsN]
    ext a
    simp [valSet]
  have hmemN : ∀ a ∈ vsN, ∃ v ∈ T, v.val = a := fun a ha =>
    mem_valSet.1 (hset ▸ List.mem_toFinset.2 ha)
  have hmemT : ∀ v ∈ T, v.val ∈ vsN := fun v hv => by
    rw [← List.mem_toFinset, hset]
    exact val_mem_valSet.2 hv
  have hin : ∀ a b : Fin n, (inside F T).Adj a b ↔ F.Adj a b ∧ a ∈ T ∧ b ∈ T := by
    intro a b
    unfold inside
    rw [fromRel_adj]
    constructor
    · rintro ⟨_, h | h⟩
      · exact h
      · exact ⟨h.1.symm, h.2.2, h.2.1⟩
    · intro h
      exact ⟨h.1.ne, Or.inl h⟩
  have hadjG : ∀ a b : Fin n, b.val ∈ nbN a.val ↔ G.Adj a b := by
    intro a b
    rw [nbv, List.mem_map_of_injective Fin.val_injective]
    exact (hnb a).2 b
  have hnblen : ∀ a : Fin n, (nbN a.val).length = deg G a := by
    intro a
    rw [nbv, List.length_map, ← List.toFinset_card_of_nodup (hnb a).1]
    unfold deg
    congr 1
    ext w
    rw [List.mem_toFinset, (hnb a).2, Finset.mem_filter]
    simp
  have hfsT : ∀ e ∈ valPairs fs, e.1 ∈ valSet T ∧ e.2 ∈ valSet T := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
    have := (hin _ _).1 (hfs.1 p hp)
    exact ⟨val_mem_valSet.2 this.2.1, val_mem_valSet.2 this.2.2⟩
  have hfl : ∀ a ∈ T, ∀ w, w ∈ eadj (valPairs fs) a.val ↔
      (w ∈ valSet T ∧ prF F r 0 w = a.val + 1) ∨ prF F r 0 a.val = w + 1 := by
    intro a ha w
    rw [eadj_mem hfs]
    have e : (∃ b : Fin n, b.val = w ∧ (inside F T).Adj a b)
        ↔ ∃ b ∈ T, b.val = w ∧ F.Adj a b := by
      constructor
      · rintro ⟨b, e, h⟩
        have := (hin _ _).1 h
        exact ⟨b, this.2.2, e, this.1⟩
      · rintro ⟨b, hb, e, h⟩
        exact ⟨b, e, (hin _ _).2 ⟨h, ha, hb⟩⟩
    rw [e, tree.nbr ha w]
    refine or_congr Iff.rfl ⟨fun h => h.2, fun h => ⟨fun c => ?_, h⟩⟩
    rw [prF_val, if_pos c] at h
    omega
  have L1 : Local n k vsN r.val (prF F r 0) (depF F r) dFN nbN (valPairs fs) (pathF F) := by
    refine
      { nodup := hvsN ▸ hnd.map Fin.val_injective
        head := ⟨tl.map Fin.val, by rw [hvsN, hr, List.map_cons]⟩
        lt := fun a ha => ?_
        k_le := hk.le
        tree := hset ▸ tree.rooted
        pr_root := by rw [prF_val, if_pos rfl]
        pr_le := fun a ha => ?_
        dep_le := fun a ha => ?_
        path := hset ▸ tree.pathFun
        dF_le := fun a ha => ?_
        nb_lt := fun a ha w hw => ?_
        nb_symm := fun a ha b hb h => ?_
        fs_mem := fun e he => ?_
        fl_nodup := fun a _ => eadj_nodup_of hfs a
        fl_mem := fun a ha w => ?_ }
    · obtain ⟨v, _, rfl⟩ := hmemN a ha
      exact v.isLt
    · obtain ⟨v, hv, rfl⟩ := hmemN a ha
      exact tree.pr_le (Nat.zero_le _) (val_mem_valSet.2 hv)
    · obtain ⟨v, hv, rfl⟩ := hmemN a ha
      exact tree.dep_le (val_mem_valSet.2 hv)
    · obtain ⟨v, _, rfl⟩ := hmemN a ha
      rw [dFv]
      exact deg_le F v
    · obtain ⟨v, _, rfl⟩ := hmemN a ha
      rw [nbv] at hw
      obtain ⟨u, _, rfl⟩ := List.mem_map.1 hw
      exact u.isLt
    · obtain ⟨v, _, rfl⟩ := hmemN a ha
      obtain ⟨u, _, rfl⟩ := hmemN b hb
      exact (hadjG u v).2 ((hadjG v u).1 h).symm
    · have := hfsT e he
      rw [← hset] at this
      exact ⟨List.mem_toFinset.1 this.1, List.mem_toFinset.1 this.2⟩
    · obtain ⟨v, hv, rfl⟩ := hmemN a ha
      rw [hfl v hv w, ← List.mem_toFinset, hset]
  obtain ⟨I, hI⟩ : ∃ I, I = input1 n k vsN dFN nbN (valPairs fs) := ⟨_, rfl⟩
  have hrec : (vs.flatMap fun v => [(v.val : ℤ), (deg F v : ℤ), ((nb v).length : ℤ)] ++
      (nb v).map fun w => (w.val : ℤ))
      = (vsN.flatMap (rec1 dFN nbN)).map fun a : ℕ => (a : ℤ) := by
    rw [hvsN, List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr (fun v _ => ?_)
    simp [rec1, dFv, nbv, Function.comp_def]
  have henc : encMoleculeInput n k F vs nb fs = I.map fun a : ℕ => (a : ℤ) := by
    rw [hI]
    unfold encMoleculeInput input1
    rw [hrec, ← pairs_cast fs]
    simp [hvsN, valPairs_length]
  rw [henc]
  have hS1 : vs.toFinset = T := hvs
  have hTcard : T.card ≤ n := le_trans (Finset.card_le_univ _) (by simp)
  have hvslen : vs.length = T.card := by rw [← hvs, List.toFinset_card_of_nodup hnd]
  have hsumv : ∀ f : ℕ → ℕ, (vsN.map f).sum = ∑ v ∈ T, f v.val := by
    intro f
    rw [hvsN, List.map_map, ← hvs, List.sum_toFinset _ hnd]
    rfl
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ v ∈ T, deg G v := ⟨_, rfl⟩
  rw [← hS]
  have h2fs : 2 * fs.length ≤ S := by
    have h := sum_eadj_eq (valPairs fs) (valSet T) hfsT
    rw [valPairs_length] at h
    rw [← h, hS, valSet, Finset.sum_image (fun a _ b _ e => Fin.val_injective e)]
    refine Finset.sum_le_sum (fun a ha => ?_)
    rw [← List.toFinset_card_of_nodup (eadj_nodup_of hfs a.val)]
    have : (eadj (valPairs fs) a.val).toFinset ⊆ (nbN a.val).toFinset := by
      intro w hw
      rw [List.mem_toFinset, eadj_mem hfs] at hw
      obtain ⟨b, rfl, h⟩ := hw
      rw [List.mem_toFinset, hadjG]
      exact hF.1 ((hin _ _).1 h).1
    refine le_trans (Finset.card_le_card this) (le_trans (List.toFinset_card_le _) ?_)
    rw [hnblen]
  have hSn : S ≤ n * n := by
    rw [hS]
    refine le_trans (Finset.sum_le_card_nsmul T _ n (fun v _ => deg_le G v)) ?_
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right n hTcard
  have hlsize : lsize vsN nbN (valPairs fs) = S + T.card + fs.length := by
    unfold lsize
    rw [hsumv, valPairs_length, Finset.sum_add_distrib, hS]
    simp only [hnblen, Finset.sum_const, smul_eq_mul, mul_one]
  have hIlen : I.length = 4 + (S + 3 * T.card) + 2 * fs.length := by
    have e : I.length = 4 + (vsN.flatMap (rec1 dFN nbN)).length + 2 * fs.length := by
      rw [hI]
      simp only [input1, List.length_append, List.length_cons, List.length_nil, pairs_length,
        valPairs_length]
      omega
    rw [e, recs_length, hsumv, show vsN.length = T.card by rw [hvsN, List.length_map, hvslen], hS]
    simp only [hnblen]
    omega
  obtain ⟨V, hVd⟩ : ∃ V, V = 2000 * (n + 2) ^ 2 := ⟨_, rfl⟩
  have hVbig : 200 * (n + I.length) + 2000 ≤ V := by
    rw [hVd, hIlen, show (n + 2) ^ 2 = n * n + 4 * n + 4 by ring]
    omega
  have hnnV : n * n ≤ V := by
    rw [hVd, show (n + 2) ^ 2 = n * n + 4 * n + 4 by ring]
    omega
  have hIle : ∀ a ∈ I, a ≤ V := by
    intro a ha
    have hnV : n ≤ V := by omega
    rw [hI] at ha
    simp only [input1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap] at ha
    rcases ha with (((rfl | rfl | rfl) | ⟨v, hv, ha⟩) | rfl) | ha
    · exact hnV
    · omega
    · rw [hvsN, List.length_map]; omega
    · obtain ⟨u, _, rfl⟩ := hmemN v hv
      simp only [rec1, List.mem_cons] at ha
      rcases ha with rfl | rfl | rfl | ha
      · have := u.isLt; omega
      · rw [dFv]; exact le_trans (deg_le F u) hnV
      · rw [hnblen]; exact le_trans (deg_le G u) hnV
      · rw [nbv] at ha
        obtain ⟨w, _, rfl⟩ := List.mem_map.1 ha
        have := w.isLt; omega
    · rw [valPairs_length]; omega
    · simp only [pairs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ha
      obtain ⟨e, he, ha⟩ := ha
      have := valPairs_lt fs e he
      rcases ha with rfl | rfl <;> omega
  obtain ⟨σ0, hσ0⟩ : ∃ σ0 : RAM.Regs, σ0 = (initState (I.map fun a : ℕ => (a : ℤ))).reg :=
    ⟨_, rfl⟩
  obtain ⟨s0, sseg, szero⟩ := init_facts I σ0 hσ0
  have hb : RAM.Bounded V (initState (I.map fun a : ℕ => (a : ℤ))).reg := by
    refine RAM.bounded_init _ (by rw [List.length_map]; omega) (fun z hz => ?_)
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hz
    simpa using hIle a ha
  have run := prog1_spec L1 I hI σ0 s0 sseg szero (hσ0 ▸ hb) hVbig
  obtain ⟨t, σ', hex, ht, L, hLnd, hLfs, hout, hLne, h0', hseg'⟩ := run
  obtain ⟨hh, hc, hreg, hbd⟩ := RAM.program_correct hb (hσ0 ▸ hex)
  refine ⟨fun s j => size_sq (hVd ▸ hbd s j), t, hh, ?_, ?_⟩
  · rw [hc, pow_one]
    have hlog := one_le_logb n
    have hsz := size_le_logb n
    obtain ⟨X, hX⟩ : ∃ X, X = Real.logb 2 ((n : ℝ) + 2) := ⟨_, rfl⟩
    rw [← hX] at hlog hsz ⊢
    have hls : lsize vsN nbN (valPairs fs) ≤ 3 * S + 1 := by
      rw [hlsize]
      by_cases hn : 2 ≤ n
      · have : T.card ≤ S := by
          rw [hS, Finset.card_eq_sum_ones]
          exact Finset.sum_le_sum (fun v _ => deg_pos hG hn v)
        omega
      · omega
    have htR : (t : ℝ) ≤ 20000 * ((Nat.size n : ℝ) + 2) * (3 * (S : ℝ) + 1) + 20000 := by
      have : t ≤ 20000 * (Nat.size n + 2) * (3 * S + 1) + 20000 :=
        le_trans ht (Nat.add_le_add_right (Nat.mul_le_mul_left _ hls) _)
      exact_mod_cast this
    have h1 : (t : ℝ) ≤ 20000 * (4 * X) * (3 * (S : ℝ) + 1) + 20000 := by
      refine le_trans htR ?_
      have : (0 : ℝ) ≤ 3 * (S : ℝ) + 1 := by positivity
      have := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsz (show (0 : ℝ) ≤ 20000 by norm_num)) this
      linarith
    have h2 : 80000 * X ≤ 80000 * (S : ℝ) * X + 160000 := by
      by_cases hS0 : S = 0
      · have hn : n ≤ 1 := by
          by_contra hn
          obtain ⟨v, hv⟩ := hTne
          have := deg_pos hG (by omega) v
          have := Finset.single_le_sum (f := fun v => deg G v) (fun _ _ => Nat.zero_le _) hv
          omega
        have : X ≤ 2 := by
          rw [hX, Real.logb_le_iff_le_rpow (by norm_num) (by positivity)]
          have : (n : ℝ) ≤ 1 := by exact_mod_cast hn
          norm_num
          linarith
        rw [hS0]
        push_cast
        linarith
      · have : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hS0
        have := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ X by linarith)
        linarith
    have h3 : (0 : ℝ) ≤ (S : ℝ) * X := mul_nonneg (by positivity) (by linarith)
    nlinarith
  · have hor : outputOf (run (RAM.program prog1) noOracle noCoins (I.map fun a : ℕ => (a : ℤ)) t)
        = RAM.outputRegs σ' := by
      unfold outputOf RAM.outputRegs
      rw [hreg]
    rw [hor, out_facts h0' hseg']
    refine ⟨(L.map List.toFinset).toFinset.image (lift n), ?_, ?_⟩
    · refine encodes_family (fun R hR => ⟨hLnd R hR, (hLne R hR).2⟩) hLfs ?_
      rfl
    · rw [hset] at hout
      exact outcome_transfer hF.2 hTconn (fun a _ b _ => hadjG a b)
        (fun v _ => by rw [dFv]; rfl) hout

/-! ## Part 2 -/

def molN : Molecule n → ℕ × ℕ × ℕ
  | .normal x y => (0, x.val, y.val)
  | .special r => (1, r.val, r.val)

def molRoot : Molecule n → Fin n
  | .normal x _ => x
  | .special r => r

def molCode : Molecule n → ℕ
  | .normal _ y => y.val + 1
  | .special _ => 0

lemma mol_tree {G F : SimpleGraph (Fin n)} (hF : IsForestOf G F) (μ : Molecule n)
    (hμ : μ.IsOf F) : Tree F (μ.verts F) (molRoot μ) (molCode μ) := by
  refine ⟨hF.2, conn_verts F μ, ?_, ?_⟩
  · cases μ <;> simp [Molecule.verts, molRoot]
  · cases μ with
    | normal x y =>
      refine Or.inr ⟨y, ?_, rfl⟩
      have hb := (isAcyclic_iff_forall_adj_isBridge.1 hF.2) (show F.Adj x y from hμ)
      rw [isBridge_iff] at hb
      simpa [Molecule.verts] using hb
    | special r => exact Or.inl rfl

/-- The only forest edge leaving a molecule is the edge at its root. -/
lemma mol_boundary {F : SimpleGraph (Fin n)} (μ : Molecule n) {a b : Fin n}
    (ha : a ∈ μ.verts F) (hab : F.Adj a b) (hb : b ∉ μ.verts F) :
    a = molRoot μ ∧ molCode μ = b.val + 1 := by
  cases μ with
  | normal x y =>
    simp only [Molecule.verts, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have he : s(a, b) = s(x, y) := by
      by_contra hne
      refine hb (ha.trans (Adj.reachable ?_))
      rw [deleteEdges_adj]
      exact ⟨hab, by simpa using hne⟩
    rcases Sym2.eq_iff.1 he with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact ⟨e1, by rw [e2]; rfl⟩
    · subst e2
      exact absurd Reachable.rfl hb
  | special r =>
    simp only [Molecule.verts, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact absurd (ha.trans hab.reachable) hb

lemma mol_ok {G F : SimpleGraph (Fin n)} (hF : IsForestOf G F) {fs : List (Fin n × Fin n)}
    (hfs : IsEdgeListOf F fs) (μ : Molecule n) (hμ : μ.IsOf F) :
    MolOK n (eadj (valPairs fs)) (molN μ) (valSet (μ.verts F))
      (prF F (molRoot μ) (molCode μ)) (depF F (molRoot μ)) (pathF F) := by
  have tree := mol_tree hF μ hμ
  have hx : (molN μ).2.1 = (molRoot μ).val := by cases μ <;> rfl
  have hc : molCode μ ≤ n := by
    cases μ with
    | normal x y => exact y.isLt
    | special r => exact Nat.zero_le _
  refine
    { type_le := by cases μ <;> simp [molN]
      x_lt := hx ▸ (molRoot μ).isLt
      y_lt := by
        cases μ with
        | normal x y => exact y.isLt
        | special r => exact r.isLt
      lt := fun a ha => lt_of_mem_valSet ha
      tree := hx ▸ tree.rooted
      pr_root := ?_
      pr_le := fun a ha => tree.pr_le hc ha
      dep_le := fun a ha => tree.dep_le ha
      path := tree.pathFun
      fl_mem := fun a ha w => ?_ }
  · rw [hx, prF_val, if_pos rfl]
    cases μ <;> simp [molN, molCode]
  · obtain ⟨v, hv, rfl⟩ := mem_valSet.1 ha
    rw [eadj_mem hfs]
    constructor
    · rintro ⟨b, rfl, hab⟩
      by_cases hb : b ∈ μ.verts F
      · rcases (tree.nbr hv b.val).1 ⟨b, hb, rfl, hab⟩ with h | h
        exacts [Or.inl h, Or.inr h.2]
      · obtain ⟨e1, e2⟩ := mol_boundary μ hv hab hb
        right
        rw [prF_val, if_pos e1, e2]
    · rintro (h | h)
      · obtain ⟨b, _, e, hab⟩ := (tree.nbr hv w).2 (Or.inl h)
        exact ⟨b, e, hab⟩
      · by_cases hvr : v = molRoot μ
        · rw [prF_val, if_pos hvr] at h
          cases μ with
          | normal x y =>
            have h' : y.val + 1 = w + 1 := h
            refine ⟨y, by omega, ?_⟩
            rw [hvr]
            exact hμ
          | special r =>
            have h' : (0 : ℕ) = w + 1 := h
            omega
        · obtain ⟨b, _, e, hab⟩ := (tree.nbr hv w).2 (Or.inr ⟨hvr, h⟩)
          exact ⟨b, e, hab⟩

lemma triples_cast (lM : List (Molecule n)) :
    (triples (lM.map molN)).map (fun a : ℕ => (a : ℤ)) = lM.flatMap encMolecule := by
  unfold triples
  rw [List.flatMap_map, List.map_flatMap]
  refine List.flatMap_congr (fun μ _ => ?_)
  cases μ <;> rfl

lemma forest_edges_le {F : SimpleGraph (Fin n)} (hF : F.IsAcyclic) (hn : 0 < n)
    {fs : List (Fin n × Fin n)} (hfs : IsEdgeListOf F fs) : fs.length ≤ n := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨T, hle, _, hT⟩ := (connected_top (V := Fin n)).exists_isTree_le_of_le_of_isAcyclic
    (le_top (a := F)) hF
  have hc := hT.card_edgeFinset
  have : (fs.map fun p => s(p.1, p.2)).toFinset ⊆ T.edgeFinset := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 he)
    rw [mem_edgeFinset]
    exact hle (hfs.1 p hp)
  have := Finset.card_le_card this
  rw [List.toFinset_card_of_nodup hfs.2.1, List.length_map] at this
  rw [Fintype.card_fin] at hc
  omega

lemma vertices_le_edges {G : SimpleGraph (Fin n)} (hG : G.Connected)
    {es : List (Fin n × Fin n)} (hes : IsEdgeListOf G es) : n ≤ es.length + 1 := by
  have h := hG.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h
  have : G.edgeSet ⊆ ((es.map fun p => s(p.1, p.2)).toFinset : Set (Sym2 (Fin n))) := by
    intro e he
    simpa using hes.2.2 e he
  have h2 := Nat.card_mono (Finset.finite_toSet _) this
  rw [Nat.card_eq_card_toFinset (((es.map fun p => s(p.1, p.2)).toFinset : Set (Sym2 (Fin n)))),
    Finset.toFinset_coe] at h2
  have h3 := List.toFinset_card_le (es.map fun p => s(p.1, p.2))
  rw [List.length_map] at h3
  omega

theorem part2 :
    ∃ (P : CongruencyTU.Program) (width : ℕ) (K : ℝ) (c : ℕ), Deterministic P ∧ 0 < K ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (es : List (Fin n × Fin n)) (k : ℕ)
        (F : SimpleGraph (Fin n)) (fs : List (Fin n × Fin n)) (lM : List (Molecule n)),
        G.Connected → IsEdgeListOf G es → HasSpanningTreeLE G k → k < n →
        IsForestOf G F → Feasible k F → IsEdgeListOf F fs →
        lM.Nodup → IsMolDecomp F lM.toFinset →
          WordBounded P (encDecompInput n es k fs lM) width (n + es.length) ∧
          HaltsWithin P (encDecompInput n es k fs lM)
            (K * (es.length : ℝ) * (Real.logb 2 ((n : ℝ) + 2)) ^ c + K)
            (fun out => ∃ 𝓡 : Finset (Finset (Fin n)), EncodesFamily out 𝓡 ∧
              IsRegionsOf G F k lM.toFinset 𝓡) := by
  refine ⟨RAM.program prog2, Nat.size 5000 + 1, 1000000, 1, RAM.deterministic_program _,
    by norm_num, ?_⟩
  intro n G es k F fs lM hG hes _ hk hF _ hfs hlMnd hM
  have hn : 0 < n := by omega
  have hGn := vertices_le_edges hG hes
  have hfsn := forest_edges_le hF.2 hn hfs
  obtain ⟨T, hT⟩ : ∃ T : ℕ → Finset ℕ,
      T = fun j => if h : j < lM.length then valSet ((lM[j]).verts F) else ∅ := ⟨_, rfl⟩
  obtain ⟨pr, hpr⟩ : ∃ pr : ℕ → ℕ → ℕ, pr = fun j => if h : j < lM.length then
      prF F (molRoot lM[j]) (molCode lM[j]) else fun _ => 0 := ⟨_, rfl⟩
  obtain ⟨dep, hdep⟩ : ∃ dep : ℕ → ℕ → ℕ, dep = fun j => if h : j < lM.length then
      depF F (molRoot lM[j]) else fun _ => 0 := ⟨_, rfl⟩
  have hof : ∀ μ ∈ lM, μ.IsOf F := fun μ hμ => hM.1 μ (List.mem_toFinset.2 hμ)
  have hlen : (lM.map molN).length = lM.length := List.length_map _
  have Tj : ∀ j (h : j < lM.length), T j = valSet ((lM[j]).verts F) := fun j h => by
    simp only [hT, dif_pos h]
  have hok : ∀ j (h : j < (lM.map molN).length),
      MolOK n (eadj (valPairs fs)) ((lM.map molN)[j]) (T j) (pr j) (dep j) (pathF F) := by
    intro j h
    have h' : j < lM.length := hlen ▸ h
    have := mol_ok hF hfs lM[j] (hof _ (List.getElem_mem h'))
    simpa only [List.getElem_map, hT, hpr, hdep, dif_pos h'] using this
  have hdisj : ∀ i < (lM.map molN).length, ∀ j < (lM.map molN).length, i ≠ j →
      Disjoint (T i) (T j) := by
    intro i hi j hj hij
    rw [hlen] at hi hj
    have hne : lM[i] ≠ lM[j] := fun e => hij ((hlMnd.getElem_inj_iff).1 e)
    have := hM.2.1 lM[i] (List.mem_toFinset.2 (List.getElem_mem hi)) lM[j]
      (List.mem_toFinset.2 (List.getElem_mem hj)) hne
    rw [Tj i hi, Tj j hj]
    exact (Finset.disjoint_image Fin.val_injective).2 this
  have hN : (lM.map molN).length ≤ n := by
    have h := sum_card_le (n := n) (N := (lM.map molN).length) T
      (fun j hj => (hok j hj).lt) hdisj
    refine le_trans ?_ h
    have := Finset.card_nsmul_le_sum (Finset.range (lM.map molN).length) (fun j => (T j).card) 1
      (fun j hj => Finset.card_pos.2 ⟨_, (hok j (Finset.mem_range.1 hj)).tree.root_mem⟩)
    simpa using this
  obtain ⟨I, hI⟩ : ∃ I, I = input2 n (valPairs es) k (valPairs fs) (lM.map molN) := ⟨_, rfl⟩
  have henc : encDecompInput n es k fs lM = I.map fun a : ℕ => (a : ℤ) := by
    rw [hI]
    unfold encDecompInput encForestInput encGraph encMolecules input2
    rw [← pairs_cast es, ← pairs_cast fs, ← triples_cast lM]
    simp [valPairs_length]
  rw [henc]
  have hIlen : I.length = 5 + 2 * es.length + 2 * fs.length + 3 * lM.length := by
    rw [hI]
    simp only [input2, List.length_append, List.length_cons, List.length_nil, pairs_length,
      triples_length, valPairs_length, hlen]
    omega
  obtain ⟨V, hVd⟩ : ∃ V, V = 5000 * (n + es.length + 2) := ⟨_, rfl⟩
  have hVbig : 200 * (n + I.length) + 2000 ≤ V := by omega
  have hIle : ∀ a ∈ I, a ≤ V := by
    intro a ha
    rw [hI] at ha
    simp only [input2, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with (((((rfl | rfl) | ha) | (rfl | rfl)) | ha) | rfl) | ha
    · omega
    · rw [valPairs_length]; omega
    · simp only [pairs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ha
      obtain ⟨e, he, ha⟩ := ha
      have := valPairs_lt es e he
      rcases ha with rfl | rfl <;> omega
    · omega
    · rw [valPairs_length]; omega
    · simp only [pairs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ha
      obtain ⟨e, he, ha⟩ := ha
      have := valPairs_lt fs e he
      rcases ha with rfl | rfl <;> omega
    · omega
    · simp only [triples, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ha
      obtain ⟨m, hm, ha⟩ := ha
      obtain ⟨μ, _, rfl⟩ := List.mem_map.1 hm
      cases μ with
      | normal x y =>
        have := x.isLt
        have := y.isLt
        simp only [molN] at ha
        rcases ha with rfl | rfl | rfl <;> omega
      | special r =>
        have := r.isLt
        simp only [molN] at ha
        rcases ha with rfl | rfl | rfl <;> omega
  obtain ⟨σ0, hσ0⟩ : ∃ σ0 : RAM.Regs, σ0 = (initState (I.map fun a : ℕ => (a : ℤ))).reg :=
    ⟨_, rfl⟩
  obtain ⟨s0, sseg, szero⟩ := init_facts I σ0 hσ0
  have hb : RAM.Bounded V (initState (I.map fun a : ℕ => (a : ℤ))).reg := by
    refine RAM.bounded_init _ (by rw [List.length_map]; omega) (fun z hz => ?_)
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hz
    simpa using hIle a ha
  have run := prog2_spec (V := V) (path := fun _ => pathF F) (n := n) (k := k) (es := valPairs es)
    (fs := valPairs fs) (ms := lM.map molN) (T := T) (pr := pr) (dep := dep) hk.le hN
    (valPairs_lt es) (valPairs_lt fs) (fun v _ => eadj_nodup_of hfs v) hok hdisj I hI σ0 s0 sseg
    szero (hσ0 ▸ hb) hVbig
  refine RAM.haltsWithin_of_runs (V := V) (C := 5000) hb (by omega) ?_
  rw [← hσ0]
  refine RAM.r_mono run ?_
  rintro t σ' ⟨ht, f, hreg, hlt, hndL, h0', hseg'⟩
  refine ⟨?_, ?_⟩
  · rw [pow_one]
    have hlog := one_le_logb n
    have hsz := size_le_logb n
    obtain ⟨X, hX⟩ : ∃ X, X = Real.logb 2 ((n : ℝ) + 2) := ⟨_, rfl⟩
    rw [← hX] at hlog hsz ⊢
    rw [valPairs_length, valPairs_length] at ht
    have hsum : n + es.length + fs.length ≤ 3 * es.length + 2 := by omega
    have htR : (t : ℝ) ≤ 20000 * ((Nat.size n : ℝ) + 2) * (3 * (es.length : ℝ) + 2) + 20000 := by
      have : t ≤ 20000 * (Nat.size n + 2) * (3 * es.length + 2) + 20000 :=
        le_trans ht (Nat.add_le_add_right (Nat.mul_le_mul_left _ hsum) _)
      exact_mod_cast this
    have h1 : (t : ℝ) ≤ 20000 * (4 * X) * (3 * (es.length : ℝ) + 2) + 20000 := by
      refine le_trans htR ?_
      have : (0 : ℝ) ≤ 3 * (es.length : ℝ) + 2 := by positivity
      have := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsz (show (0 : ℝ) ≤ 20000 by norm_num)) this
      linarith
    have h2 : 160000 * X ≤ 160000 * (es.length : ℝ) * X + 320000 := by
      by_cases hm0 : es.length = 0
      · have hn1 : n ≤ 1 := by omega
        have : X ≤ 2 := by
          rw [hX, Real.logb_le_iff_le_rpow (by norm_num) (by positivity)]
          have : (n : ℝ) ≤ 1 := by exact_mod_cast hn1
          norm_num
          linarith
        rw [hm0]
        push_cast
        linarith
      · have : (1 : ℝ) ≤ (es.length : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
        have := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ X by linarith)
        linarith
    have h3 : (0 : ℝ) ≤ (es.length : ℝ) * X := mul_nonneg (by positivity) (by linarith)
    nlinarith
  · rw [out_facts h0' hseg']
    obtain ⟨Q, hQ⟩ : ∃ Q : ℕ → Finset (Finset (Fin n)),
        Q = fun j => ((f j).map List.toFinset).toFinset.image (lift n) := ⟨_, rfl⟩
    refine ⟨((((List.range (lM.map molN).length).flatMap f).map List.toFinset).toFinset).image
      (lift n), encodes_family hlt hndL rfl, fun μ => Q (lM.idxOf μ), fun μ hμ => ?_, ?_⟩
    · have hμl := List.mem_toFinset.1 hμ
      have hj : lM.idxOf μ < lM.length := List.idxOf_lt_length_iff.2 hμl
      have hμj : lM[lM.idxOf μ] = μ := List.getElem_idxOf hj
      have R := hreg _ (hlen.symm ▸ hj)
      have hout := R.2.2.1
      rw [Tj _ hj, hμj] at hout
      rw [hQ]
      refine outcome_transfer hF.2 (conn_verts F μ) (fun a _ b _ => ?_) (fun v _ => ?_) hout
      · rw [eadj_mem hes]
        exact ⟨fun ⟨b', e, h⟩ => Fin.val_injective e ▸ h, fun h => ⟨b, rfl, h⟩⟩
      · rw [eadj_length hfs]
        rfl
    · ext S
      rw [Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨R, hR, rfl⟩
        obtain ⟨A, hA, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hR)
        obtain ⟨j, hj, hAj⟩ := List.mem_flatMap.1 hA
        have hj' : j < lM.length := hlen ▸ List.mem_range.1 hj
        refine ⟨lM[j], List.mem_toFinset.2 (List.getElem_mem hj'), ?_⟩
        rw [hlMnd.idxOf_getElem j hj', hQ]
        exact Finset.mem_image_of_mem _
          (List.mem_toFinset.2 (List.mem_map.2 ⟨A, hAj, rfl⟩))
      · rintro ⟨μ, hμ, hS⟩
        have hμl := List.mem_toFinset.1 hμ
        have hj : lM.idxOf μ < lM.length := List.idxOf_lt_length_iff.2 hμl
        rw [hQ] at hS
        obtain ⟨R, hR, rfl⟩ := Finset.mem_image.1 hS
        obtain ⟨A, hA, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hR)
        refine ⟨_, List.mem_toFinset.2 (List.mem_map.2 ⟨A, List.mem_flatMap.2
          ⟨lM.idxOf μ, List.mem_range.2 (hlen.symm ▸ hj), hA⟩, rfl⟩), rfl⟩

end MinDegST.Reg

namespace MinDegST.AddOne

/-- **Lemma 14.6** ([BFW26], threshold form). Two deterministic word-RAM programs.
1. (One molecule.) Constants `K > 0`, `c` such that: for every connected `G` on `Fin n`, threshold
   `k < n` for which `G` has a spanning tree of maximum degree `≤ k`, forest `F` of `G` of maximum
   degree `≤ k + 1` and molecule `μ` of `F`, handed the local data of `μ` (its node list `vs`, for
   each node its `F`-degree and `G`-adjacency list `nb v`, and the edge list `fs` of `F` inside `μ`),
   the program halts within `K · (Σ_{v ∈ V(μ)} deg_G(v)) · (log₂(n + 2))^c + K` steps and outputs all
   reducible regions inside `μ` (a final state of the region procedure of §14.2 on `μ`).
2. (All molecules.) Constants `K > 0`, `c` such that, for the same `G`, `k`, `F` and every molecular
   decomposition `M` of `F`, on input (graph, `k`, forest, `M`) the program halts within
   `K · m · (log₂(n + 2))^c + K` steps and outputs the set of all `M`-reducible regions. -/
theorem chk_lemma_14_6 :
    (∃ (P : CongruencyTU.Program) (width : ℕ) (K : ℝ) (c : ℕ), Deterministic P ∧ 0 < K ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (k : ℕ) (F : SimpleGraph (Fin n)) (μ : Molecule n)
        (vs : List (Fin n)) (nb : Fin n → List (Fin n)) (fs : List (Fin n × Fin n)),
        G.Connected → HasSpanningTreeLE G k → k < n →
        IsForestOf G F → Feasible k F → μ.IsOf F →
        vs.Nodup → vs.toFinset = μ.verts F → IsAdjListsOf G nb →
        IsEdgeListOf (inside F (μ.verts F)) fs →
          WordBounded P (encMoleculeInput n k F vs nb fs) width n ∧
          HaltsWithin P (encMoleculeInput n k F vs nb fs)
            (K * ((∑ v ∈ μ.verts F, deg G v : ℕ) : ℝ) * (Real.logb 2 ((n : ℝ) + 2)) ^ c + K)
            (fun out => ∃ 𝓡 : Finset (Finset (Fin n)), EncodesFamily out 𝓡 ∧
              RegionOutcome G F k (μ.verts F) 𝓡)) ∧
    (∃ (P : CongruencyTU.Program) (width : ℕ) (K : ℝ) (c : ℕ), Deterministic P ∧ 0 < K ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (es : List (Fin n × Fin n)) (k : ℕ)
        (F : SimpleGraph (Fin n)) (fs : List (Fin n × Fin n)) (lM : List (Molecule n)),
        G.Connected → IsEdgeListOf G es → HasSpanningTreeLE G k → k < n →
        IsForestOf G F → Feasible k F → IsEdgeListOf F fs →
        lM.Nodup → IsMolDecomp F lM.toFinset →
          WordBounded P (encDecompInput n es k fs lM) width (n + es.length) ∧
          HaltsWithin P (encDecompInput n es k fs lM)
            (K * (es.length : ℝ) * (Real.logb 2 ((n : ℝ) + 2)) ^ c + K)
            (fun out => ∃ 𝓡 : Finset (Finset (Fin n)), EncodesFamily out 𝓡 ∧
              IsRegionsOf G F k lM.toFinset 𝓡)) :=
  ⟨MinDegST.Reg.part1, MinDegST.Reg.part2⟩

end MinDegST.AddOne

end

theorem solution : type_of% @MinDegST.AddOne.chk_lemma_14_6 := @MinDegST.AddOne.chk_lemma_14_6
