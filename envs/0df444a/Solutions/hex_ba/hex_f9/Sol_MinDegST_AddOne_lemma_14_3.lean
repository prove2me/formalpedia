-- Prove2me | solution 1 for MinDegST.AddOne.lemma_14_3
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T13:39:52.732794+00:00
-- url     : https://prove2.me/submissions/658b09de-db2f-4cba-a329-8031fb6e46c4

import Mathlib.Tactic
import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt
import Definitions.hex_3b.hex_0b.Def_CongruencyTU_Machine
import Definitions.hex_70.hex_f7.Def_MinDegST_AddOne_Machine
import Mathlib
import Definitions.hex_0f.hex_30.Def_MinDegST_AddOne_Graph
import Definitions.hex_14.hex_aa.Def_MinDegST_AddOne_Molecules
import Definitions.hex_5d.hex_1c.Def_MinDegST_ThetaProgram
import Definitions.hex_c6.hex_c7.Def_MinDegST_AddOne_Inputs
import Theorems.hex_f9.hex_ae.Thm_MinDegST_Theta_prog_spec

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
set_option autoImplicit false

namespace MinDegST.Theta
open MinDegST.AddOne SimpleGraph

/-! ## A forest, seen on natural numbers -/

/-- The facts about a forest with adjacency lists `A` and its distances that the rest uses. -/
structure Forest (n : ℕ) (A : ℕ → List ℕ) (R : ℕ → ℕ → Prop) (d : ℕ → ℕ → ℕ) : Prop where
  nodup : ∀ v, (A v).Nodup
  symm : ∀ v w, w ∈ A v → v ∈ A w
  lt : ∀ v w, w ∈ A v → v < n ∧ w < n
  refl : ∀ r < n, R r r
  step : ∀ r v w, R r v → w ∈ A v → R r w
  rsymm : ∀ r v, R r v → R v r
  rtrans : ∀ r s v, R r s → R s v → R r v
  rlt : ∀ r v, R r v → r < n ∧ v < n
  d_self : ∀ r < n, d r r = 0
  d_lt : ∀ r v, R r v → d r v < n
  adj_d : ∀ r v w, R r v → w ∈ A v → d r w + 1 = d r v ∨ d r w = d r v + 1
  uniq : ∀ r v u u', R r v → u ∈ A v → u' ∈ A v → d r u + 1 = d r v → d r u' + 1 = d r v → u = u'
  ex : ∀ r v, R r v → v ≠ r → ∃ u ∈ A v, d r u + 1 = d r v

theorem path_len {V : Type} {F : SimpleGraph V} (hF : F.IsAcyclic) {a b : V} (p : F.Walk a b)
    (hp : p.IsPath) : p.length = F.dist a b := by
  obtain ⟨q, hq, hl⟩ := p.reachable.exists_path_of_dist
  have := (hF.subsingleton_path a b).elim ⟨p, hp⟩ ⟨q, hq⟩
  rw [Subtype.mk.injEq] at this
  rw [this, hl]

section fin
variable {V : Type} [DecidableEq V] {F : SimpleGraph V}

theorem fin_adj_d (hF : F.IsAcyclic) {r v w : V} (h : F.Reachable r v) (ha : F.Adj v w) :
    F.dist r w + 1 = F.dist r v ∨ F.dist r w = F.dist r v + 1 := by
  obtain ⟨p, hp, hl⟩ := h.exists_path_of_dist
  by_cases hw : w ∈ p.support
  · left
    have hq := hp.takeUntil hw
    have hv := Walk.endpoint_notMem_support_takeUntil hp hw ha.ne
    have h2 := path_len hF _ (hq.concat hv ha.symm)
    rw [Walk.length_concat, path_len hF _ hq] at h2
    exact h2
  · right
    have h2 := path_len hF _ (hp.concat hw ha)
    rw [Walk.length_concat, hl] at h2
    exact h2.symm

theorem fin_uniq (hF : F.IsAcyclic) {r v u u' : V} (h : F.Reachable r v) (ha : F.Adj v u)
    (ha' : F.Adj v u') (hd : F.dist r u + 1 = F.dist r v) (hd' : F.dist r u' + 1 = F.dist r v) :
    u = u' := by
  have key : ∀ x, F.Adj v x → F.dist r x + 1 = F.dist r v →
      ∃ q : F.Walk r x, ∃ hx : F.Adj x v, (q.concat hx).IsPath := by
    intro x hx hdx
    obtain ⟨q, hq, hl⟩ := (h.trans hx.reachable).exists_path_of_dist
    refine ⟨q, hx.symm, hq.concat (fun hv => ?_) hx.symm⟩
    have h1 := dist_le (q.takeUntil v hv)
    have h2 := q.length_takeUntil_le_length hv
    omega
  obtain ⟨q, hx, hq⟩ := key u ha hd
  obtain ⟨q', hx', hq'⟩ := key u' ha' hd'
  have := (hF.subsingleton_path r v).elim ⟨_, hq⟩ ⟨_, hq'⟩
  rw [Subtype.mk.injEq] at this
  obtain ⟨e, _⟩ := Walk.concat_inj this
  exact e

theorem fin_ex {r v : V} (h : F.Reachable r v) (hne : v ≠ r) :
    ∃ u, F.Adj v u ∧ F.dist r u + 1 = F.dist r v := by
  obtain ⟨p, hp⟩ := h.symm.exists_walk_length_eq_dist
  cases p with
  | nil => exact absurd rfl hne
  | @cons _ u _ ha q =>
    refine ⟨u, ha, ?_⟩
    rw [Walk.length_cons] at hp
    have h1 := dist_le q
    have h2 : F.dist v r ≤ F.dist u r + 1 := by
      obtain ⟨q', hq'⟩ := q.reachable.exists_walk_length_eq_dist
      have := dist_le (Walk.cons ha q')
      rw [Walk.length_cons] at this
      omega
    rw [dist_comm (u := r) (v := u), dist_comm (u := r) (v := v)]
    omega

end fin

/-! ## Rooted structures in a forest -/

section rooting
variable {n : ℕ} {A : ℕ → List ℕ} {R : ℕ → ℕ → Prop} {d : ℕ → ℕ → ℕ}

def Pm (n : ℕ) (A : ℕ → List ℕ) (d : ℕ → ℕ → ℕ) (r v : ℕ) : ℕ :=
  (A v).find? (fun w => d r w + 1 = d r v) |>.getD n

def lev (n : ℕ) (A : ℕ → List ℕ) (d : ℕ → ℕ → ℕ) (r : ℕ) : ℕ → List ℕ
  | 0 => [r]
  | j + 1 => (lev n A d r j).flatMap (ch A (Pm n A d r))

def Tm (n : ℕ) (A : ℕ → List ℕ) (d : ℕ → ℕ → ℕ) (r : ℕ) : List ℕ :=
  (List.range n).flatMap (lev n A d r)

theorem Pm_eq (G : Forest n A R d) {r v u : ℕ} (hv : R r v) (hu : u ∈ A v)
    (hd : d r u + 1 = d r v) : Pm n A d r v = u := by
  unfold Pm
  cases h : (A v).find? (fun w => d r w + 1 = d r v) with
  | none => exact absurd (List.find?_eq_none.mp h u hu) (by simpa using hd)
  | some x =>
    have h1 := List.mem_of_find?_eq_some h
    have h2 := List.find?_some h
    exact G.uniq r v x u hv h1 hu (by simpa using h2) hd

theorem Pm_root (G : Forest n A R d) {r : ℕ} (hr : r < n) : Pm n A d r r = n := by
  unfold Pm
  have : (A r).find? (fun w => d r w + 1 = d r r) = none := by
    rw [List.find?_eq_none]
    intro x _
    simp [G.d_self r hr]
  rw [this]
  rfl

theorem mem_ch (G : Forest n A R d) {r v w : ℕ} (hv : R r v) :
    w ∈ ch A (Pm n A d r) v ↔ w ∈ A v ∧ d r w = d r v + 1 := by
  unfold ch
  rw [List.mem_filter, decide_eq_true_eq]
  refine and_congr_right (fun hw => ?_)
  constructor
  · intro hne
    rcases G.adj_d r v w hv hw with h | h
    · exact absurd (Pm_eq G hv hw h).symm hne
    · exact h
  · intro h e
    have hvr : v ≠ r := by
      rintro rfl
      have hvn := (G.rlt _ _ hv).1
      rw [e, Pm_root G hvn] at hw
      have := (G.lt _ _ hw).2
      omega
    obtain ⟨u, hu, hdu⟩ := G.ex r v hv hvr
    rw [Pm_eq G hv hu hdu] at e
    subst e
    omega

theorem mem_lev (G : Forest n A R d) {r : ℕ} (hr : r < n) :
    ∀ j v, v ∈ lev n A d r j ↔ R r v ∧ d r v = j := by
  intro j
  induction j with
  | zero =>
    intro v
    simp only [lev, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨G.refl _ hr, G.d_self _ hr⟩
    · rintro ⟨h1, h2⟩
      by_contra hne
      obtain ⟨u, _, hu⟩ := G.ex r v h1 hne
      omega
  | succ j ih =>
    intro v
    simp only [lev, List.mem_flatMap]
    constructor
    · rintro ⟨u, hu, hv⟩
      obtain ⟨h1, h2⟩ := (ih u).mp hu
      obtain ⟨h3, h4⟩ := (mem_ch G h1).mp hv
      exact ⟨G.step r u v h1 h3, by omega⟩
    · rintro ⟨h1, h2⟩
      have hne : v ≠ r := by
        rintro rfl
        rw [G.d_self _ hr] at h2
        omega
      obtain ⟨u, hu, hdu⟩ := G.ex r v h1 hne
      have hRu := G.step r v u h1 hu
      refine ⟨u, (ih u).mpr ⟨hRu, by omega⟩, (mem_ch G hRu).mpr ⟨G.symm _ _ hu, by omega⟩⟩

theorem lev_nodup (G : Forest n A R d) {r : ℕ} (hr : r < n) : ∀ j, (lev n A d r j).Nodup := by
  intro j
  induction j with
  | zero => simp [lev]
  | succ j ih =>
    rw [lev, List.nodup_flatMap]
    refine ⟨fun x _ => (G.nodup x).filter _, ?_⟩
    refine List.Pairwise.imp_of_mem (R := (· ≠ ·)) ?_ ih
    intro a b ha hb hne w hwa hwb
    obtain ⟨a1, a2⟩ := (mem_lev G hr j a).mp ha
    obtain ⟨b1, b2⟩ := (mem_lev G hr j b).mp hb
    obtain ⟨c1, c2⟩ := (mem_ch G a1).mp hwa
    obtain ⟨e1, e2⟩ := (mem_ch G b1).mp hwb
    exact hne (G.uniq r w a b (G.step r a w a1 c1) (G.symm _ _ c1) (G.symm _ _ e1)
      (by omega) (by omega))

theorem mem_Tm (G : Forest n A R d) {r : ℕ} (hr : r < n) (v : ℕ) : v ∈ Tm n A d r ↔ R r v := by
  unfold Tm
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨j, _, h⟩
    exact ((mem_lev G hr j v).mp h).1
  · intro h
    exact ⟨d r v, List.mem_range.mpr (G.d_lt r v h), (mem_lev G hr _ v).mpr ⟨h, rfl⟩⟩

theorem Tm_sorted (G : Forest n A R d) {r : ℕ} (hr : r < n) :
    (Tm n A d r).Pairwise (fun a b => d r a ≤ d r b) := by
  unfold Tm
  rw [List.pairwise_flatMap]
  constructor
  · intro j _
    refine List.pairwise_of_forall_mem_list (fun a ha b hb => ?_)
    rw [((mem_lev G hr j a).mp ha).2, ((mem_lev G hr j b).mp hb).2]
  · refine List.Pairwise.imp (fun {a b} (h : a < b) x hx y hy => ?_) List.pairwise_lt_range
    rw [((mem_lev G hr a x).mp hx).2, ((mem_lev G hr b y).mp hy).2]
    omega

theorem rooted (G : Forest n A R d) {r : ℕ} (hr : r < n) :
    Rooted n A r (Tm n A d r) (Pm n A d r) where
  nodup := by
    unfold Tm
    rw [List.nodup_flatMap]
    refine ⟨fun j _ => lev_nodup G hr j, ?_⟩
    refine List.Pairwise.imp (R := (· ≠ ·)) (fun {a b} h x hx hy => ?_) List.nodup_range
    exact h (((mem_lev G hr a x).mp hx).2.symm.trans ((mem_lev G hr b x).mp hy).2)
  lt v hv := (G.rlt _ _ ((mem_Tm G hr v).mp hv)).2
  eq := by
    have e1 : (Tm n A d r).flatMap (ch A (Pm n A d r)) =
        (List.range n).flatMap fun j => lev n A d r (j + 1) := by
      unfold Tm
      rw [List.flatMap_assoc]
      rfl
    have e2 : (List.range (n + 1)).flatMap (lev n A d r) =
        r :: (List.range n).flatMap fun j => lev n A d r (j + 1) := by
      rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      rfl
    have e3 : lev n A d r n = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro v hv
      obtain ⟨h1, h2⟩ := (mem_lev G hr n v).mp hv
      have := G.d_lt r v h1
      omega
    rw [e1, ← e2, List.range_succ, List.flatMap_append, List.flatMap_singleton, e3,
      List.append_nil]
    rfl
  par_root := Pm_root G hr
  par_child v hv w hw := by
    have hRv := (mem_Tm G hr v).mp hv
    obtain ⟨h1, h2⟩ := (mem_ch G hRv).mp hw
    exact Pm_eq G (G.step r v w hRv h1) (G.symm _ _ h1) h2.symm
  order := by
    refine List.Pairwise.imp_of_mem (fun {a b} ha hb h hc => ?_) (Tm_sorted G hr)
    have := ((mem_ch G ((mem_Tm G hr b).mp hb)).mp hc).2
    omega

/-! ### Parents and descendants -/

theorem par_facts (G : Forest n A R d) {r v : ℕ} (hv : R r v) (hne : v ≠ r) :
    Pm n A d r v ∈ A v ∧ R r (Pm n A d r v) ∧ d r (Pm n A d r v) + 1 = d r v := by
  obtain ⟨u, hu, hdu⟩ := G.ex r v hv hne
  rw [Pm_eq G hv hu hdu]
  exact ⟨hu, G.step r v u hv hu, hdu⟩

theorem iter_facts (G : Forest n A R d) {r v : ℕ} (hv : R r v) :
    ∀ j ≤ d r v, R r ((Pm n A d r)^[j] v) ∧ d r ((Pm n A d r)^[j] v) + j = d r v := by
  intro j
  induction j with
  | zero => intro _; exact ⟨hv, rfl⟩
  | succ j ih =>
    intro hj
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hne : (Pm n A d r)^[j] v ≠ r := by
      intro e
      rw [e, G.d_self r (G.rlt _ _ hv).1] at h2
      omega
    obtain ⟨_, p2, p3⟩ := par_facts G h1 hne
    rw [Function.iterate_succ_apply']
    exact ⟨p2, by omega⟩

/-- `x` is a descendant of `v` in the tree rooted at `r`. -/
def Anc (n : ℕ) (A : ℕ → List ℕ) (R : ℕ → ℕ → Prop) (d : ℕ → ℕ → ℕ) (r v x : ℕ) : Prop :=
  R r x ∧ ∃ j ≤ d r x, (Pm n A d r)^[j] x = v

theorem Anc.facts (G : Forest n A R d) {r v x : ℕ} (h : Anc n A R d r v x) :
    R r v ∧ d r v ≤ d r x := by
  obtain ⟨hx, j, hj, e⟩ := h
  obtain ⟨h1, h2⟩ := iter_facts G hx j hj
  rw [e] at h1 h2
  exact ⟨h1, by omega⟩

theorem Anc.self {r v : ℕ} (hv : R r v) : Anc n A R d r v v := ⟨hv, 0, Nat.zero_le _, rfl⟩

theorem Anc.trans (G : Forest n A R d) {r a b c : ℕ} (h1 : Anc n A R d r a b)
    (h2 : Anc n A R d r b c) : Anc n A R d r a c := by
  obtain ⟨hb, i, hi, e1⟩ := h1
  obtain ⟨hc, j, hj, e2⟩ := h2
  have h3 := (iter_facts G hc j hj).2
  rw [e2] at h3
  refine ⟨hc, i + j, by omega, ?_⟩
  rw [Function.iterate_add_apply, e2, e1]

theorem Anc.child (G : Forest n A R d) {r v w x : ℕ} (hv : R r v) (hw : w ∈ ch A (Pm n A d r) v)
    (h : Anc n A R d r w x) : Anc n A R d r v x := by
  obtain ⟨h1, h2⟩ := (mem_ch G hv).mp hw
  have hRw := G.step r v w hv h1
  refine Anc.trans G ⟨hRw, 1, by omega, ?_⟩ h
  exact Pm_eq G hRw (G.symm _ _ h1) h2.symm

/-- A proper ancestor of `x` is an ancestor of the parent of `x`. -/
theorem Anc.up (G : Forest n A R d) {r v x : ℕ} (h : Anc n A R d r v x) (hne : v ≠ x) :
    x ≠ r ∧ Anc n A R d r v (Pm n A d r x) := by
  obtain ⟨hx, j, hj, e⟩ := h
  cases j with
  | zero => exact absurd e.symm hne
  | succ j =>
    have hxr : x ≠ r := by
      intro e'
      rw [e', G.d_self r (G.rlt _ _ hx).1] at hj
      omega
    obtain ⟨_, p2, p3⟩ := par_facts G hx hxr
    exact ⟨hxr, p2, j, by omega, by rwa [Function.iterate_succ_apply] at e⟩

theorem Anc.cases_child (G : Forest n A R d) {r v x : ℕ} (h : Anc n A R d r v x) (hne : v ≠ x) :
    ∃ w ∈ ch A (Pm n A d r) v, Anc n A R d r w x := by
  have hv := (h.facts G).1
  obtain ⟨hx, j, hj, e⟩ := h
  cases j with
  | zero => exact absurd e.symm hne
  | succ j =>
    obtain ⟨h1, h2⟩ := iter_facts G hx j (by omega)
    rw [Function.iterate_succ_apply'] at e
    have hnr : (Pm n A d r)^[j] x ≠ r := by
      intro e'
      rw [e', G.d_self r (G.rlt _ _ hx).1] at h2
      omega
    obtain ⟨p1, p2, p3⟩ := par_facts G h1 hnr
    rw [e] at p1 p3
    exact ⟨_, (mem_ch G hv).mpr ⟨G.symm _ _ p1, by omega⟩, hx, j, by omega, rfl⟩

open Classical in
noncomputable def desc (n : ℕ) (A : ℕ → List ℕ) (R : ℕ → ℕ → Prop) (d : ℕ → ℕ → ℕ)
    (r v : ℕ) : Finset ℕ :=
  @Finset.filter ℕ (fun x => Anc n A R d r v x) (Classical.decPred _) (Finset.range n)

theorem mem_desc (G : Forest n A R d) {r v x : ℕ} : x ∈ desc n A R d r v ↔ Anc n A R d r v x := by
  classical
  have : desc n A R d r v = (Finset.range n).filter fun x => Anc n A R d r v x := by
    unfold desc
    congr
  rw [this, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨(G.rlt _ _ h.1).2, h⟩⟩

noncomputable def Sm (n : ℕ) (A : ℕ → List ℕ) (R : ℕ → ℕ → Prop) (d : ℕ → ℕ → ℕ) (r v : ℕ) : ℕ :=
  (desc n A R d r v).card

theorem Sm_rec (G : Forest n A R d) {r v : ℕ} (hv : R r v) :
    Sm n A R d r v = 1 + ((ch A (Pm n A d r) v).map (Sm n A R d r)).sum := by
  have hnd : (ch A (Pm n A d r) v).Nodup := (G.nodup v).filter _
  have e : desc n A R d r v =
      insert v ((ch A (Pm n A d r) v).toFinset.biUnion (desc n A R d r)) := by
    ext x
    rw [Finset.mem_insert, Finset.mem_biUnion, mem_desc G]
    simp only [List.mem_toFinset, mem_desc G]
    constructor
    · intro h
      by_cases hx : v = x
      · exact Or.inl hx.symm
      · exact Or.inr (h.cases_child G hx)
    · rintro (rfl | ⟨w, hw, h⟩)
      · exact Anc.self hv
      · exact Anc.child G hv hw h
  have hnot : v ∉ (ch A (Pm n A d r) v).toFinset.biUnion (desc n A R d r) := by
    rw [Finset.mem_biUnion]
    rintro ⟨w, hw, h⟩
    rw [List.mem_toFinset] at hw
    have h1 := ((mem_ch G hv).mp hw).2
    have h2 := (((mem_desc G).mp h).facts G).2
    omega
  have hdisj : Set.PairwiseDisjoint ((ch A (Pm n A d r) v).toFinset : Set ℕ)
      (desc n A R d r) := by
    intro a ha b hb hab
    simp only [List.coe_toFinset, Set.mem_ofPred_eq] at ha hb
    change Disjoint (desc n A R d r a) (desc n A R d r b)
    rw [Finset.disjoint_left]
    intro x hxa hxb
    obtain ⟨hx, i, hi, ei⟩ := (mem_desc G).mp hxa
    obtain ⟨_, j, hj, ej⟩ := (mem_desc G).mp hxb
    have h1 := (iter_facts G hx i hi).2
    have h2 := (iter_facts G hx j hj).2
    have da := ((mem_ch G hv).mp ha).2
    have db := ((mem_ch G hv).mp hb).2
    rw [ei] at h1
    rw [ej] at h2
    have : i = j := by omega
    subst this
    exact hab (ei.symm.trans ej)
  unfold Sm
  conv_lhs => rw [e]
  rw [Finset.card_insert_of_notMem hnot, Finset.card_biUnion hdisj, add_comm]
  congr 1
  exact List.sum_toFinset (fun w => (desc n A R d r w).card) hnd

theorem Sm_le (r v : ℕ) : Sm n A R d r v ≤ n := by
  classical
  have : desc n A R d r v ⊆ Finset.range n := by
    unfold desc
    exact Finset.filter_subset _ _
  have := Finset.card_le_card this
  rwa [Finset.card_range] at this

theorem Sm_mono (G : Forest n A R d) {r a b : ℕ} (h : Anc n A R d r a b) :
    Sm n A R d r b ≤ Sm n A R d r a := by
  refine Finset.card_le_card (fun x hx => ?_)
  rw [mem_desc G] at hx ⊢
  exact Anc.trans G h hx

theorem Sm_root (G : Forest n A R d) {r : ℕ} (hr : r < n) :
    Sm n A R d r r = (Tm n A d r).length := by
  have e : desc n A R d r r = (Tm n A d r).toFinset := by
    ext x
    rw [mem_desc G, List.mem_toFinset, mem_Tm G hr]
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, d r x, le_refl _, ?_⟩
      obtain ⟨h1, h2⟩ := iter_facts G h (d r x) (le_refl _)
      by_contra hne
      obtain ⟨u, _, hu⟩ := G.ex r _ h1 hne
      omega
  unfold Sm
  rw [e, List.toFinset_card_of_nodup (rooted G hr).nodup]

theorem inst (G : Forest n A R d) : Inst n A (Tm n A d) (Pm n A d) (Sm n A R d) where
  anodup v _ := G.nodup v
  rooted r hr := rooted G hr
  size r hr v hv := Sm_rec G ((mem_Tm G hr v).mp hv)
  size_le r _ v _ := Sm_le r v
  comp r hr s hs v := by
    have h := (mem_Tm G hr s).mp hs
    have hsn := (G.rlt _ _ h).2
    rw [mem_Tm G hsn, mem_Tm G hr]
    exact ⟨G.rtrans _ _ _ h, G.rtrans _ _ _ (G.rsymm _ _ h)⟩

/-! ### The two sides of an edge -/

/-- `Br a b x`: `x` lies on the side of `a` after deleting the edge between `a` and `b`. -/
inductive Br (A : ℕ → List ℕ) (a b : ℕ) : ℕ → Prop
  | base : Br A a b a
  | step (u w : ℕ) : Br A a b u → w ∈ A u → ¬ (u = a ∧ w = b) → ¬ (u = b ∧ w = a) → Br A a b w

/-- Below the edge: the side of the child consists of its descendants. -/
theorem br_child (G : Forest n A R d) {r v : ℕ} (hv : R r v) (hne : v ≠ r) (x : ℕ) :
    Br A v (Pm n A d r v) x ↔ Anc n A R d r v x := by
  obtain ⟨p1, p2, p3⟩ := par_facts G hv hne
  obtain ⟨q, hq⟩ : ∃ q, q = Pm n A d r v := ⟨_, rfl⟩
  rw [← hq] at p1 p2 p3 ⊢
  constructor
  · intro h
    induction h with
    | base => exact Anc.self hv
    | step u w _ hw h1 _ ih =>
      have hRu := ih.1
      rcases G.adj_d r u w hRu hw with h | h
      · have hRw := G.step r u w hRu hw
        have hwp : Pm n A d r u = w := Pm_eq G hRu hw h
        have hvu : v ≠ u := by
          intro e
          exact h1 ⟨e.symm, by rw [hq, e]; exact hwp.symm⟩
        have := (ih.up G hvu).2
        rwa [hwp] at this
      · exact Anc.trans G ih ⟨G.step r u w hRu hw, 1, by omega,
          Pm_eq G (G.step r u w hRu hw) (G.symm _ _ hw) h.symm⟩
  · rintro ⟨hx, j, hj, e⟩
    induction j generalizing x with
    | zero =>
      have : x = v := e
      subst this
      exact Br.base
    | succ j ih =>
      have hxr : x ≠ r := by
        intro e'
        rw [e', G.d_self r (G.rlt _ _ hx).1] at hj
        omega
      obtain ⟨c1, c2, c3⟩ := par_facts G hx hxr
      rw [Function.iterate_succ_apply] at e
      have hb := ih (Pm n A d r x) c2 (by omega) e
      have hxd : d r v + (j + 1) = d r x := by
        have := (iter_facts G hx (j + 1) hj).2
        rw [Function.iterate_succ_apply, e] at this
        exact this
      refine Br.step _ x hb (G.symm _ _ c1) ?_ ?_
      · rintro ⟨_, h2⟩
        rw [h2] at hxd
        omega
      · rintro ⟨h1, h2⟩
        rw [h2] at hxd
        omega

/-- Above the edge: the side of the parent is the rest of the tree. -/
theorem br_parent (G : Forest n A R d) {r v : ℕ} (hv : R r v) (hne : v ≠ r) (x : ℕ) :
    Br A (Pm n A d r v) v x ↔ R r x ∧ ¬ Anc n A R d r v x := by
  obtain ⟨p1, p2, p3⟩ := par_facts G hv hne
  obtain ⟨q, hq⟩ : ∃ q, q = Pm n A d r v := ⟨_, rfl⟩
  rw [← hq] at p1 p2 p3 ⊢
  have hrn := (G.rlt _ _ hv).1
  have hq_not : ¬ Anc n A R d r v q := fun h => by
    have := (h.facts G).2
    omega
  constructor
  · intro h
    induction h with
    | base => exact ⟨p2, hq_not⟩
    | step u w _ hw h2 _ ih =>
      obtain ⟨hRu, hnu⟩ := ih
      have hRw := G.step r u w hRu hw
      refine ⟨hRw, fun ha => ?_⟩
      rcases G.adj_d r u w hRu hw with h | h
      · -- `w` is the parent of `u`
        exact hnu (Anc.trans G ha ⟨hRu, 1, by omega, Pm_eq G hRu hw h⟩)
      · have hpw : Pm n A d r w = u := Pm_eq G hRw (G.symm _ _ hw) h.symm
        by_cases hvw : v = w
        · exact h2 ⟨by rw [← hpw, ← hvw, hq], hvw.symm⟩
        · have := (ha.up G hvw).2
          rw [hpw] at this
          exact hnu this
  · rintro ⟨hx, hnx⟩
    -- every vertex outside the subtree of `v` is joined to the root, avoiding the edge
    have up : ∀ k y, d r y = k → R r y → ¬ Anc n A R d r v y →
        (Br A q v r → Br A q v y) ∧ (Br A q v y → Br A q v r) := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro y hk hy hny
        by_cases hyr : y = r
        · subst hyr
          exact ⟨id, id⟩
        obtain ⟨c1, c2, c3⟩ := par_facts G hy hyr
        have hnp : ¬ Anc n A R d r v (Pm n A d r y) := fun h =>
          hny (Anc.trans G h ⟨hy, 1, by omega, rfl⟩)
        have hyv : y ≠ v := fun e => by
          rw [e] at hny
          exact hny (Anc.self hv)
        have hpv : Pm n A d r y ≠ v := fun e => by
          rw [e] at hnp
          exact hnp (Anc.self hv)
        obtain ⟨i1, i2⟩ := ih _ (by omega) _ rfl c2 hnp
        refine ⟨fun h => ?_, fun h => ?_⟩
        · exact Br.step _ y (i1 h) (G.symm _ _ c1) (fun h => hyv h.2) (fun h => hpv h.1)
        · exact i2 (Br.step y _ h c1 (fun h => hpv h.2) (fun h => hyv h.1))
    have h1 := (up _ q rfl p2 hq_not).2 Br.base
    exact (up _ x rfl hx hnx).1 h1

/-! ### Centres, highest small ancestors, leaves -/

theorem Anc_root (G : Forest n A R d) {r x : ℕ} (h : R r x) : Anc n A R d r r x := by
  refine ⟨h, d r x, le_refl _, ?_⟩
  obtain ⟨h1, h2⟩ := iter_facts G h (d r x) (le_refl _)
  by_contra hne
  obtain ⟨u, _, hu⟩ := G.ex r _ h1 hne
  omega

theorem desc_br_child (G : Forest n A R d) {r v : ℕ} (hv : R r v) (hne : v ≠ r) (x : ℕ) :
    x ∈ desc n A R d r v ↔ Br A v (Pm n A d r v) x := by
  rw [mem_desc G, br_child G hv hne]

theorem len_eq (G : Forest n A R d) {r s : ℕ} (hr : r < n) (h : R r s) :
    (Tm n A d s).length = (Tm n A d r).length := by
  have hs := (G.rlt _ _ h).2
  have e : (Tm n A d s).toFinset = (Tm n A d r).toFinset := by
    ext v
    rw [List.mem_toFinset, List.mem_toFinset]
    exact (inst G).comp r hr s ((mem_Tm G hr s).mpr h) v
  have := congrArg Finset.card e
  rwa [List.toFinset_card_of_nodup (rooted G hs).nodup,
    List.toFinset_card_of_nodup (rooted G hr).nodup] at this

theorem last_max (G : Forest n A R d) {r : ℕ} (hr : r < n) (l : List ℕ)
    (hl : l.Sublist (Tm n A d r)) (hne : l ≠ []) (e : ℕ) :
    l.getLastD e ∈ l ∧ ∀ x ∈ l, d r x ≤ d r (l.getLastD e) := by
  have h1 : l.getLastD e = l.getLast hne := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne]
    rfl
  rw [h1]
  refine ⟨List.getLast_mem hne, fun x hx => ?_⟩
  have hs := (Tm_sorted G hr).sublist hl
  rw [← List.dropLast_concat_getLast hne] at hs hx
  rcases List.mem_append.mp hx with h | h
  · exact (List.pairwise_append.mp hs).2.2 x h _ (List.mem_singleton_self _)
  · rw [List.mem_singleton.mp h]

/-- The chosen centre of a tree: every other vertex has at most half of the tree below it. -/
theorem cent_half (G : Forest n A R d) {t : ℕ} (ht : t < n) :
    R t (cent (Tm n A d) (Sm n A R d) t) ∧
    ∀ v, R (cent (Tm n A d) (Sm n A R d) t) v → v ≠ cent (Tm n A d) (Sm n A R d) t →
      2 * Sm n A R d (cent (Tm n A d) (Sm n A R d) t) v ≤ (Tm n A d t).length := by
  obtain ⟨c, hc⟩ : ∃ c, c = cent (Tm n A d) (Sm n A R d) t := ⟨_, rfl⟩
  rw [← hc]
  unfold cent at hc
  obtain ⟨l, hl⟩ : ∃ l, l = (Tm n A d t).filter
      fun v => (Tm n A d t).length ≤ 2 * Sm n A R d t v := ⟨_, rfl⟩
  rw [← hl] at hc
  have htl : t ∈ l := by
    rw [hl, List.mem_filter, decide_eq_true_eq, Sm_root G ht]
    exact ⟨(mem_Tm G ht t).mpr (G.refl t ht), by omega⟩
  obtain ⟨h1, h2⟩ := last_max G ht l (hl ▸ List.filter_sublist) (List.ne_nil_of_mem htl) t
  rw [← hc] at h1 h2
  rw [hl, List.mem_filter, decide_eq_true_eq] at h1
  obtain ⟨hcT, hcbig⟩ := h1
  have htc : R t c := (mem_Tm G ht c).mp hcT
  have hcn := (G.rlt _ _ htc).2
  refine ⟨htc, fun v hv hne => ?_⟩
  -- first the neighbours of the centre
  have nb : ∀ u ∈ A c, 2 * Sm n A R d c u ≤ (Tm n A d t).length := by
    intro u hu
    have hcu : R c u := G.step c c u (G.refl c hcn) hu
    have huc : u ≠ c := by
      rintro rfl
      rcases G.adj_d t u u htc hu with h | h <;> omega
    have hPc : Pm n A d c u = c := by
      rcases G.adj_d c c u (G.refl c hcn) hu with h | h
      · rw [G.d_self c hcn] at h; omega
      · exact Pm_eq G hcu (G.symm _ _ hu) h.symm
    have hmem : ∀ x, x ∈ desc n A R d c u ↔ Br A u c x := by
      intro x
      rw [desc_br_child G hcu huc, hPc]
    have htu : R t u := G.step t c u htc hu
    rcases G.adj_d t c u htc hu with h | h
    · -- `u` is the parent of `c`
      have hct : c ≠ t := by
        intro e
        rw [e, G.d_self t ht] at h
        omega
      have hP : Pm n A d t c = u := Pm_eq G htc hu h
      have e : desc n A R d c u = desc n A R d t t \ desc n A R d t c := by
        ext x
        rw [hmem, Finset.mem_sdiff, mem_desc G, mem_desc G]
        have := br_parent G htc hct x
        rw [hP] at this
        rw [this]
        exact and_congr_left' ⟨Anc_root G, fun h => h.1⟩
      have hsub : desc n A R d t c ⊆ desc n A R d t t := by
        intro x hx
        rw [mem_desc G] at hx ⊢
        exact Anc_root G hx.1
      have h3 := Finset.card_sdiff_of_subset hsub
      rw [← e] at h3
      have h4 := Sm_root G ht (A := A) (R := R) (d := d)
      unfold Sm at h4 hcbig ⊢
      omega
    · -- `u` is a child of `c`
      have hP : Pm n A d t u = c := Pm_eq G htu (G.symm _ _ hu) h.symm
      have hut : u ≠ t := by
        intro e
        rw [e, G.d_self t ht] at h
        omega
      have e : desc n A R d c u = desc n A R d t u := by
        ext x
        rw [hmem, desc_br_child G htu hut, hP]
      have : ¬ (Tm n A d t).length ≤ 2 * Sm n A R d t u := by
        intro hbig
        have : u ∈ l := by
          rw [hl, List.mem_filter, decide_eq_true_eq]
          exact ⟨(mem_Tm G ht u).mpr htu, hbig⟩
        have := h2 u this
        omega
      unfold Sm at this ⊢
      rw [e]
      omega
  obtain ⟨u, hu, ha⟩ := (Anc_root G hv).cases_child G hne.symm
  have huA := ((mem_ch G (G.refl c hcn)).mp hu).1
  have := Sm_mono G ha
  have := nb u huA
  omega

theorem top (G : Forest n A R d) {c θ : ℕ} (hc : c < n) (hbig : θ < Sm n A R d c c) :
    ∀ k u, d c u = k → R c u → Sm n A R d c u ≤ θ →
      ∃ z, R c z ∧ z ≠ c ∧ Anc n A R d c z u ∧ Sm n A R d c z ≤ θ ∧
        θ < Sm n A R d c (Pm n A d c z) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro u hk hu hsm
    have hne : u ≠ c := by
      intro e
      rw [e] at hsm
      omega
    obtain ⟨p1, p2, p3⟩ := par_facts G hu hne
    by_cases h : Sm n A R d c (Pm n A d c u) ≤ θ
    · obtain ⟨z, z1, z2, z3, z4, z5⟩ := ih _ (by omega) _ rfl p2 h
      exact ⟨z, z1, z2, Anc.trans G z3 ⟨hu, 1, by omega, rfl⟩, z4, z5⟩
    · exact ⟨u, hu, hne, Anc.self hu, hsm, by omega⟩

theorem Anc.comparable (G : Forest n A R d) {r a b x : ℕ} (ha : Anc n A R d r a x)
    (hb : Anc n A R d r b x) : Anc n A R d r a b ∨ Anc n A R d r b a := by
  have key : ∀ (a b i j : ℕ), i ≤ j → j ≤ d r x → R r x → (Pm n A d r)^[i] x = a →
      (Pm n A d r)^[j] x = b → Anc n A R d r b a := by
    intro a b i j hij hj hx ei ej
    have h1 := iter_facts G hx i (by omega)
    rw [ei] at h1
    refine ⟨h1.1, j - i, by omega, ?_⟩
    rw [← ei, ← Function.iterate_add_apply, show j - i + i = j by omega, ej]
  obtain ⟨hx, i, hi, ei⟩ := ha
  obtain ⟨_, j, hj, ej⟩ := hb
  rcases le_total i j with h | h
  · exact Or.inr (key a b i j h hj hx ei ej)
  · exact Or.inl (key b a j i h hi hx ej ei)

theorem last_leaf (G : Forest n A R d) {t : ℕ} (ht : t < n) :
    R t ((Tm n A d t).getLastD t) ∧
      ∀ w w', w ∈ A ((Tm n A d t).getLastD t) → w' ∈ A ((Tm n A d t).getLastD t) → w = w' := by
  have htT := (mem_Tm G ht t).mpr (G.refl t ht)
  obtain ⟨h1, h2⟩ := last_max G ht (Tm n A d t) (List.Sublist.refl _)
    (List.ne_nil_of_mem htT) t
  obtain ⟨r, hr⟩ : ∃ r, r = (Tm n A d t).getLastD t := ⟨_, rfl⟩
  rw [← hr] at h1 h2 ⊢
  have htr := (mem_Tm G ht r).mp h1
  have key : ∀ w ∈ A r, d t w + 1 = d t r := by
    intro w hw
    rcases G.adj_d t r w htr hw with h | h
    · exact h
    · have := h2 w ((mem_Tm G ht w).mpr (G.step t r w htr hw))
      omega
  exact ⟨htr, fun w w' hw hw' => G.uniq t r w w' htr hw hw' (key w hw) (key w' hw')⟩

end rooting

/-! ## The forest of an edge list -/

theorem mem_push (A : ℕ → List ℕ) (a b v w : ℕ) :
    w ∈ push A a b v ↔ (v = a ∧ w = b) ∨ w ∈ A v := by
  unfold push
  rw [Function.update_apply]
  split_ifs with h
  · subst h
    simp
  · simp [h]

theorem adjOf_append (l : List (ℕ × ℕ)) (e : ℕ × ℕ) :
    adjOf (l ++ [e]) = push (push (adjOf l) e.1 e.2) e.2 e.1 := by
  unfold adjOf
  rw [List.foldl_append]
  rfl

theorem mem_adjOf (es : List (ℕ × ℕ)) (v w : ℕ) :
    w ∈ adjOf es v ↔ (v, w) ∈ es ∨ (w, v) ∈ es := by
  induction es using List.reverseRecOn with
  | nil => simp [adjOf]
  | append_singleton l e ih =>
    obtain ⟨a, b⟩ := e
    rw [adjOf_append, mem_push, mem_push, ih]
    simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | h | h)
      · exact Or.inr (Or.inr ⟨h2, h1⟩)
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
    · rintro ((h | ⟨h1, h2⟩) | (h | ⟨h1, h2⟩))
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inl ⟨h2, h1⟩

theorem nodup_adjOf (es : List (ℕ × ℕ)) (hne : ∀ e ∈ es, e.1 ≠ e.2)
    (hnd : (es.map fun e => s(e.1, e.2)).Nodup) : ∀ v, (adjOf es v).Nodup := by
  induction es using List.reverseRecOn with
  | nil => intro v; simp [adjOf]
  | append_singleton l e ih =>
    obtain ⟨a, b⟩ := e
    rw [List.map_append, List.nodup_append] at hnd
    obtain ⟨hl, _, hd⟩ := hnd
    have hab : a ≠ b := hne (a, b) (by simp)
    have hnew : s(a, b) ∉ l.map fun e => s(e.1, e.2) := fun h => hd _ h _ (by simp) rfl
    have h1 : b ∉ adjOf l a := by
      rw [mem_adjOf]
      rintro (h | h)
      · exact hnew (List.mem_map.mpr ⟨_, h, rfl⟩)
      · exact hnew (List.mem_map.mpr ⟨_, h, Sym2.eq_swap⟩)
    have h2 : a ∉ adjOf l b := by
      rw [mem_adjOf]
      rintro (h | h)
      · exact hnew (List.mem_map.mpr ⟨_, h, Sym2.eq_swap⟩)
      · exact hnew (List.mem_map.mpr ⟨_, h, rfl⟩)
    have ih' := ih (fun e he => hne e (List.mem_append_left _ he)) hl
    intro v
    rw [adjOf_append]
    unfold push
    simp only [Function.update_apply]
    split_ifs with c1 c2 c3
    · exact absurd c2.symm hab
    · exact List.nodup_cons.mpr ⟨h2, ih' b⟩
    · exact List.nodup_cons.mpr ⟨h1, ih' a⟩
    · exact ih' v

section graph
variable {n : ℕ} (F : SimpleGraph (Fin n))

def Rf (r v : ℕ) : Prop := ∃ (hr : r < n) (hv : v < n), F.Reachable ⟨r, hr⟩ ⟨v, hv⟩

noncomputable def df (r v : ℕ) : ℕ :=
  if h : r < n ∧ v < n then F.dist ⟨r, h.1⟩ ⟨v, h.2⟩ else 0

def esOf (fs : List (Fin n × Fin n)) : List (ℕ × ℕ) := fs.map fun p => (p.1.val, p.2.val)

variable {F} {fs : List (Fin n × Fin n)}

theorem mem_adj_es (he : IsEdgeListOf F fs) (v w : ℕ) :
    w ∈ adjOf (esOf fs) v ↔ ∃ (hv : v < n) (hw : w < n), F.Adj ⟨v, hv⟩ ⟨w, hw⟩ := by
  rw [mem_adjOf]
  unfold esOf
  constructor
  · rintro (h | h)
    · obtain ⟨p, hp, e⟩ := List.mem_map.mp h
      rw [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨p.1.isLt, p.2.isLt, he.1 p hp⟩
    · obtain ⟨p, hp, e⟩ := List.mem_map.mp h
      rw [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨p.2.isLt, p.1.isLt, (he.1 p hp).symm⟩
  · rintro ⟨hv, hw, h⟩
    have := he.2.2 s(⟨v, hv⟩, ⟨w, hw⟩) h
    obtain ⟨p, hp, e⟩ := List.mem_map.mp this
    rcases Sym2.eq_iff.mp e with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (List.mem_map.mpr ⟨p, hp, by rw [h1, h2]⟩)
    · exact Or.inr (List.mem_map.mpr ⟨p, hp, by rw [h1, h2]⟩)

theorem nodup_adj_es (he : IsEdgeListOf F fs) : ∀ v, (adjOf (esOf fs) v).Nodup := by
  refine nodup_adjOf _ (fun e h => ?_) ?_
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
    exact fun e => (he.1 p hp).ne (Fin.ext e)
  · have e : ((esOf fs).map fun e => s(e.1, e.2)) =
        (fs.map fun p => s(p.1, p.2)).map (Sym2.map Fin.val) := by
      unfold esOf
      rw [List.map_map, List.map_map]
      rfl
    rw [e]
    exact he.2.1.map (Sym2.map.injective Fin.val_injective)

theorem Rf_iff (r v : Fin n) : Rf F r.val v.val ↔ F.Reachable r v :=
  ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨r.isLt, v.isLt, h⟩⟩

theorem df_eq (r v : Fin n) : df F r.val v.val = F.dist r v := by
  unfold df
  rw [dif_pos ⟨r.isLt, v.isLt⟩]

theorem forest (hF : F.IsAcyclic) (he : IsEdgeListOf F fs) :
    Forest n (adjOf (esOf fs)) (Rf F) (df F) := by
  have lift : ∀ r v, Rf F r v → ∃ a b : Fin n, a.val = r ∧ b.val = v ∧ F.Reachable a b :=
    fun r v ⟨hr, hv, h⟩ => ⟨⟨r, hr⟩, ⟨v, hv⟩, rfl, rfl, h⟩
  have adj : ∀ (v : Fin n) w, w ∈ adjOf (esOf fs) v.val → ∃ b : Fin n, b.val = w ∧ F.Adj v b := by
    intro v w h
    obtain ⟨_, hw, h⟩ := (mem_adj_es he _ _).mp h
    exact ⟨⟨w, hw⟩, rfl, h⟩
  refine
    { nodup := nodup_adj_es he
      symm := ?_
      lt := ?_
      refl := fun r hr => ⟨hr, hr, Reachable.refl _⟩
      step := ?_
      rsymm := fun r v ⟨hr, hv, h⟩ => ⟨hv, hr, h.symm⟩
      rtrans := fun r s v ⟨hr, _, h⟩ ⟨_, hv, h'⟩ => ⟨hr, hv, h.trans h'⟩
      rlt := fun r v ⟨hr, hv, _⟩ => ⟨hr, hv⟩
      d_self := ?_
      d_lt := ?_
      adj_d := ?_
      uniq := ?_
      ex := ?_ }
  · intro v w h
    obtain ⟨hv, hw, h⟩ := (mem_adj_es he _ _).mp h
    exact (mem_adj_es he _ _).mpr ⟨hw, hv, h.symm⟩
  · intro v w h
    obtain ⟨hv, hw, _⟩ := (mem_adj_es he _ _).mp h
    exact ⟨hv, hw⟩
  · intro r v w h ha
    obtain ⟨a, b, rfl, rfl, h'⟩ := lift r v h
    obtain ⟨c, rfl, hc⟩ := adj b w ha
    exact (Rf_iff _ _).mpr (h'.trans hc.reachable)
  · intro r hr
    have := df_eq (F := F) ⟨r, hr⟩ ⟨r, hr⟩
    rw [SimpleGraph.dist_self] at this
    exact this
  · intro r v h
    obtain ⟨a, b, rfl, rfl, h'⟩ := lift r v h
    rw [df_eq]
    obtain ⟨p, hp, hl⟩ := h'.exists_path_of_dist
    have := hp.length_lt
    rw [Fintype.card_fin] at this
    omega
  · intro r v w h ha
    obtain ⟨a, b, rfl, rfl, h'⟩ := lift r v h
    obtain ⟨c, rfl, hc⟩ := adj b w ha
    rw [df_eq, df_eq]
    exact fin_adj_d hF h' hc
  · intro r v u u' h ha ha' hd hd'
    obtain ⟨a, b, rfl, rfl, h'⟩ := lift r v h
    obtain ⟨c, rfl, hc⟩ := adj b u ha
    obtain ⟨c', rfl, hc'⟩ := adj b u' ha'
    rw [df_eq, df_eq] at hd hd'
    rw [fin_uniq hF h' hc hc' hd hd']
  · intro r v h hne
    obtain ⟨a, b, rfl, rfl, h'⟩ := lift r v h
    obtain ⟨u, hu, hd⟩ := fin_ex h' (fun e => hne (congrArg Fin.val e))
    exact ⟨u.val, (mem_adj_es he _ _).mpr ⟨b.isLt, u.isLt, hu⟩, by rw [df_eq, df_eq]; exact hd⟩

theorem br_iff (he : IsEdgeListOf F fs) (a b x : Fin n) :
    (F.deleteEdges {s(a, b)}).Reachable a x ↔ Br (adjOf (esOf fs)) a.val b.val x.val := by
  constructor
  · intro h
    rw [reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact Br.base
    | @tail y z _ hyz ih =>
      rw [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hyz
      refine Br.step _ _ ih ((mem_adj_es he _ _).mpr ⟨y.isLt, z.isLt, hyz.1⟩) ?_ ?_
      · rintro ⟨h1, h2⟩
        exact hyz.2 (Or.inl ⟨Fin.ext h1, Fin.ext h2⟩)
      · rintro ⟨h1, h2⟩
        exact hyz.2 (Or.inr ⟨Fin.ext h1, Fin.ext h2⟩)
  · intro h
    have key : ∀ w, Br (adjOf (esOf fs)) a.val b.val w →
        ∃ hw : w < n, (F.deleteEdges {s(a, b)}).Reachable a ⟨w, hw⟩ := by
      intro w hw
      induction hw with
      | base => exact ⟨a.isLt, Reachable.refl _⟩
      | step u w _ hw h1 h2 ih =>
        obtain ⟨hu, ih⟩ := ih
        obtain ⟨_, hwn, hadj⟩ := (mem_adj_es he _ _).mp hw
        refine ⟨hwn, ih.trans (Adj.reachable ?_)⟩
        rw [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
        refine ⟨hadj, ?_⟩
        rintro (⟨e1, e2⟩ | ⟨e1, e2⟩)
        · exact h1 ⟨congrArg Fin.val e1, congrArg Fin.val e2⟩
        · exact h2 ⟨congrArg Fin.val e1, congrArg Fin.val e2⟩
    exact (key _ h).2

theorem card_val (s : Finset (Fin n)) (t : Finset ℕ) (h : ∀ v : Fin n, v ∈ s ↔ v.val ∈ t)
    (ht : ∀ x ∈ t, x < n) : s.card = t.card := by
  have : s.map Fin.valEmbedding = t := by
    ext x
    rw [Finset.mem_map]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (h v).mp hv
    · intro hx
      exact ⟨⟨x, ht x hx⟩, (h _).mpr hx, rfl⟩
  rw [← this, Finset.card_map]

end graph

/-! ## The molecules -/

/-- The molecule written as the triple `e`. -/
def molOf (n : ℕ) (e : ℕ × ℕ × ℕ) (h : e.2.1 < n ∧ e.2.2 < n) : Molecule n :=
  if e.1 = 0 then .normal ⟨e.2.1, h.1⟩ ⟨e.2.2, h.2⟩ else .special ⟨e.2.1, h.1⟩

theorem decode {n : ℕ} (l : List (ℕ × ℕ × ℕ))
    (h : ∀ e ∈ l, e.2.1 < n ∧ e.2.2 < n ∧ (e.1 = 0 ∨ (e.1 = 1 ∧ e.2.1 = e.2.2)))
    (hnd : l.Nodup) :
    ∃ lM : List (Molecule n), lM.Nodup ∧ encode l = encMolecules lM ∧
      (∀ x y : Fin n, Molecule.normal x y ∈ lM ↔ (0, x.val, y.val) ∈ l) ∧
      (∀ r : Fin n, Molecule.special r ∈ lM ↔ (1, r.val, r.val) ∈ l) := by
  have hb : ∀ e ∈ l, e.2.1 < n ∧ e.2.2 < n := fun e he => ⟨(h e he).1, (h e he).2.1⟩
  have henc : ∀ e (he : e ∈ l), encMolecule (molOf n e (hb e he)) =
      [(e.1 : ℤ), (e.2.1 : ℤ), (e.2.2 : ℤ)] := by
    intro e he
    unfold molOf
    rcases (h e he).2.2 with h0 | ⟨h1, h2⟩
    · rw [if_pos h0, h0]; rfl
    · rw [if_neg (by omega), h1, ← h2]; rfl
  have hmap : ∀ (l' : List (ℕ × ℕ × ℕ)) (hb' : ∀ e ∈ l', e.2.1 < n ∧ e.2.2 < n),
      (∀ e ∈ l', e ∈ l) → (l'.pmap (molOf n) hb').map encMolecule =
        l'.map fun t => [(t.1 : ℤ), (t.2.1 : ℤ), (t.2.2 : ℤ)] := by
    intro l'
    induction l' with
    | nil => intros; rfl
    | cons a l' ih =>
      intro hb' hsub
      rw [List.pmap, List.map_cons, List.map_cons,
        ih _ (fun e he => hsub e (List.mem_cons_of_mem _ he)), henc a (hsub a List.mem_cons_self)]
  refine ⟨l.pmap (molOf n) hb, ?_, ?_, ?_, ?_⟩
  · refine List.Nodup.of_map encMolecule ?_
    rw [hmap l hb (fun _ h => h)]
    refine hnd.map (fun a b e => ?_)
    simp only [List.cons.injEq, Nat.cast_inj, and_true] at e
    exact Prod.ext e.1 (Prod.ext e.2.1 e.2.2)
  · unfold encode encMolecules
    rw [List.length_pmap]
    congr 1
    have : ∀ (l' : List (ℕ × ℕ × ℕ)) (hb' : ∀ e ∈ l', e.2.1 < n ∧ e.2.2 < n), (∀ e ∈ l', e ∈ l) →
        (l'.flatMap fun t => [(t.1 : ℤ), (t.2.1 : ℤ), (t.2.2 : ℤ)]) =
          (l'.pmap (molOf n) hb').flatMap encMolecule := by
      intro l'
      induction l' with
      | nil => intros; rfl
      | cons a l' ih =>
        intro hb' hsub
        rw [List.pmap, List.flatMap_cons, List.flatMap_cons,
          ih _ (fun e he => hsub e (List.mem_cons_of_mem _ he)), henc a (hsub a List.mem_cons_self)]
    exact this l hb (fun _ h => h)
  · intro x y
    rw [List.mem_pmap]
    constructor
    · rintro ⟨e, he, hm⟩
      have := congrArg encMolecule hm
      rw [henc e he] at this
      simp only [encMolecule, List.cons.injEq, and_true] at this
      have e1 : e = (0, x.val, y.val) :=
        Prod.ext (by exact_mod_cast this.1) (Prod.ext (by exact_mod_cast this.2.1)
          (by exact_mod_cast this.2.2))
      exact e1 ▸ he
    · intro he
      exact ⟨_, he, rfl⟩
  · intro r
    rw [List.mem_pmap]
    constructor
    · rintro ⟨e, he, hm⟩
      have := congrArg encMolecule hm
      rw [henc e he] at this
      simp only [encMolecule, List.cons.injEq, and_true] at this
      have e1 : e = (1, r.val, r.val) :=
        Prod.ext (by exact_mod_cast this.1) (Prod.ext (by exact_mod_cast this.2.1)
          (by exact_mod_cast this.2.2))
      exact e1 ▸ he
    · intro he
      exact ⟨_, he, rfl⟩

/-- **Correctness of the abstract output.** For a forest `F` with edge list `fs`, a rooted structure
exists for the adjacency lists of `fs`, and the abstract output for it encodes a `θ`-molecular
decomposition of `F`. -/
theorem theta_graph (n k θ : ℕ) (F : SimpleGraph (Fin n)) (fs : List (Fin n × Fin n))
    (hF : F.IsAcyclic) (hk : k = 0 → n = 1) (he : IsEdgeListOf F fs) :
    ∃ (T : ℕ → List ℕ) (P S : ℕ → ℕ → ℕ),
      Inst n (adjOf (fs.map fun p => (p.1.val, p.2.val))) T P S ∧
      ∃ lM : List (Molecule n), lM.Nodup ∧ encode (outUpto T P S θ n) = encMolecules lM ∧
        IsThetaDecomp F k θ lM.toFinset := by
  have G := forest hF he
  change ∃ (T : ℕ → List ℕ) (P S : ℕ → ℕ → ℕ), Inst n (adjOf (esOf fs)) T P S ∧ _
  obtain ⟨A, hA⟩ : ∃ A, A = adjOf (esOf fs) := ⟨_, rfl⟩
  rw [← hA] at G ⊢
  obtain ⟨T, hT⟩ : ∃ T, T = Tm n A (df F) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = Pm n A (df F) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = Sm n A (Rf F) (df F) := ⟨_, rfl⟩
  have I : Inst n A T P S := by rw [hT, hP, hS]; exact inst G
  refine ⟨T, P, S, I, ?_⟩
  have memT : ∀ t < n, ∀ v, v ∈ T t ↔ Rf F t v := fun t ht v => hT ▸ mem_Tm G ht v
  obtain ⟨Rt, hRt⟩ : ∃ Rt : ℕ → Prop, Rt = fun t => t < n ∧ ∀ t' < t, t ∉ T t' := ⟨_, rfl⟩
  have Rt_lt : ∀ t, Rt t → t < n := fun t h => by rw [hRt] at h; exact h.1
  have Rt_ex : ∀ v < n, ∃ t, Rt t ∧ Rf F t v := by
    intro v hv
    classical
    have ex : ∃ t, t < n ∧ Rf F t v := ⟨v, hv, G.refl v hv⟩
    obtain ⟨h1, h2⟩ := Nat.find_spec ex
    refine ⟨Nat.find ex, ?_, h2⟩
    rw [hRt]
    refine ⟨h1, fun t' ht' hmem => ?_⟩
    have ht'n : t' < n := by omega
    exact Nat.find_min ex ht' ⟨ht'n, G.rtrans _ _ _ ((memT t' ht'n _).mp hmem) h2⟩
  have Rt_uniq : ∀ t t' v, Rt t → Rt t' → Rf F t v → Rf F t' v → t = t' := by
    intro t t' v h h' hv hv'
    have key : ∀ a b, Rt a → Rt b → Rf F a b → ¬ a < b := by
      intro a b ha hb hab hlt
      have han := Rt_lt a ha
      rw [hRt] at hb
      exact hb.2 a hlt ((memT a han b).mpr hab)
    have h1 : Rf F t t' := G.rtrans _ _ _ hv (G.rsymm _ _ hv')
    have := key t t' h h' h1
    have := key t' t h' h (G.rsymm _ _ h1)
    omega
  -- the centre of a tree
  obtain ⟨C, hC⟩ : ∃ C : ℕ → ℕ, C = cent T S := ⟨_, rfl⟩
  have Cfacts : ∀ t < n, Rf F t (C t) ∧ C t < n ∧ (T (C t)).length = (T t).length ∧
      S (C t) (C t) = (T t).length ∧
      (∀ v, Rf F (C t) v ↔ Rf F t v) ∧
      ∀ v, Rf F (C t) v → v ≠ C t → 2 * S (C t) v ≤ (T t).length := by
    intro t ht
    have h := cent_half G ht
    rw [← hT, ← hS, ← hC] at h
    obtain ⟨h1, h2⟩ := h
    have hcn := (G.rlt _ _ h1).2
    have hlen : (T (C t)).length = (T t).length := by rw [hT]; exact len_eq G ht h1
    refine ⟨h1, hcn, hlen, ?_, fun v => ?_, h2⟩
    · rw [← hlen, hS, hT]; exact Sm_root G hcn
    · exact ⟨G.rtrans _ _ _ h1, G.rtrans _ _ _ (G.rsymm _ _ h1)⟩
  -- the triples
  have mem_comp : ∀ t < n, ∀ e, e ∈ compOut T P S θ t ↔
      ((T t).length ≤ 2 * θ ∧ e = (1, (T t).getLastD t, (T t).getLastD t)) ∨
      (¬ (T t).length ≤ 2 * θ ∧ ∃ v, Rf F (C t) v ∧ v ≠ C t ∧ S (C t) v ≤ θ ∧
        θ < S (C t) (P (C t) v) ∧ e = (0, v, P (C t) v)) := by
    intro t ht e
    obtain ⟨_, hcn, _, _, _, _⟩ := Cfacts t ht
    have R := I.rooted (C t) hcn
    have hdrop : ∀ v, v ∈ (T (C t)).drop 1 ↔ Rf F (C t) v ∧ v ≠ C t := by
      intro v
      have e : T (C t) = C t :: (T (C t)).drop 1 := by
        conv_lhs => rw [R.eq]
        conv_rhs => arg 2; rw [R.eq]
        rfl
      have hnd : (C t :: (T (C t)).drop 1).Nodup := e ▸ R.nodup
      rw [← memT _ hcn]
      constructor
      · intro h
        exact ⟨List.mem_of_mem_drop h, fun hv => (List.nodup_cons.mp hnd).1 (hv ▸ h)⟩
      · rintro ⟨h1, h2⟩
        rw [e] at h1
        exact (List.mem_cons.mp h1).resolve_left h2
    unfold compOut
    split_ifs with h
    · simp only [List.mem_singleton, h, true_and, not_true, false_and, or_false]
    · simp only [h, false_and, false_or, not_false_eq_true, true_and, List.mem_filterMap, ← hC]
      constructor
      · rintro ⟨v, hv, hc⟩
        unfold cut at hc
        split_ifs at hc with hc'
        obtain ⟨h1, h2⟩ := (hdrop v).mp hv
        exact ⟨v, h1, h2, hc'.1, hc'.2, (Option.some.inj hc).symm⟩
      · rintro ⟨v, h1, h2, h3, h4, rfl⟩
        refine ⟨v, (hdrop v).mpr ⟨h1, h2⟩, ?_⟩
        unfold cut
        rw [if_pos ⟨h3, h4⟩]
  have mem_out : ∀ e, e ∈ outUpto T P S θ n ↔ ∃ t, Rt t ∧ e ∈ compOut T P S θ t := by
    intro e
    unfold outUpto
    rw [List.mem_flatMap, hRt]
    constructor
    · rintro ⟨t, ht, h⟩
      split_ifs at h with h'
      · exact ⟨t, ⟨List.mem_range.mp ht, h'⟩, h⟩
      · simp at h
    · rintro ⟨t, ⟨ht, h'⟩, h⟩
      exact ⟨t, List.mem_range.mpr ht, by rw [if_pos h']; exact h⟩
  have par_c : ∀ c v, Rf F c v → v ≠ c → P c v ∈ A v ∧ Rf F c (P c v) ∧
      df F c (P c v) + 1 = df F c v := by
    intro c v h1 h2
    rw [hP]; exact par_facts G h1 h2
  have fst_mem : ∀ t < n, ∀ e ∈ compOut T P S θ t, Rf F t e.2.1 ∧ e.2.1 < n ∧ e.2.2 < n ∧
      (e.1 = 0 ∨ (e.1 = 1 ∧ e.2.1 = e.2.2)) := by
    intro t ht e h
    rcases (mem_comp t ht e).mp h with ⟨_, rfl⟩ | ⟨_, v, h1, h2, _, _, rfl⟩
    · have := (last_leaf G ht).1
      rw [← hT] at this
      exact ⟨this, (G.rlt _ _ this).2, (G.rlt _ _ this).2, Or.inr ⟨rfl, rfl⟩⟩
    · obtain ⟨_, p2, _⟩ := par_c _ _ h1 h2
      exact ⟨((Cfacts t ht).2.2.2.2.1 v).mp h1, (G.rlt _ _ h1).2, (G.rlt _ _ p2).2, Or.inl rfl⟩
  have hnd : (outUpto T P S θ n).Nodup := by
    unfold outUpto
    rw [List.nodup_flatMap]
    constructor
    · intro t ht
      rw [List.mem_range] at ht
      split_ifs
      · unfold compOut
        split_ifs
        · simp
        · rw [← hC]
          refine List.Nodup.filterMap (fun a a' b h h' => ?_)
            ((I.rooted _ (Cfacts t ht).2.1).nodup.sublist (List.drop_sublist _ _))
          unfold cut at h h'
          rw [Option.mem_def, Option.ite_none_right_eq_some] at h h'
          have e := (Option.some.inj h.2).trans (Option.some.inj h'.2).symm
          exact (Prod.mk.inj (Prod.mk.inj e).2).1
      · exact List.nodup_nil
    · refine List.Pairwise.imp_of_mem (R := (· ≠ ·)) (fun {a b} ha hb hab e h1 h2 => ?_)
        List.nodup_range
      rw [List.mem_range] at ha hb
      dsimp only at h1 h2
      split_ifs at h1 with r1
      swap
      · simp at h1
      split_ifs at h2 with r2
      swap
      · simp at h2
      exact hab (Rt_uniq a b e.2.1 (by rw [hRt]; exact ⟨ha, r1⟩) (by rw [hRt]; exact ⟨hb, r2⟩)
        (fst_mem a ha e h1).1 (fst_mem b hb e h2).1)
  obtain ⟨lM, lnd, lenc, lno, lsp⟩ := decode (n := n) (outUpto T P S θ n)
    (fun e he => by
      obtain ⟨t, ht, h⟩ := (mem_out e).mp he
      exact (fst_mem t (Rt_lt t ht) e h).2) hnd
  refine ⟨lM, lnd, lenc, ?_⟩
  obtain ⟨M, hM⟩ : ∃ M, M = lM.toFinset := ⟨_, rfl⟩
  rw [← hM]
  -- membership of molecules
  have Msp : ∀ r : Fin n, Molecule.special r ∈ M ↔
      ∃ t, Rt t ∧ (T t).length ≤ 2 * θ ∧ r.val = (T t).getLastD t := by
    intro r
    rw [hM, List.mem_toFinset, lsp, mem_out]
    refine exists_congr (fun t => and_congr_right (fun ht => ?_))
    rw [mem_comp t (Rt_lt t ht)]
    constructor
    · rintro (⟨h, e⟩ | ⟨_, v, _, _, _, _, e⟩)
      · exact ⟨h, (Prod.mk.inj (Prod.mk.inj e).2).1⟩
      · exact absurd (Prod.mk.inj e).1 (by omega)
    · rintro ⟨h, e⟩
      exact Or.inl ⟨h, by rw [← e]⟩
  have Mno : ∀ x y : Fin n, Molecule.normal x y ∈ M ↔
      ∃ t, Rt t ∧ ¬ (T t).length ≤ 2 * θ ∧ Rf F (C t) x.val ∧ x.val ≠ C t ∧ S (C t) x.val ≤ θ ∧
        θ < S (C t) y.val ∧ y.val = P (C t) x.val := by
    intro x y
    rw [hM, List.mem_toFinset, lno, mem_out]
    refine exists_congr (fun t => and_congr_right (fun ht => ?_))
    rw [mem_comp t (Rt_lt t ht)]
    constructor
    · rintro (⟨_, e⟩ | ⟨h, v, h1, h2, h3, h4, e⟩)
      · exact absurd (Prod.mk.inj e).1 (by omega)
      · obtain ⟨e1, e2⟩ := Prod.mk.inj (Prod.mk.inj e).2
        rw [← e1] at h1 h2 h3 h4 e2
        exact ⟨h, h1, h2, h3, e2 ▸ h4, e2⟩
    · rintro ⟨h, h1, h2, h3, h4, e⟩
      exact Or.inr ⟨h, x.val, h1, h2, h3, e ▸ h4, by rw [e]⟩
  -- vertex sets
  have mem_sp : ∀ r v : Fin n, v ∈ (Molecule.special r).verts F ↔ Rf F r.val v.val := by
    intro r v
    rw [Rf_iff]
    simp [Molecule.verts]
  have mem_no : ∀ x y v : Fin n, v ∈ (Molecule.normal x y).verts F ↔ Br A x.val y.val v.val := by
    intro x y v
    rw [hA, ← br_iff he]
    simp [Molecule.verts]
  have card_comp : ∀ t < n, ∀ r : Fin n, Rf F t r.val →
      ((Molecule.special r).verts F).card = (T t).length := by
    intro t ht r hr
    have R := I.rooted t ht
    rw [← List.toFinset_card_of_nodup R.nodup]
    refine card_val _ _ (fun v => ?_) (fun x hx => R.lt x (List.mem_toFinset.mp hx))
    rw [mem_sp, List.mem_toFinset, memT t ht]
    exact ⟨G.rtrans _ _ _ hr, G.rtrans _ _ _ (G.rsymm _ _ hr)⟩
  have br_desc : ∀ c v : ℕ, Rf F c v → v ≠ c → ∀ w, Br A v (P c v) w ↔ Anc n A (Rf F) (df F) c v w := by
    intro c v h1 h2 w
    rw [hP]; exact br_child G h1 h2 w
  have br_co : ∀ c v : ℕ, Rf F c v → v ≠ c → ∀ w, Br A (P c v) v w ↔
      Rf F c w ∧ ¬ Anc n A (Rf F) (df F) c v w := by
    intro c v h1 h2 w
    rw [hP]; exact br_parent G h1 h2 w
  have card_desc : ∀ (c : ℕ) (x y : Fin n), Rf F c x.val → x.val ≠ c → y.val = P c x.val →
      ((Molecule.normal x y).verts F).card = S c x.val := by
    intro c x y h1 h2 e
    rw [hS]
    unfold Sm
    refine card_val _ _ (fun v => ?_) (fun w hw => (G.rlt _ _ ((mem_desc G).mp hw).1).2)
    rw [mem_no, e, br_desc c _ h1 h2, mem_desc G]
  have S_mono : ∀ c a b, Anc n A (Rf F) (df F) c a b → S c b ≤ S c a := by
    intro c a b h; rw [hS]; exact Sm_mono G h
  have highest : ∀ t < n, ¬ (T t).length ≤ 2 * θ → ∀ u, Rf F (C t) u → S (C t) u ≤ θ →
      ∃ z, Rf F (C t) z ∧ z ≠ C t ∧ Anc n A (Rf F) (df F) (C t) z u ∧ S (C t) z ≤ θ ∧
        θ < S (C t) (P (C t) z) := by
    intro t ht hbig u hu hsm
    obtain ⟨_, hcn, _, hroot, _, _⟩ := Cfacts t ht
    have := top G (θ := θ) hcn (by rw [← hS, hroot]; omega) _ u rfl hu (hS ▸ hsm)
    rw [← hS, ← hP] at this
    exact this
  -- the molecules of a tree
  have in_tree : ∀ μ ∈ M, ∀ v ∈ μ.verts F, ∃ t, Rt t ∧ Rf F t v.val ∧
      (((T t).length ≤ 2 * θ ∧ ∃ r : Fin n, μ = .special r ∧ r.val = (T t).getLastD t) ∨
       (¬ (T t).length ≤ 2 * θ ∧ ∃ x y : Fin n, μ = .normal x y ∧ Rf F (C t) x.val ∧
          x.val ≠ C t ∧ S (C t) x.val ≤ θ ∧ θ < S (C t) y.val ∧ y.val = P (C t) x.val ∧
          Anc n A (Rf F) (df F) (C t) x.val v.val)) := by
    intro μ hμ v hv
    cases μ with
    | special r =>
      obtain ⟨t, ht, hsm, e⟩ := (Msp r).mp hμ
      have htn := Rt_lt t ht
      have htr : Rf F t r.val := by
        have := (last_leaf G htn).1
        rw [← hT, ← e] at this
        exact this
      rw [mem_sp] at hv
      exact ⟨t, ht, G.rtrans _ _ _ htr hv, Or.inl ⟨hsm, r, rfl, e⟩⟩
    | normal x y =>
      obtain ⟨t, ht, hbig, h1, h2, h3, h4, e⟩ := (Mno x y).mp hμ
      have htn := Rt_lt t ht
      rw [mem_no, e, br_desc _ _ h1 h2] at hv
      exact ⟨t, ht, ((Cfacts t htn).2.2.2.2.1 _).mp hv.1,
        Or.inr ⟨hbig, x, y, rfl, h1, h2, h3, h4, e, hv⟩⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro μ hμ
    cases μ with
    | special r => trivial
    | normal x y =>
      obtain ⟨t, _, _, h1, h2, _, _, e⟩ := (Mno x y).mp hμ
      have := (par_c _ _ h1 h2).1
      rw [← e, hA, mem_adj_es he] at this
      obtain ⟨_, _, h⟩ := this
      exact h
  · intro μ hμ ν hν hne
    rw [Finset.disjoint_left]
    intro v hvμ hvν
    obtain ⟨t, ht, htv, h⟩ := in_tree μ hμ v hvμ
    obtain ⟨t', ht', htv', h'⟩ := in_tree ν hν v hvν
    obtain rfl := Rt_uniq t t' _ ht ht' htv htv'
    rcases h with ⟨hsm, r, rfl, e⟩ | ⟨hbig, x, y, rfl, h1, h2, h3, h4, ey, ha⟩
    · rcases h' with ⟨_, r', rfl, e'⟩ | ⟨hbig, _⟩
      · exact hne (by rw [Fin.ext (e.trans e'.symm)])
      · exact hbig hsm
    · rcases h' with ⟨hsm, _⟩ | ⟨_, x', y', rfl, h1', h2', h3', h4', ey', ha'⟩
      · exact hbig hsm
      have key : ∀ a b : ℕ, Anc n A (Rf F) (df F) (C t) a b → a ≠ b → S (C t) a ≤ θ →
          θ < S (C t) (P (C t) b) → False := by
        intro a b h hab ha hb
        have := (h.up G hab).2
        rw [← hP] at this
        have := S_mono _ _ _ this
        omega
      have hxx : x.val = x'.val := by
        by_contra hxx
        rcases Anc.comparable G ha ha' with h | h
        · exact key _ _ h hxx h3 (ey' ▸ h4')
        · exact key _ _ h (Ne.symm hxx) h3' (ey ▸ h4)
      have exx : x = x' := Fin.ext hxx
      subst exx
      exact hne (by rw [Fin.ext (ey.trans ey'.symm)])
  · intro x y hxy ν hν hy
    obtain ⟨t, ht, hbig, h1, h2, h3, h4, e⟩ := (Mno x y).mp hxy
    have htn := Rt_lt t ht
    obtain ⟨t', ht', htv', h'⟩ := in_tree ν hν y hy
    have hty : Rf F t y.val := ((Cfacts t htn).2.2.2.2.1 _).mp (e ▸ (par_c _ _ h1 h2).2.1)
    obtain rfl := Rt_uniq t t' _ ht ht' hty htv'
    rcases h' with ⟨hsm, _⟩ | ⟨_, x', y', rfl, _, _, h3', _, _, ha'⟩
    · exact hbig hsm
    · have := S_mono _ _ _ ha'
      omega
  · intro v hv
    obtain ⟨t, ht, htv⟩ := Rt_ex v.val v.isLt
    have htn := Rt_lt t ht
    rw [card_comp t htn v htv] at hv
    have hl := (last_leaf G htn).1
    rw [← hT] at hl
    have hln := (G.rlt _ _ hl).2
    refine ⟨⟨_, hln⟩, (Msp _).mpr ⟨t, ht, hv, rfl⟩, ?_⟩
    exact (Rf_iff v ⟨_, hln⟩).mp (G.rtrans _ _ _ (G.rsymm _ _ htv) hl)
  · intro r hr
    obtain ⟨t, ht, hsm, e⟩ := (Msp r).mp hr
    have htn := Rt_lt t ht
    have htr := (last_leaf G htn).1
    rw [← hT, ← e] at htr
    rw [card_comp t htn r htr]
    exact hsm
  · intro r hr
    obtain ⟨t, ht, _, e⟩ := (Msp r).mp hr
    have htn := Rt_lt t ht
    have hleaf := (last_leaf G htn).2
    rw [← hT, ← e] at hleaf
    unfold Slack deg
    classical
    by_cases hk0 : k = 0
    · have hn1 := hk hk0
      rw [hk0, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w _ h
      exact h.ne (Fin.ext (by have := r.isLt; have := w.isLt; omega))
    · refine le_trans (Finset.card_le_one.mpr (fun a ha b hb => ?_)) (by omega)
      rw [Finset.mem_filter] at ha hb
      refine Fin.ext (hleaf a.val b.val ?_ ?_)
      · rw [hA, mem_adj_es he]; exact ⟨r.isLt, a.isLt, ha.2⟩
      · rw [hA, mem_adj_es he]; exact ⟨r.isLt, b.isLt, hb.2⟩
  · intro x y hxy
    obtain ⟨t, _, _, h1, h2, h3, _, e⟩ := (Mno x y).mp hxy
    rw [card_desc _ x y h1 h2 e]
    exact h3
  · rintro x y hxy hnot ⟨v, hv, hfree⟩
    obtain ⟨t, ht, htx⟩ := Rt_ex x.val x.isLt
    have htn := Rt_lt t ht
    have hxyA : y.val ∈ A x.val := by
      rw [hA, mem_adj_es he]; exact ⟨x.isLt, y.isLt, hxy⟩
    have hvx : Rf F x.val v.val := by
      rw [Rf_iff]
      have : (F.deleteEdges {s(x, y)}).Reachable x v := by
        simpa [Molecule.verts] using hv
      exact this.mono (deleteEdges_le _)
    have htv : Rf F t v.val := G.rtrans _ _ _ htx hvx
    by_cases hsm : (T t).length ≤ 2 * θ
    · exfalso
      have hl := (last_leaf G htn).1
      rw [← hT] at hl
      have hln := (G.rlt _ _ hl).2
      refine hfree ⟨_, (Msp ⟨_, hln⟩).mpr ⟨t, ht, hsm, rfl⟩, ?_⟩
      rw [mem_sp]
      exact G.rtrans _ _ _ (G.rsymm _ _ hl) htv
    obtain ⟨_, hcn, hlen, hroot, hiff, hhalf⟩ := Cfacts t htn
    have hcx : Rf F (C t) x.val := (hiff _).mpr htx
    have hcy : Rf F (C t) y.val := G.step _ _ _ hcx hxyA
    rcases G.adj_d (C t) x.val y.val hcx hxyA with h | h
    · have hxc : x.val ≠ C t := by
        intro e
        rw [e, G.d_self _ hcn] at h
        omega
      have ey : y.val = P (C t) x.val := by rw [hP]; exact (Pm_eq G hcx hxyA h).symm
      rw [card_desc _ x y hcx hxc ey]
      by_contra hcon
      obtain ⟨z, z1, z2, z3, z4, z5⟩ := highest t htn hsm x.val hcx (by omega)
      obtain ⟨_, p2, _⟩ := par_c _ _ z1 z2
      have hzn := (G.rlt _ _ z1).2
      have hpn := (G.rlt _ _ p2).2
      have hmem : Molecule.normal (⟨z, hzn⟩ : Fin n) ⟨_, hpn⟩ ∈ M :=
        (Mno _ _).mpr ⟨t, ht, hsm, z1, z2, z4, z5, rfl⟩
      refine hfree ⟨_, hmem, ?_⟩
      have hvd : Anc n A (Rf F) (df F) (C t) x.val v.val := by
        rw [mem_no, ey, br_desc _ _ hcx hxc] at hv
        exact hv
      rw [mem_no]
      exact (br_desc _ _ z1 z2 _).mpr (Anc.trans G z3 hvd)
    · have hyc : y.val ≠ C t := by
        intro e
        rw [e, G.d_self _ hcn] at h
        omega
      have ex : x.val = P (C t) y.val := by
        rw [hP]; exact (Pm_eq G hcy (G.symm _ _ hxyA) h.symm).symm
      have R := I.rooted (C t) hcn
      have hsub : desc n A (Rf F) (df F) (C t) y.val ⊆ (T (C t)).toFinset := by
        intro w hw
        rw [List.mem_toFinset, memT _ hcn]
        exact ((mem_desc G).mp hw).1
      have hcard : ((Molecule.normal x y).verts F).card =
          ((T (C t)).toFinset \ desc n A (Rf F) (df F) (C t) y.val).card := by
        refine card_val _ _ (fun w => ?_) (fun w hw => ?_)
        · rw [mem_no, ex, br_co _ _ hcy hyc, Finset.mem_sdiff, List.mem_toFinset, memT _ hcn,
            mem_desc G]
        · exact R.lt w (List.mem_toFinset.mp (Finset.mem_sdiff.mp hw).1)
      rw [hcard, Finset.card_sdiff_of_subset hsub, List.toFinset_card_of_nodup R.nodup, hlen]
      have h2 := hhalf _ hcy hyc
      have : (desc n A (Rf F) (df F) (C t) y.val).card = S (C t) y.val := by rw [hS]; rfl
      omega

end MinDegST.Theta
end

section
set_option autoImplicit false

namespace MinDegST.AddOne
open MinDegST.RAM MinDegST.Theta CongruencyTU

theorem chk_lemma_14_3 :
    ∃ (P : CongruencyTU.Program) (width : ℕ) (K : ℝ), Deterministic P ∧ 0 < K ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (k : ℕ) (F : SimpleGraph (Fin n))
        (fs : List (Fin n × Fin n)) (θ : ℕ),
        G.Connected → HasSpanningTreeLE G k → k < n →
        IsForestOf G F → Feasible k F → IsEdgeListOf F fs → 1 ≤ θ → θ ≤ n →
          WordBounded P (encThetaInput n k θ fs) width n ∧
          HaltsWithin P (encThetaInput n k θ fs) (K * (n : ℝ) + K)
            (fun out => ∃ lM : List (Molecule n), lM.Nodup ∧ out = encMolecules lM ∧
              IsThetaDecomp F k θ lM.toFinset) := by
  refine ⟨program prog, Nat.size 1000 + 1, 1000, deterministic_program _, by norm_num, ?_⟩
  intro n G k F fs θ hG hspan hkn hF _ he _ hθ
  -- `k = 0` forces `n = 1`
  have hk0 : k = 0 → n = 1 := by
    intro hk
    obtain ⟨T, ⟨_, hT⟩, hdeg⟩ := hspan
    by_contra hne
    have h2 : 1 < n := by omega
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr h2
    obtain ⟨w, hw⟩ := hT.connected.preconnected.exists_adj_of_nontrivial (⟨0, by omega⟩ : Fin n)
    have := hdeg ⟨0, by omega⟩
    unfold deg at this
    classical
    rw [hk, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at this
    exact this (Finset.mem_univ w) hw
  -- a forest of a connected graph has fewer than `n` edges
  have hm : fs.length ≤ n := by
    classical
    obtain ⟨T, hFT, _, hT⟩ := hG.exists_isTree_le_of_le_of_isAcyclic hF.1 hF.2
    have h1 := hT.card_edgeFinset
    rw [Fintype.card_fin] at h1
    have h2 : (fs.map fun p => s(p.1, p.2)).toFinset ⊆ T.edgeFinset := by
      intro e h
      rw [List.mem_toFinset, List.mem_map] at h
      obtain ⟨p, hp, rfl⟩ := h
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact hFT (he.1 p hp)
    have h3 := Finset.card_le_card h2
    rw [List.toFinset_card_of_nodup he.2.1, List.length_map] at h3
    omega
  obtain ⟨T, P, S, I, lM, lnd, lenc, ldec⟩ := theta_graph n k θ F fs hF.2 hk0 he
  obtain ⟨es, hes⟩ : ∃ es : List (ℕ × ℕ), es = fs.map fun p => (p.1.val, p.2.val) := ⟨_, rfl⟩
  rw [← hes] at I
  have heslen : es.length = fs.length := by rw [hes, List.length_map]
  have hesn : ∀ e ∈ es, e.1 < n ∧ e.2 < n := by
    intro e h
    rw [hes] at h
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp h
    exact ⟨p.1.isLt, p.2.isLt⟩
  have hpairs : ∀ l : List (Fin n × Fin n), (encPairs l).length = 2 * l.length ∧
      ∀ i (hi : i < l.length), (encPairs l)[2 * i]? = some (l[i].1.val : ℤ) ∧
        (encPairs l)[2 * i + 1]? = some (l[i].2.val : ℤ) := by
    intro l
    induction l with
    | nil => exact ⟨rfl, fun i hi => by simp at hi⟩
    | cons a l ih =>
      have e : encPairs (a :: l) = (a.1.val : ℤ) :: (a.2.val : ℤ) :: encPairs l := rfl
      refine ⟨by rw [e]; simp only [List.length_cons, ih.1]; omega, fun i hi => ?_⟩
      rw [e]
      cases i with
      | zero => simp
      | succ i =>
        have := ih.2 i (by simpa using hi)
        rw [show 2 * (i + 1) = 2 * i + 1 + 1 by omega]
        simpa using this
  have hI : encThetaInput n k θ fs =
      (n : ℤ) :: (k : ℤ) :: (θ : ℤ) :: (fs.length : ℤ) :: encPairs fs := rfl
  have hIlen : (encThetaInput n k θ fs).length = 4 + 2 * es.length := by
    rw [hI, heslen]
    simp only [List.length_cons, (hpairs fs).1]
    omega
  obtain ⟨σ0, hσ0⟩ : ∃ σ0 : Regs, σ0 = (initState (encThetaInput n k θ fs)).reg := ⟨_, rfl⟩
  have sk : ∀ j, σ0 (j + 1) = (encThetaInput n k θ fs).getD j 0 := by
    intro j
    rw [hσ0]
    simp [initState]
  have s0 : σ0 0 = ((4 + 2 * es.length : ℕ) : ℤ) := by
    rw [hσ0, ← hIlen]; rfl
  have s1 : σ0 1 = (n : ℤ) := by rw [sk 0, hI]; rfl
  have s2 : σ0 2 = (k : ℤ) := by rw [sk 1, hI]; rfl
  have s3 : σ0 3 = (θ : ℤ) := by rw [sk 2, hI]; rfl
  have s4 : σ0 4 = (es.length : ℤ) := by rw [sk 3, hI, heslen]; rfl
  have sinp : ∀ i (hi : i < es.length), σ0 (5 + 2 * i) = (es[i].1 : ℤ) ∧
      σ0 (6 + 2 * i) = (es[i].2 : ℤ) := by
    intro i hi
    have hi' : i < fs.length := by omega
    have h := (hpairs fs).2 i hi'
    have e : es[i] = (fs[i].1.val, fs[i].2.val) := by simp [hes]
    have g : ∀ j, (encThetaInput n k θ fs).getD (j + 4) 0 = (encPairs fs).getD j 0 := by
      intro j; rw [hI]; rfl
    rw [e, show 5 + 2 * i = (2 * i + 4) + 1 by omega,
      show 6 + 2 * i = (2 * i + 1 + 4) + 1 by omega, sk, sk, g, g,
      List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, h.1, h.2]
    exact ⟨rfl, rfl⟩
  have sz : ∀ a, 4 + 2 * es.length < a → σ0 a = 0 := by
    intro a ha
    obtain ⟨j, rfl⟩ : ∃ j, a = j + 1 := ⟨a - 1, by omega⟩
    rw [sk, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl
  have hbinit : Bounded (1000 * (n + 2)) (initState (encThetaInput n k θ fs)).reg := by
    refine bounded_init _ (by rw [hIlen]; omega) (fun z hz => ?_)
    rw [hI] at hz
    simp only [List.mem_cons] at hz
    rcases hz with rfl | rfl | rfl | rfl | hz
    · rw [Int.natAbs_natCast]; omega
    · rw [Int.natAbs_natCast]; omega
    · rw [Int.natAbs_natCast]; omega
    · rw [Int.natAbs_natCast]; omega
    · unfold encPairs at hz
      rw [List.mem_flatMap] at hz
      obtain ⟨p, _, hz⟩ := hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      have := p.1.isLt
      have := p.2.isLt
      rcases hz with rfl | rfl <;> rw [Int.natAbs_natCast] <;> omega
  have hrun := prog_spec n k θ es T P S I hkn.le hθ (by omega) hesn σ0 s0 s1 s2 s3 s4 sinp sz
    (hσ0 ▸ hbinit)
  rw [hσ0] at hrun
  refine haltsWithin_of_runs (V := 1000 * (n + 2)) (C := 1000) hbinit le_rfl (r_mono hrun ?_)
  rintro t σ' ⟨ht, h0, hout⟩
  refine ⟨?_, lM, lnd, ?_, ldec⟩
  · have : (t : ℝ) ≤ 1000 * (n : ℝ) + 1000 := by exact_mod_cast ht
    exact this
  · rw [← lenc]
    exact outputRegs_eq h0 hout

end MinDegST.AddOne
end

theorem solution : type_of% @MinDegST.AddOne.chk_lemma_14_3 := @MinDegST.AddOne.chk_lemma_14_3
