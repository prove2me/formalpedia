-- Prove2me | solution 1 for MinDegST.AddOne.lemma_14_4
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T17:38:24.049907+00:00
-- url     : https://prove2.me/submissions/acb34404-695a-479d-92b0-5b414f9f9936

import Mathlib.Tactic
import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt
import Definitions.hex_3b.hex_0b.Def_CongruencyTU_Machine
import Definitions.hex_70.hex_f7.Def_MinDegST_AddOne_Machine
import Mathlib
import Definitions.hex_0f.hex_30.Def_MinDegST_AddOne_Graph
import Definitions.hex_5c.hex_df.Def_MinDegST_RegionProgram
import Definitions.hex_23.hex_9b.Def_MinDegST_ReductionProgram
import Definitions.hex_14.hex_aa.Def_MinDegST_AddOne_Molecules
import Definitions.hex_c6.hex_c7.Def_MinDegST_AddOne_Inputs
import Theorems.hex_dd.hex_76.Thm_MinDegST_Red_reduction_prog_spec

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
/-! Helpers for the final solution (copies of the helpers of Lemma 14.6). -/

set_option autoImplicit false

open Classical

namespace MinDegST.Red

open MinDegST.AddOne MinDegST.RAM MinDegST.Reg SimpleGraph CongruencyTU Function

variable {n : ℕ}

theorem eadj_snoc' (es : List (ℕ × ℕ)) (e : ℕ × ℕ) : eadj (es ++ [e]) = addEdge (eadj es) e := by
  simp [eadj]

theorem mem_eadj' (es : List (ℕ × ℕ)) (v w : ℕ) : w ∈ eadj es v ↔ (v, w) ∈ es ∨ (w, v) ∈ es := by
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
    rw [eadj_snoc']
    unfold addEdge
    rw [step, step, ih]
    simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq]
    tauto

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
  rw [mem_eadj']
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
      rcases (mem_eadj' es a b).1 h with h | h
      exacts [fresh.1 h, fresh.2 h]
    have nb : a ∉ eadj es b := fun h => by
      rcases (mem_eadj' es b a).1 h with h | h
      exacts [fresh.2 h, fresh.1 h]
    rw [eadj_snoc']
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

lemma deg_le (H : SimpleGraph (Fin n)) (v : Fin n) : deg H v ≤ n := by
  unfold deg
  exact le_trans (Finset.card_filter_le _ _) (by simp)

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

theorem input4_length' (n k u : ℕ) (vs : List ℕ) (dF : ℕ → ℕ) (gs fs : List (ℕ × ℕ)) :
    (MinDegST.Red.input4 n k u vs dF gs fs).length
      = 6 + 2 * vs.length + 2 * gs.length + 2 * fs.length := by
  have e1 : ∀ es : List (ℕ × ℕ), (pairs es).length = 2 * es.length := by
    intro es
    induction es with
    | nil => rfl
    | cons e t ih =>
      simp only [pairs, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
        at ih ⊢
      omega
  have e2 : (vs.flatMap fun v => [v, dF v]).length = 2 * vs.length := by
    induction vs with
    | nil => rfl
    | cons a t ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢
      omega
  simp only [input4, List.length_append, List.length_cons, List.length_nil, e1, e2]
  omega

end MinDegST.Red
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

end MinDegST.Reg
end

section
/-! Pure facts about the history with records: it only depends on the records of covered nodes, and
every covered node has a duplicate-free reduction tree inside its region. -/

set_option autoImplicit false

namespace MinDegST.Red

open MinDegST.Reg

variable {adj : ℕ → List ℕ} {path : ℕ → ℕ → Finset ℕ} {pr : ℕ → ℕ} {Q0 Q : Finset (Finset ℕ)}
variable {X Y A X' Y' A' : ℕ → ℕ}

theorem sub_step {Q : Finset (Finset ℕ)} {P R : Finset ℕ} (hR : R ∈ Q) :
    ∃ R' ∈ insert (merged Q P) (Q.filter fun R => ¬ (R ∩ P).Nonempty), R ⊆ R' := by
  by_cases h : (R ∩ P).Nonempty
  · refine ⟨_, Finset.mem_insert_self _ _, fun v hv => ?_⟩
    exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨R, Finset.mem_filter.2 ⟨hR, h⟩, hv⟩)
  · exact ⟨R, Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hR, h⟩), Finset.Subset.refl _⟩

theorem Hist.init_sub (h : Hist adj path pr Q0 X Y A Q) : ∀ R ∈ Q0, ∃ R' ∈ Q, R ⊆ R' := by
  induction h with
  | init => exact fun R hR => ⟨R, hR, Finset.Subset.refl _⟩
  | step Q x y R₁ R₂ _ _ _ _ _ _ _ _ ih =>
    intro R hR
    obtain ⟨R', hR', h1⟩ := ih R hR
    obtain ⟨R'', hR'', h2⟩ := sub_step (P := path x y) hR'
    exact ⟨R'', hR'', h1.trans h2⟩

theorem _root_.MinDegST.Red.RTree.unique {slk : ℕ → Prop} {X Y : ℕ → ℕ} {w : ℕ} {Z Z' : List ℕ}
    (h : RTree slk X Y w Z) (h' : RTree slk X Y w Z') : Z = Z' := by
  induction h generalizing Z' with
  | leaf w hs =>
    cases h' with
    | leaf => rfl
    | node _ _ _ hn => exact absurd hs hn
  | node w Zx Zy hn _ _ ihx ihy =>
    cases h' with
    | leaf _ hs => exact absurd hs hn
    | node _ Zx' Zy' _ hx hy => rw [ihx hx, ihy hy]

/-- Every covered node has a duplicate-free reduction tree inside its region, and the records
used by that tree point into the region. -/
theorem Hist.tree {T : Finset ℕ} {slk : ℕ → Prop} [DecidablePred slk]
    (hP : IsPathFun T pr path)
    (h : Hist adj path pr (MinDegST.Reg.init T slk) X Y A Q) :
    (∀ R ∈ Q, R ⊆ T) ∧ (∀ R ∈ Q, ∀ S ∈ Q, ∀ v, v ∈ R → v ∈ S → R = S) ∧
    ∀ R ∈ Q, ∀ w ∈ R, ∃ Z, RTree slk X Y w Z ∧ Z.Nodup ∧
      ∀ z ∈ Z, z ∈ R ∧ (¬ slk z → X z ∈ R ∧ Y z ∈ R ∧ A z ∈ R) := by
  induction h with
  | init =>
    have mem : ∀ R ∈ MinDegST.Reg.init T slk, ∃ a ∈ T, slk a ∧ R = {a} := by
      intro R hR
      unfold MinDegST.Reg.init at hR
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hR
      exact ⟨a, (Finset.mem_filter.1 ha).1, (Finset.mem_filter.1 ha).2, rfl⟩
    refine ⟨fun R hR => ?_, fun R hR S hS v h1 h2 => ?_, fun R hR w hw => ?_⟩
    · obtain ⟨a, ha, _, rfl⟩ := mem R hR
      simpa using ha
    · obtain ⟨a, _, _, rfl⟩ := mem R hR
      obtain ⟨b, _, _, rfl⟩ := mem S hS
      rw [Finset.mem_singleton] at h1 h2
      rw [← h1, ← h2]
    · obtain ⟨a, _, hs, rfl⟩ := mem R hR
      rw [Finset.mem_singleton] at hw
      subst hw
      refine ⟨[w], .leaf w hs, List.nodup_singleton _, fun z hz => ?_⟩
      rw [List.mem_singleton] at hz
      subst hz
      exact ⟨Finset.mem_singleton_self _, fun h => absurd hs h⟩
  | step Q x y R₁ R₂ hh h1 h2 h12 hx hy hxy hrec ih =>
    obtain ⟨sub, disj, tr⟩ := ih
    have hxT := sub R₁ h1 hx
    have hyT := sub R₂ h2 hy
    have hPT := hP.sub x hxT y hyT
    have hxP := hP.left x hxT y hyT
    have hyP := hP.right x hxT y hyT
    have meet1 : (R₁ ∩ path x y).Nonempty := ⟨x, Finset.mem_inter.2 ⟨hx, hxP⟩⟩
    have meet2 : (R₂ ∩ path x y).Nonempty := ⟨y, Finset.mem_inter.2 ⟨hy, hyP⟩⟩
    have inM : ∀ R ∈ Q, (R ∩ path x y).Nonempty → R ⊆ merged Q (path x y) := by
      intro R hR hm v hv
      exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨R, Finset.mem_filter.2 ⟨hR, hm⟩, hv⟩)
    have Mmem : ∀ v ∈ merged Q (path x y),
        (∃ R ∈ Q, (R ∩ path x y).Nonempty ∧ v ∈ R) ∨ v ∈ path x y := by
      intro v hv
      rcases Finset.mem_union.1 hv with hv | hv
      · obtain ⟨R, hR, hvR⟩ := Finset.mem_biUnion.1 hv
        exact Or.inl ⟨R, (Finset.mem_filter.1 hR).1, (Finset.mem_filter.1 hR).2, hvR⟩
      · exact Or.inr hv
    have apart : ∀ S ∈ Q, ¬ (S ∩ path x y).Nonempty → ∀ v ∈ S, v ∉ merged Q (path x y) := by
      intro S hS hn v hvS hvM
      rcases Mmem v hvM with ⟨R, hR, hm, hvR⟩ | hvP
      · exact hn (disj R hR S hS v hvR hvS ▸ hm)
      · exact hn ⟨v, Finset.mem_inter.2 ⟨hvS, hvP⟩⟩
    refine ⟨fun R hR => ?_, fun R hR S hS v hvR hvS => ?_, fun R hR w hw => ?_⟩
    · rcases Finset.mem_insert.1 hR with rfl | hR
      · intro v hv
        rcases Mmem v hv with ⟨R', hR', _, hvR⟩ | hvP
        · exact sub R' hR' hvR
        · exact hPT hvP
      · exact sub R (Finset.mem_filter.1 hR).1
    · rcases Finset.mem_insert.1 hR with e1 | hR <;> rcases Finset.mem_insert.1 hS with e2 | hS
      · rw [e1, e2]
      · exact absurd (e1 ▸ hvR) (apart S (Finset.mem_filter.1 hS).1 (Finset.mem_filter.1 hS).2 v hvS)
      · exact absurd (e2 ▸ hvS) (apart R (Finset.mem_filter.1 hR).1 (Finset.mem_filter.1 hR).2 v hvR)
      · exact disj R (Finset.mem_filter.1 hR).1 S (Finset.mem_filter.1 hS).1 v hvR hvS
    · rcases Finset.mem_insert.1 hR with rfl | hR
      swap
      · exact tr R (Finset.mem_filter.1 hR).1 w hw
      have up : ∀ R ∈ Q, (R ∩ path x y).Nonempty → ∀ z ∈ R, ∃ Z, RTree slk X Y z Z ∧ Z.Nodup ∧
          ∀ a ∈ Z, a ∈ R ∧ (¬ slk a → X a ∈ merged Q (path x y) ∧ Y a ∈ merged Q (path x y) ∧
            A a ∈ merged Q (path x y)) := by
        intro R hR hm z hz
        obtain ⟨Z, a, b, c⟩ := tr R hR z hz
        refine ⟨Z, a, b, fun q hq => ⟨(c q hq).1, fun hs => ?_⟩⟩
        obtain ⟨d, e, f⟩ := (c q hq).2 hs
        exact ⟨inM R hR hm d, inM R hR hm e, inM R hR hm f⟩
      by_cases hold : ∃ R ∈ Q, (R ∩ path x y).Nonempty ∧ w ∈ R
      · obtain ⟨R, hR, hm, hwR⟩ := hold
        obtain ⟨Z, a, b, c⟩ := up R hR hm w hwR
        exact ⟨Z, a, b, fun q hq => ⟨inM R hR hm (c q hq).1, (c q hq).2⟩⟩
      have hwP : w ∈ path x y := (Mmem w hw).resolve_left hold
      have hnew : ∀ R ∈ Q, w ∉ R := fun R hR hwR =>
        hold ⟨R, hR, ⟨w, Finset.mem_inter.2 ⟨hwR, hwP⟩⟩, hwR⟩
      obtain ⟨rX, rY, rA, _⟩ := hrec w hwP hnew
      have hns : ¬ slk w := by
        intro hs
        have : ({w} : Finset ℕ) ∈ MinDegST.Reg.init T slk := by
          unfold MinDegST.Reg.init
          exact Finset.mem_image.2 ⟨w, Finset.mem_filter.2 ⟨hPT hwP, hs⟩, rfl⟩
        obtain ⟨R', hR', hsub⟩ := hh.init_sub _ this
        exact hnew R' hR' (hsub (Finset.mem_singleton_self _))
      obtain ⟨Zx, ax, bx, cx⟩ := up R₁ h1 meet1 x hx
      obtain ⟨Zy, ay, by', cy⟩ := up R₂ h2 meet2 y hy
      refine ⟨w :: (Zx ++ Zy), .node w Zx Zy hns (rX ▸ ax) (rY ▸ ay), ?_, fun q hq => ?_⟩
      · rw [List.nodup_cons, List.nodup_append]
        refine ⟨fun h => ?_, bx, by', fun a ha b hb e => ?_⟩
        · rcases List.mem_append.1 h with h | h
          · exact hnew R₁ h1 (cx w h).1
          · exact hnew R₂ h2 (cy w h).1
        · exact h12 (disj R₁ h1 R₂ h2 a (cx a ha).1 (e ▸ (cy b hb).1))
      · rcases List.mem_cons.1 hq with rfl | hq
        · refine ⟨hw, fun _ => ⟨?_, ?_, Finset.mem_union_right _ rA⟩⟩
          · rw [rX]; exact inM R₁ h1 meet1 hx
          · rw [rY]; exact inM R₂ h2 meet2 hy
        · rcases List.mem_append.1 hq with hq | hq
          · exact ⟨inM R₁ h1 meet1 (cx q hq).1, (cx q hq).2⟩
          · exact ⟨inM R₂ h2 meet2 (cy q hq).1, (cy q hq).2⟩

end MinDegST.Red
end

section
/-! Lemma 14.4, graph theory: applying the swaps of a reduction tree lowers the degree. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

open Classical

namespace MinDegST.Red

open MinDegST.AddOne MinDegST.Reg SimpleGraph

variable {n : ℕ}

def Del (slk : ℕ → Prop) (A : ℕ → ℕ) (Z : List ℕ) (a b : ℕ) : Prop :=
  ∃ z ∈ Z, ¬ slk z ∧ ((a = z ∧ b = A z) ∨ (b = z ∧ a = A z))

def Add (slk : ℕ → Prop) (X Y : ℕ → ℕ) (Z : List ℕ) (a b : ℕ) : Prop :=
  ∃ z ∈ Z, ¬ slk z ∧ ((a = X z ∧ b = Y z) ∨ (b = X z ∧ a = Y z))

theorem Del.symm {slk : ℕ → Prop} {A : ℕ → ℕ} {Z : List ℕ} {a b : ℕ} (h : Del slk A Z a b) :
    Del slk A Z b a := by
  obtain ⟨z, hz, hs, h⟩ := h
  exact ⟨z, hz, hs, h.symm⟩

theorem Add.symm {slk : ℕ → Prop} {X Y : ℕ → ℕ} {Z : List ℕ} {a b : ℕ} (h : Add slk X Y Z a b) :
    Add slk X Y Z b a := by
  obtain ⟨z, hz, hs, h⟩ := h
  exact ⟨z, hz, hs, h.symm⟩

/-- Apply the swaps of the nodes of `Z`. -/
def edit (slk : ℕ → Prop) (X Y A : ℕ → ℕ) (H : SimpleGraph (Fin n)) (Z : List ℕ) :
    SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ ((H.Adj a b ∧ ¬ Del slk A Z a.val b.val) ∨ Add slk X Y Z a.val b.val)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp (fun c => ⟨c.1.symm, fun d => c.2 d.symm⟩) Add.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem edit_adj {slk : ℕ → Prop} {X Y A : ℕ → ℕ} {H : SimpleGraph (Fin n)} {Z : List ℕ}
    {a b : Fin n} : (edit slk X Y A H Z).Adj a b ↔
      a ≠ b ∧ ((H.Adj a b ∧ ¬ Del slk A Z a.val b.val) ∨ Add slk X Y Z a.val b.val) := Iff.rfl

/-- All records used by `Z` lie in `R`. -/
def Inside (slk : ℕ → Prop) (X Y A : ℕ → ℕ) (R : Finset ℕ) (Z : List ℕ) : Prop :=
  ∀ z ∈ Z, z ∈ R ∧ (¬ slk z → X z ∈ R ∧ Y z ∈ R ∧ A z ∈ R)

variable {slk : ℕ → Prop} {X Y A : ℕ → ℕ} {R : Finset ℕ} {Z : List ℕ} {H : SimpleGraph (Fin n)}

theorem Inside.del (h : Inside slk X Y A R Z) {a b : ℕ} (d : Del slk A Z a b) : a ∈ R ∧ b ∈ R := by
  obtain ⟨z, hz, hs, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := d
  · exact ⟨e1 ▸ (h z hz).1, e2 ▸ ((h z hz).2 hs).2.2⟩
  · exact ⟨e2 ▸ ((h z hz).2 hs).2.2, e1 ▸ (h z hz).1⟩

theorem Inside.add (h : Inside slk X Y A R Z) {a b : ℕ} (d : Add slk X Y Z a b) :
    a ∈ R ∧ b ∈ R := by
  obtain ⟨z, hz, hs, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := d
  · exact ⟨e1 ▸ ((h z hz).2 hs).1, e2 ▸ ((h z hz).2 hs).2.1⟩
  · exact ⟨e2 ▸ ((h z hz).2 hs).2.1, e1 ▸ ((h z hz).2 hs).1⟩

theorem Inside.adj_iff (h : Inside slk X Y A R Z) {a b : Fin n} (hn : ¬ (a.val ∈ R ∧ b.val ∈ R)) :
    (edit slk X Y A H Z).Adj a b ↔ H.Adj a b := by
  rw [edit_adj]
  constructor
  · rintro ⟨_, h1 | h1⟩
    · exact h1.1
    · exact absurd (h.add h1) hn
  · exact fun h1 => ⟨h1.ne, Or.inl ⟨h1, fun d => hn (h.del d)⟩⟩

/-- Connected within `M`. -/
def RIn (H : SimpleGraph (Fin n)) (M : Finset (Fin n)) (a b : Fin n) : Prop :=
  ∃ p : H.Walk a b, ∀ v ∈ p.support, v ∈ M

variable {M M' : Finset (Fin n)} {a b c : Fin n}

theorem RIn.refl (h : a ∈ M) : RIn H M a a := ⟨.nil, by simpa using h⟩

theorem RIn.symm (h : RIn H M a b) : RIn H M b a := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.reverse, fun v hv => hp v (by simpa using hv)⟩

theorem RIn.trans (h : RIn H M a b) (h' : RIn H M b c) : RIn H M a c := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := h'
  exact ⟨p.append q, fun v hv => (Walk.mem_support_append_iff _ _ |>.1 hv).elim (hp v) (hq v)⟩

theorem RIn.adj (h : H.Adj a b) (ha : a ∈ M) (hb : b ∈ M) : RIn H M a b :=
  ⟨.cons h .nil, by simp [ha, hb]⟩

theorem RIn.mono {H' : SimpleGraph (Fin n)} (h : RIn H M a b) (hH : H ≤ H') (hM : M ⊆ M') :
    RIn H' M' a b := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p.mapLe hH, fun v hv => hM (hp v ?_)⟩
  rwa [Walk.support_mapLe_eq_support] at hv

/-- Walks of `F` inside `M` can be replaced edge by edge. -/
theorem rin_of_walk {F : SimpleGraph (Fin n)} (h : ∀ u ∈ M, ∀ v ∈ M, F.Adj u v → RIn H M u v) :
    ∀ {a b : Fin n} (p : F.Walk a b), (∀ v ∈ p.support, v ∈ M) → RIn H M a b := by
  intro a b p
  induction p with
  | nil => exact fun hp => .refl (hp _ (by simp))
  | @cons u v w e q ih =>
    intro hp
    have hu : u ∈ M := hp u (by simp)
    have hq : ∀ x ∈ q.support, x ∈ M := fun x hx => hp x (by simp [hx])
    exact (h u hu v (hq v q.start_mem_support) e).trans (ih hq)

theorem fconn_replace {F : SimpleGraph (Fin n)} (hM : FConn F M)
    (h : ∀ u ∈ M, ∀ v ∈ M, F.Adj u v → RIn H M u v) : FConn H M := fun u hu v hv => by
  obtain ⟨p, hp⟩ := hM u hu v hv
  exact rin_of_walk h p hp

/-! ## Degrees -/

theorem deg_ncard (H : SimpleGraph (Fin n)) (v : Fin n) : deg H v = {u | H.Adj v u}.ncard := by
  unfold deg
  rw [Set.ncard_eq_toFinset_card']
  congr 1
  ext u
  simp

theorem deg_del {H : SimpleGraph (Fin n)} {w a : Fin n} (h : H.Adj w a) (v : Fin n) :
    deg (H.deleteEdges {s(w, a)}) v + (if v = w ∨ v = a then 1 else 0) = deg H v := by
  rw [deg_ncard, deg_ncard]
  have hne : w ≠ a := h.ne
  have adj : ∀ u, (H.deleteEdges {s(w, a)}).Adj v u ↔
      H.Adj v u ∧ ¬ (v = w ∧ u = a) ∧ ¬ (v = a ∧ u = w) := by
    intro u
    rw [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff, not_or]
  by_cases h1 : v = w
  · have : {u | (H.deleteEdges {s(w, a)}).Adj v u} = {u | H.Adj v u} \ {a} := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff, adj]
      have : v ≠ a := h1 ▸ hne
      tauto
    rw [this, if_pos (Or.inl h1), Set.ncard_sdiff_singleton_add_one (h1 ▸ h)]
  by_cases h2 : v = a
  · have : {u | (H.deleteEdges {s(w, a)}).Adj v u} = {u | H.Adj v u} \ {w} := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff, adj]
      tauto
    rw [this, if_pos (Or.inr h2), Set.ncard_sdiff_singleton_add_one (h2 ▸ h.symm)]
  rw [if_neg (by tauto), Nat.add_zero]
  congr 1
  ext u
  simp only [Set.mem_ofPred_eq, adj]
  tauto

theorem deg_add {H : SimpleGraph (Fin n)} {x y : Fin n} (h : ¬ H.Adj x y) (hne : x ≠ y)
    (v : Fin n) : deg (H ⊔ edge x y) v = deg H v + (if v = x ∨ v = y then 1 else 0) := by
  rw [deg_ncard, deg_ncard]
  have adj : ∀ u, (H ⊔ edge x y).Adj v u ↔
      H.Adj v u ∨ (v = x ∧ u = y) ∨ (v = y ∧ u = x) := by
    intro u
    rw [sup_adj, edge_adj]
    constructor
    · rintro (c | ⟨c, _⟩)
      exacts [Or.inl c, Or.inr c]
    · rintro (c | ⟨e1, e2⟩ | ⟨e1, e2⟩)
      · exact Or.inl c
      · exact Or.inr ⟨Or.inl ⟨e1, e2⟩, by rw [e1, e2]; exact hne⟩
      · exact Or.inr ⟨Or.inr ⟨e1, e2⟩, by rw [e1, e2]; exact hne.symm⟩
  by_cases h1 : v = x
  · have : {u | (H ⊔ edge x y).Adj v u} = insert y {u | H.Adj v u} := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, adj]
      have : v ≠ y := h1 ▸ hne
      tauto
    rw [this, if_pos (Or.inl h1), Set.ncard_insert_of_notMem (by rw [h1]; exact h)]
  by_cases h2 : v = y
  · have : {u | (H ⊔ edge x y).Adj v u} = insert x {u | H.Adj v u} := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, adj]
      tauto
    rw [this, if_pos (Or.inr h2),
      Set.ncard_insert_of_notMem (by rw [h2]; exact fun c : H.Adj y x => h c.symm)]
  rw [if_neg (by tauto), Nat.add_zero]
  congr 1
  ext u
  simp only [Set.mem_ofPred_eq, adj]
  tauto

/-! ## The induction over the history -/

/-- The added edges are edges of `G` outside `F`, pairwise distinct. -/
def AddOK (slk : ℕ → Prop) [DecidablePred slk] (X Y : ℕ → ℕ) (G F : SimpleGraph (Fin n))
    (Z : List ℕ) : Prop :=
  (∀ z ∈ Z, ¬ slk z → ∀ a b : Fin n, a.val = X z → b.val = Y z → G.Adj a b ∧ ¬ F.Adj a b) ∧
  ((Z.filter fun z => ¬ slk z).map fun z => s(X z, Y z)).Nodup

def Good (slk : ℕ → Prop) (X Y A : ℕ → ℕ) (G F : SimpleGraph (Fin n)) (k : ℕ) (R : Finset ℕ)
    (w : ℕ) (Z : List ℕ) : Prop :=
  ∀ H : SimpleGraph (Fin n), H ≤ G → H.IsAcyclic →
    (∀ a b : Fin n, a.val ∈ R → b.val ∈ R → (H.Adj a b ↔ F.Adj a b)) →
    (∀ a : Fin n, a.val ∈ R → deg H a = deg F a) → (∀ a, deg H a ≤ k + 1) →
    edit slk X Y A H Z ≤ G ∧ (edit slk X Y A H Z).IsAcyclic ∧
    FConn (edit slk X Y A H Z) (lift n R) ∧
    (∀ v : Fin n, v.val = w → deg (edit slk X Y A H Z) v ≤ k) ∧
    (∀ a, deg (edit slk X Y A H Z) a ≤ k + 1) ∧
    (∀ a : Fin n, a.val ∉ R → deg (edit slk X Y A H Z) a = deg H a)

theorem edit_slack [DecidablePred slk] {w : ℕ} (hs : slk w) (H : SimpleGraph (Fin n)) :
    edit slk X Y A H [w] = H := by
  ext a b
  rw [edit_adj]
  have h1 : ¬ Del slk A [w] a.val b.val := by
    rintro ⟨z, hz, hn, _⟩
    rw [List.mem_singleton] at hz
    exact hn (hz ▸ hs)
  have h2 : ¬ Add slk X Y [w] a.val b.val := by
    rintro ⟨z, hz, hn, _⟩
    rw [List.mem_singleton] at hz
    exact hn (hz ▸ hs)
  exact ⟨fun ⟨_, c⟩ => c.elim And.left (fun d => absurd d h2),
    fun c => ⟨c.ne, Or.inl ⟨c, h1⟩⟩⟩

theorem history [DecidablePred slk] {G F : SimpleGraph (Fin n)} {k : ℕ} {C : Finset (Fin n)}
    {r : Fin n} {adj : ℕ → List ℕ} {Q : Finset (Finset ℕ)}
    (hFG : F ≤ G) (hfeas : ∀ v, deg F v ≤ k + 1) (tree : Tree F C r 0)
    (hadj : ∀ a ∈ C, ∀ b ∈ C, (b.val ∈ adj a.val ↔ G.Adj a b))
    (hslk : ∀ v ∈ C, (slk v.val ↔ deg F v ≤ k))
    (h : Hist adj (pathF F) (prF F r 0) (MinDegST.Reg.init (valSet C) slk) X Y A Q) :
    ∀ R ∈ Q, FConn F (lift n R) ∧ ∀ w ∈ R, ∀ Z, RTree slk X Y w Z →
      AddOK slk X Y G F Z ∧ Good slk X Y A G F k R w Z := by
  induction h with
  | init =>
    intro R hR
    obtain ⟨a, ha, hs, rfl⟩ : ∃ a ∈ valSet C, slk a ∧ R = {a} := by
      unfold MinDegST.Reg.init at hR
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hR
      exact ⟨a, (Finset.mem_filter.1 ha).1, (Finset.mem_filter.1 ha).2, rfl⟩
    have han : a < n := lt_of_mem_valSet ha
    have hl : lift n {a} = {⟨a, han⟩} := by
      ext v
      rw [mem_lift, Finset.mem_singleton, Finset.mem_singleton, Fin.ext_iff]
    have hconn : ∀ H : SimpleGraph (Fin n), FConn H (lift n {a}) := by
      intro H u hu v hv
      rw [hl, Finset.mem_singleton] at hu hv
      rw [hu, hv]
      exact RIn.refl (by rw [hl]; exact Finset.mem_singleton_self _)
    refine ⟨hconn F, fun w hw Z hZ => ?_⟩
    rw [Finset.mem_singleton] at hw
    subst hw
    have e : Z = [w] := hZ.unique (.leaf _ hs)
    subst e
    refine ⟨⟨fun z hz hn => absurd hs (by rw [List.mem_singleton] at hz; exact hz ▸ hn),
      by simp [hs]⟩, fun H hHG hHa hag hdeg hfe => ?_⟩
    rw [edit_slack hs]
    refine ⟨hHG, hHa, hconn H, fun v hv => ?_, hfe, fun _ _ => rfl⟩
    have hvC : v ∈ C := by
      rw [← val_mem_valSet, hv]; exact ha
    rw [hdeg v (by rw [hv]; exact Finset.mem_singleton_self _)]
    exact (hslk v hvC).1 (hv ▸ hs)
  | step Q x y R₁ R₂ hh h1 h2 h12 hx hy hxy hrec ih =>
    obtain ⟨sub, disj, tr⟩ := hh.tree tree.pathFun
    have hxT := sub R₁ h1 hx
    have hyT := sub R₂ h2 hy
    obtain ⟨x', hx'C, hx'⟩ := mem_valSet.1 hxT
    obtain ⟨y', hy'C, hy'⟩ := mem_valSet.1 hyT
    subst hx' hy'
    have ePath : pathF F x'.val y'.val = valSet (pathVerts F x' y') := pathF_val _ _
    have hPC : pathVerts F x' y' ⊆ C := pathVerts_sub_conn tree.acyc tree.conn hx'C hy'C
    intro R hR
    rcases Finset.mem_insert.1 hR with rfl | hR
    swap
    · exact ih R (Finset.mem_filter.1 hR).1
    obtain ⟨P, hP⟩ : ∃ P, P = pathF F x'.val y'.val := ⟨_, rfl⟩
    rw [← hP]
    have hPT : P ⊆ valSet C := by
      rw [hP, ePath]; exact Finset.image_subset_image hPC
    have hxP : x'.val ∈ P := by
      rw [hP]; exact tree.pathFun.left _ hxT _ hyT
    have hyP : y'.val ∈ P := by
      rw [hP]; exact tree.pathFun.right _ hxT _ hyT
    have meet1 : (R₁ ∩ P).Nonempty := ⟨_, Finset.mem_inter.2 ⟨hx, hxP⟩⟩
    have meet2 : (R₂ ∩ P).Nonempty := ⟨_, Finset.mem_inter.2 ⟨hy, hyP⟩⟩
    have inM : ∀ S ∈ Q, (S ∩ P).Nonempty → S ⊆ merged Q P := by
      intro S hS hm v hv
      exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨S, Finset.mem_filter.2 ⟨hS, hm⟩, hv⟩)
    have PM : P ⊆ merged Q P := Finset.subset_union_right
    have Mmem : ∀ v ∈ merged Q P, (∃ S ∈ Q, (S ∩ P).Nonempty ∧ v ∈ S) ∨ v ∈ P := by
      intro v hv
      rcases Finset.mem_union.1 hv with hv | hv
      · obtain ⟨S, hS, hvS⟩ := Finset.mem_biUnion.1 hv
        exact Or.inl ⟨S, (Finset.mem_filter.1 hS).1, (Finset.mem_filter.1 hS).2, hvS⟩
      · exact Or.inr hv
    have MT : merged Q P ⊆ valSet C := by
      intro v hv
      rcases Mmem v hv with ⟨S, hS, _, hvS⟩ | hvP
      · exact sub S hS hvS
      · exact hPT hvP
    -- the merged set is connected in `F`
    have Pconn : ∀ a b : Fin n, a.val ∈ P → b.val ∈ P → RIn F (lift n (merged Q P)) a b := by
      intro a b ha hb
      rw [hP, ePath, val_mem_valSet] at ha hb
      refine RIn.mono (M := pathVerts F x' y') (conn_pathVerts tree.acyc x' y' a ha b hb) le_rfl
        (fun v hv => mem_lift.2 (PM ?_))
      rw [hP, ePath]; exact val_mem_valSet.2 hv
    have Fconn : FConn F (lift n (merged Q P)) := by
      have toP : ∀ u ∈ lift n (merged Q P), ∃ p : Fin n, p.val ∈ P ∧
          RIn F (lift n (merged Q P)) u p := by
        intro u hu
        rcases Mmem u.val (mem_lift.1 hu) with ⟨S, hS, hm, huS⟩ | huP
        · obtain ⟨q, hq⟩ := hm
          rw [Finset.mem_inter] at hq
          have hqn : q < n := lt_of_mem_valSet (sub S hS hq.1)
          refine ⟨⟨q, hqn⟩, hq.2, ?_⟩
          have : RIn F (lift n S) u ⟨q, hqn⟩ :=
            (ih S hS).1 u (mem_lift.2 huS) _ (mem_lift.2 hq.1)
          exact this.mono le_rfl (fun v hv => mem_lift.2
            (inM S hS ⟨q, Finset.mem_inter.2 hq⟩ (mem_lift.1 hv)))
        · exact ⟨u, huP, .refl hu⟩
      intro u hu v hv
      obtain ⟨p, hp, c1⟩ := toP u hu
      obtain ⟨q, hq, c2⟩ := toP v hv
      exact (c1.trans (Pconn p q hp hq)).trans c2.symm
    refine ⟨Fconn, fun w hw Z hZ => ?_⟩
    by_cases hold : ∃ S ∈ Q, (S ∩ P).Nonempty ∧ w ∈ S
    · -- an old node
      obtain ⟨S, hS, hm, hwS⟩ := hold
      obtain ⟨Z', hZ', _, hin⟩ := tr S hS w hwS
      have eZ : Z = Z' := hZ.unique hZ'
      rw [← eZ] at hin
      replace hin : Inside slk X Y A S Z := hin
      obtain ⟨ok, good⟩ := (ih S hS).2 w hwS Z hZ
      have SM := inM S hS hm
      refine ⟨ok, fun H hHG hHa hag hdeg hfe => ?_⟩
      obtain ⟨g1, g2, g3, g4, g5, g6⟩ := good H hHG hHa
        (fun a b ha hb => hag a b (SM ha) (SM hb)) (fun a ha => hdeg a (SM ha)) hfe
      refine ⟨g1, g2, ?_, g4, g5, fun a ha => g6 a (fun c => ha (SM c))⟩
      refine fconn_replace Fconn (fun u hu v hv e => ?_)
      by_cases c : u.val ∈ S ∧ v.val ∈ S
      · have : RIn (edit slk X Y A H Z) (lift n S) u v :=
          g3 u (mem_lift.2 c.1) v (mem_lift.2 c.2)
        exact this.mono le_rfl (fun z hz => mem_lift.2 (SM (mem_lift.1 hz)))
      · exact .adj ((hin.adj_iff c).2 ((hag u v (mem_lift.1 hu) (mem_lift.1 hv)).2 e)) hu hv
    -- a newly covered node
    have hwP : w ∈ P := (Mmem w hw).resolve_left hold
    have hnew : ∀ S ∈ Q, w ∉ S := fun S hS hwS =>
      hold ⟨S, hS, ⟨w, Finset.mem_inter.2 ⟨hwS, hwP⟩⟩, hwS⟩
    have hw1 := hnew R₁ h1
    have hw2 := hnew R₂ h2
    obtain ⟨rX, rY, rA, rpr⟩ := hrec w (hP ▸ hwP) hnew
    rw [← hP] at rA
    have hns : ¬ slk w := by
      intro hs
      have : ({w} : Finset ℕ) ∈ MinDegST.Reg.init (valSet C) slk := by
        unfold MinDegST.Reg.init
        exact Finset.mem_image.2 ⟨w, Finset.mem_filter.2 ⟨hPT hwP, hs⟩, rfl⟩
      obtain ⟨S, hS, hsub⟩ := hh.init_sub _ this
      exact hnew S hS (hsub (Finset.mem_singleton_self _))
    obtain ⟨w', hw'C, hw'⟩ := mem_valSet.1 (hPT hwP)
    obtain ⟨a', ha'C, ha'⟩ := mem_valSet.1 (hPT rA)
    subst hw'
    have hwa : F.Adj w' a' := by
      refine (SimpleGraph.adj_comm _ _ _).1 ?_
      rw [← ha'] at rpr
      have key : ∃ z ∈ C, z.val = a'.val ∧ F.Adj w' z := by
        refine (tree.nbr hw'C a'.val).2 ?_
        rcases rpr with e | e
        · refine Or.inr ⟨fun c => ?_, e⟩
          rw [prF_val, if_pos c] at e
          omega
        · exact Or.inl ⟨val_mem_valSet.2 ha'C, e⟩
      obtain ⟨z, _, ez, hz⟩ := key
      have : z = a' := Fin.val_injective ez
      exact (this ▸ hz).symm
    -- the two sub-reductions
    cases hZ with
    | leaf _ hs => exact absurd hs hns
    | node _ Zx Zy _ hZx hZy =>
    rw [rX] at hZx
    rw [rY] at hZy
    obtain ⟨Zx', tx, _, inx⟩ := tr R₁ h1 _ hx
    obtain ⟨Zy', ty, _, iny⟩ := tr R₂ h2 _ hy
    rw [← hZx.unique tx] at inx
    rw [← hZy.unique ty] at iny
    replace inx : Inside slk X Y A R₁ Zx := inx
    replace iny : Inside slk X Y A R₂ Zy := iny
    obtain ⟨okx, goodx⟩ := (ih R₁ h1).2 _ hx Zx hZx
    obtain ⟨oky, goody⟩ := (ih R₂ h2).2 _ hy Zy hZy
    have M1 := inM R₁ h1 meet1
    have M2 := inM R₂ h2 meet2
    have d12 : ∀ z, z ∈ R₁ → z ∉ R₂ := fun z a b => h12 (disj R₁ h1 R₂ h2 z a b)
    have hxyG : G.Adj x' y' := (hadj x' hx'C y' hy'C).1 hxy
    have hxy' : x' ≠ y' := hxyG.ne
    have hwx : w' ≠ x' := fun e => hw1 (by rw [e]; exact hx)
    have hwy : w' ≠ y' := fun e => hw2 (by rw [e]; exact hy)
    have hnF : ¬ F.Adj x' y' := by
      intro e
      have hp : (Walk.cons e Walk.nil : F.Walk x' y').IsPath := by
        rw [Walk.cons_isPath_iff]
        exact ⟨Walk.IsPath.nil, by simpa using e.ne⟩
      have := hwP
      rw [hP, ePath, val_mem_valSet, mem_pathVerts] at this
      obtain ⟨q, hq, hwq⟩ := this
      have := path_sub_walk tree.acyc hq (q := Walk.cons e Walk.nil) _ hwq
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at this
      rcases this with c | c
      exacts [hwx c, hwy c]
    -- the added edges
    have ok : AddOK slk X Y G F (w'.val :: (Zx ++ Zy)) := by
      have crossG : ∀ a b : Fin n, a.val = X w'.val → b.val = Y w'.val →
          G.Adj a b ∧ ¬ F.Adj a b := by
        intro a b ea eb
        have e1 : a = x' := Fin.val_injective (ea.trans rX)
        have e2 : b = y' := Fin.val_injective (eb.trans rY)
        rw [e1, e2]
        exact ⟨hxyG, hnF⟩
      refine ⟨fun z hz hs => ?_, ?_⟩
      · rcases List.mem_cons.1 hz with rfl | hz
        · exact crossG
        rcases List.mem_append.1 hz with hz | hz
        · exact okx.1 z hz hs
        · exact oky.1 z hz hs
      · rw [List.filter_cons_of_pos (by simpa using hns), List.map_cons, List.filter_append,
          List.map_append, List.nodup_cons, List.nodup_append]
        have inR : ∀ (S : Finset ℕ) (Zs : List ℕ), Inside slk X Y A S Zs → ∀ e ∈
            (Zs.filter fun z => ¬ slk z).map (fun z => s(X z, Y z)), ∀ v ∈ e, v ∈ S := by
          intro S Zs hin e he v hv
          obtain ⟨z, hz, rfl⟩ := List.mem_map.1 he
          rw [List.mem_filter] at hz
          have := (hin z hz.1).2 (of_decide_eq_true hz.2)
          rcases Sym2.mem_iff.1 hv with rfl | rfl
          exacts [this.1, this.2.1]
        refine ⟨fun c => ?_, okx.2, oky.2, fun e he e' he' ee => ?_⟩
        · rw [rX, rY] at c
          rcases List.mem_append.1 c with c | c
          · exact d12 _ (inR _ _ inx _ c y'.val (Sym2.mem_mk_right _ _)) hy
          · exact d12 _ hx (inR _ _ iny _ c x'.val (Sym2.mem_mk_left _ _))
        · rw [← ee] at he'
          induction e using Sym2.ind with
          | _ u v =>
            exact d12 u (inR _ _ inx _ he u (Sym2.mem_mk_left _ _))
              (inR _ _ iny _ he' u (Sym2.mem_mk_left _ _))
    refine ⟨ok, fun H hHG hHa hag hdeg hfe => ?_⟩
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := goodx H hHG hHa
      (fun a b ha hb => hag a b (M1 ha) (M1 hb)) (fun a ha => hdeg a (M1 ha)) hfe
    obtain ⟨H1, eH1⟩ : ∃ H1, H1 = edit slk X Y A H Zx := ⟨_, rfl⟩
    rw [← eH1] at a1 a2 a3 a4 a5 a6
    have ag1 : ∀ a b : Fin n, ¬ (a.val ∈ R₁ ∧ b.val ∈ R₁) → (H1.Adj a b ↔ H.Adj a b) :=
      fun a b c => eH1 ▸ inx.adj_iff c
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := goody H1 a1 a2
      (fun a b ha hb => (ag1 a b (fun c => d12 _ c.1 ha)).trans (hag a b (M2 ha) (M2 hb)))
      (fun a ha => (a6 a (fun c => d12 _ c ha)).trans (hdeg a (M2 ha))) a5
    obtain ⟨H2, eH2⟩ : ∃ H2, H2 = edit slk X Y A H1 Zy := ⟨_, rfl⟩
    rw [← eH2] at b1 b2 b3 b4 b5 b6
    have ag2 : ∀ a b : Fin n, ¬ (a.val ∈ R₂ ∧ b.val ∈ R₂) → (H2.Adj a b ↔ H1.Adj a b) :=
      fun a b c => eH2 ▸ iny.adj_iff c
    -- `H₂` agrees with `F` outside the two regions
    have agF : ∀ a b : Fin n, a.val ∈ merged Q P → b.val ∈ merged Q P →
        ¬ (a.val ∈ R₁ ∧ b.val ∈ R₁) → ¬ (a.val ∈ R₂ ∧ b.val ∈ R₂) →
        (H2.Adj a b ↔ F.Adj a b) :=
      fun a b ha hb c1 c2 => (ag2 a b c2).trans ((ag1 a b c1).trans (hag a b ha hb))
    have hwM : w'.val ∈ merged Q P := PM hwP
    have haM : a'.val ∈ merged Q P := PM (ha' ▸ rA)
    have h2wa : H2.Adj w' a' := (agF w' a' hwM haM (fun c => hw1 c.1) (fun c => hw2 c.1)).2 hwa
    obtain ⟨J, eJ⟩ : ∃ J, J = H2.deleteEdges {s(w', a')} := ⟨_, rfl⟩
    have hbridge : ¬ J.Reachable w' a' := by
      have := (isAcyclic_iff_forall_adj_isBridge.1 b2) h2wa
      rw [isBridge_iff] at this
      rw [eJ]
      exact this
    have JofH2 : ∀ a b : Fin n, H2.Adj a b → a ≠ w' → b ≠ w' → J.Adj a b := by
      intro a b e na nb
      rw [eJ, deleteEdges_adj]
      refine ⟨e, fun c => ?_⟩
      rw [Set.mem_singleton_iff, Sym2.eq_iff] at c
      rcases c with ⟨c, _⟩ | ⟨_, c⟩
      exacts [na c, nb c]
    -- inside a sub-region, paths avoid `w`
    have subJ : ∀ (S : Finset ℕ), w'.val ∉ S → S ⊆ merged Q P → FConn H2 (lift n S) →
        ∀ u v : Fin n, u.val ∈ S → v.val ∈ S → RIn J (lift n (merged Q P)) u v := by
      intro S hwS SM hc u v hu hv
      have c : RIn H2 (lift n S) u v := hc u (mem_lift.2 hu) v (mem_lift.2 hv)
      refine RIn.mono (M := lift n S) ?_ le_rfl (fun z hz => mem_lift.2 (SM (mem_lift.1 hz)))
      obtain ⟨p, hp⟩ := c
      refine rin_of_walk (F := H2) (M := lift n S) (H := J) (fun s hs t ht e => ?_) p hp
      refine .adj (JofH2 s t e (fun c => hwS ?_) (fun c => hwS ?_)) hs ht
      · rw [← c]; exact mem_lift.1 hs
      · rw [← c]; exact mem_lift.1 ht
    have c3 : FConn H2 (lift n R₁) := by
      refine fconn_replace a3 (fun u hu v hv e => ?_)
      exact .adj ((ag2 u v (fun c => d12 _ (mem_lift.1 hu) c.1)).2 e) hu hv
    have edgeJ : ∀ u ∈ lift n (merged Q P), ∀ v ∈ lift n (merged Q P), F.Adj u v →
        s(u, v) ≠ s(w', a') → RIn J (lift n (merged Q P)) u v := by
      intro u hu v hv e ne
      by_cases c1 : u.val ∈ R₁ ∧ v.val ∈ R₁
      · exact subJ R₁ hw1 M1 c3 u v c1.1 c1.2
      by_cases c2 : u.val ∈ R₂ ∧ v.val ∈ R₂
      · exact subJ R₂ hw2 M2 b3 u v c2.1 c2.2
      refine .adj ?_ hu hv
      rw [eJ, deleteEdges_adj]
      exact ⟨(agF u v (mem_lift.1 hu) (mem_lift.1 hv) c1 c2).2 e, ne⟩
    have xM : x' ∈ lift n (merged Q P) := mem_lift.2 (M1 hx)
    have yM : y' ∈ lift n (merged Q P) := mem_lift.2 (M2 hy)
    have wM : w' ∈ lift n (merged Q P) := mem_lift.2 hwM
    have aM : a' ∈ lift n (merged Q P) := mem_lift.2 haM
    -- the `F`-path from `x` to `y` splits at the edge `wa`
    have split : (RIn J (lift n (merged Q P)) x' w' ∧ RIn J (lift n (merged Q P)) a' y') ∨
        (RIn J (lift n (merged Q P)) x' a' ∧ RIn J (lift n (merged Q P)) w' y') := by
      have haP : a' ∈ pathVerts F x' y' := by
        rw [← val_mem_valSet, ← ePath, ← hP, ha']; exact rA
      have hwP' : w' ∈ pathVerts F x' y' := by
        rw [← val_mem_valSet, ← ePath, ← hP]; exact hwP
      obtain ⟨p, hp, hwp⟩ := mem_pathVerts.1 hwP'
      have hap : a' ∈ p.support := by
        obtain ⟨p2, hp2, h2'⟩ := mem_pathVerts.1 haP
        exact path_sub_walk tree.acyc hp2 _ h2'
      have pM : ∀ v ∈ p.support, v ∈ lift n (merged Q P) := by
        intro v hv
        refine mem_lift.2 (PM ?_)
        rw [hP, ePath, val_mem_valSet]
        exact mem_pathVerts.2 ⟨p, hp, hv⟩
      have walkJ : ∀ {u v : Fin n} (q : F.Walk u v), (∀ z ∈ q.support, z ∈ p.support) →
          s(w', a') ∉ q.edges → RIn J (lift n (merged Q P)) u v := by
        intro u v q
        induction q with
        | nil => exact fun hs _ => .refl (pM _ (hs _ (by simp)))
        | @cons u v t e q ihq =>
          intro hs hne
          rw [Walk.edges_cons, List.mem_cons, not_or] at hne
          have hu := pM u (hs u (by simp))
          have hv := pM v (hs v (by simp))
          exact (edgeJ u hu v hv e (Ne.symm hne.1)).trans
            (ihq (fun z hz => hs z (by simp [hz])) hne.2)
      have he : s(w', a') ∈ p.edges := by
        by_contra hc
        have q : (F.deleteEdges {s(w', a')}).Walk x' y' :=
          p.toDeleteEdges {s(w', a')} (fun e he c => by
            rw [Set.mem_singleton_iff] at c
            exact hc (c ▸ he))
        have hb := (isAcyclic_iff_forall_adj_isBridge.1 tree.acyc) hwa
        rw [isBridge_iff] at hb
        apply hb
        have r1 : ∀ z ∈ p.support, (F.deleteEdges {s(w', a')}).Reachable x' z := by
          intro z hz
          refine ⟨(p.takeUntil z hz).toDeleteEdges {s(w', a')} (fun e he c => ?_)⟩
          rw [Set.mem_singleton_iff] at c
          exact hc (c ▸ p.edges_takeUntil_subset hz he)
        exact (r1 w' hwp).symm.trans (r1 a' hap)
      have nd := hp.isTrail.edges_nodup
      have hsplit := p.take_spec hwp
      have hmem : a' ∈ (p.takeUntil w' hwp).support ∨ a' ∈ (p.dropUntil w' hwp).support := by
        rw [← Walk.mem_support_append_iff, hsplit]; exact hap
      have subT := p.support_takeUntil_subset hwp
      have subD := p.support_dropUntil_subset hwp
      have ndsup := hp.support_nodup
      have once : ∀ z, z ∈ (p.takeUntil w' hwp).support → z ∈ (p.dropUntil w' hwp).support →
          z = w' := by
        intro z z1 z2
        by_contra hz
        have : p.support = (p.takeUntil w' hwp).support
            ++ (p.dropUntil w' hwp).support.tail := by
          conv_lhs => rw [← hsplit]
          rw [Walk.support_append]
        rw [this, List.nodup_append] at ndsup
        have z3 : z ∈ (p.dropUntil w' hwp).support.tail := by
          rw [Walk.support_eq_cons] at z2
          exact (List.mem_cons.1 z2).resolve_left hz
        exact ndsup.2.2 z z1 z z3 rfl
      have hne : a' ≠ w' := hwa.ne'
      have noeT : ∀ {u v : Fin n} (q : F.Walk u v), a' ∉ q.support → s(w', a') ∉ q.edges :=
        fun q h c => h (q.snd_mem_support_of_mem_edges c)
      have noeW : ∀ {u v : Fin n} (q : F.Walk u v), w' ∉ q.support → s(w', a') ∉ q.edges :=
        fun q h c => h (q.fst_mem_support_of_mem_edges c)
      rcases hmem with hmem | hmem
      · -- `a` comes before `w`
        refine Or.inr ⟨?_, ?_⟩
        · have s1 := (p.takeUntil w' hwp).take_spec hmem
          refine walkJ ((p.takeUntil w' hwp).takeUntil a' hmem)
            (fun z hz => subT ((p.takeUntil w' hwp).support_takeUntil_subset hmem hz))
            (noeW _ (fun c => ?_))
          exact Walk.endpoint_notMem_support_takeUntil (hp.takeUntil hwp) hmem hne.symm c
        · refine walkJ (p.dropUntil w' hwp) (fun z hz => subD hz) (noeT _ (fun c => ?_))
          exact hne (once a' hmem c)
      · -- `w` comes before `a`
        refine Or.inl ⟨?_, ?_⟩
        · refine walkJ (p.takeUntil w' hwp) (fun z hz => subT hz) (noeT _ (fun c => ?_))
          exact hne (once a' c hmem)
        · refine walkJ ((p.dropUntil w' hwp).dropUntil a' hmem)
            (fun z hz => subD ((p.dropUntil w' hwp).support_dropUntil_subset hmem hz))
            (noeW _ (fun c => ?_))
          have nd2 := (hp.dropUntil hwp).support_nodup
          have s2 := (p.dropUntil w' hwp).take_spec hmem
          rw [← s2, Walk.support_append, List.nodup_append] at nd2
          have c1 : w' ∈ ((p.dropUntil w' hwp).takeUntil a' hmem).support :=
            Walk.start_mem_support _
          have c2 : w' ∈ ((p.dropUntil w' hwp).dropUntil a' hmem).support.tail := by
            rw [Walk.support_eq_cons] at c
            exact (List.mem_cons.1 c).resolve_left hne.symm
          exact nd2.2.2 w' c1 w' c2 rfl
    have hnxy : ¬ J.Reachable x' y' := by
      intro c
      apply hbridge
      rcases split with ⟨s1, s2⟩ | ⟨s1, s2⟩
      · obtain ⟨p1, _⟩ := s1
        obtain ⟨p2, _⟩ := s2
        exact (Reachable.symm ⟨p1⟩).trans (c.trans (Reachable.symm ⟨p2⟩))
      · obtain ⟨p1, _⟩ := s1
        obtain ⟨p2, _⟩ := s2
        exact (Reachable.trans ⟨p2⟩ c.symm).trans ⟨p1⟩
    have hJxy : ¬ J.Adj x' y' := fun c => hnxy c.reachable
    -- the graph after the last swap
    have dwv : ∀ u v : Fin n, Del slk A [w'.val] u.val v.val ↔ s(u, v) = s(w', a') := by
      intro u v
      unfold Del
      simp only [List.mem_singleton, exists_eq_left, Sym2.eq_iff, ← ha', Fin.val_inj]
      constructor
      · rintro ⟨_, h | ⟨e1, e2⟩⟩
        exacts [Or.inl h, Or.inr ⟨e2, e1⟩]
      · rintro (h | ⟨e1, e2⟩)
        exacts [⟨hns, Or.inl h⟩, ⟨hns, Or.inr ⟨e2, e1⟩⟩]
    have awv : ∀ u v : Fin n, Add slk X Y [w'.val] u.val v.val ↔ s(u, v) = s(x', y') := by
      intro u v
      unfold Add
      simp only [List.mem_singleton, exists_eq_left, Sym2.eq_iff, rX, rY, Fin.val_inj]
      constructor
      · rintro ⟨_, h | ⟨e1, e2⟩⟩
        exacts [Or.inl h, Or.inr ⟨e2, e1⟩]
      · rintro (h | ⟨e1, e2⟩)
        exacts [⟨hns, Or.inl h⟩, ⟨hns, Or.inr ⟨e2, e1⟩⟩]
    have e3 : edit slk X Y A H2 [w'.val] = J ⊔ edge x' y' := by
      ext u v
      rw [edit_adj, dwv, awv, sup_adj, edge_adj, eJ, deleteEdges_adj, Set.mem_singleton_iff,
        Sym2.eq_iff (z := x')]
      constructor
      · rintro ⟨ne, c | c⟩
        exacts [Or.inl c, Or.inr ⟨c, ne⟩]
      · rintro (c | ⟨c, ne⟩)
        exacts [⟨c.1.ne, Or.inl c⟩, ⟨ne, Or.inr c⟩]
    have ecomp : edit slk X Y A H (w'.val :: (Zx ++ Zy)) = edit slk X Y A H2 [w'.val] := by
      ext u v
      have dsplit : Del slk A (w'.val :: (Zx ++ Zy)) u.val v.val ↔
          Del slk A [w'.val] u.val v.val ∨ Del slk A Zx u.val v.val ∨
            Del slk A Zy u.val v.val := by
        unfold Del
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, or_and_right,
          exists_or]
      have asplit : Add slk X Y (w'.val :: (Zx ++ Zy)) u.val v.val ↔
          Add slk X Y [w'.val] u.val v.val ∨ Add slk X Y Zx u.val v.val ∨
            Add slk X Y Zy u.val v.val := by
        unfold Add
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, or_and_right,
          exists_or]
      have x1 : Add slk X Y Zx u.val v.val → ¬ Del slk A Zy u.val v.val := fun p q =>
        d12 _ (inx.add p).1 (iny.del q).1
      have x2 : Add slk X Y Zx u.val v.val ∨ Add slk X Y Zy u.val v.val →
          ¬ Del slk A [w'.val] u.val v.val := by
        intro p q
        rw [dwv, Sym2.eq_iff] at q
        have : u.val ∈ R₁ ∧ v.val ∈ R₁ ∨ u.val ∈ R₂ ∧ v.val ∈ R₂ :=
          p.imp inx.add iny.add
        rcases q with ⟨e, _⟩ | ⟨_, e⟩
        · rw [e] at this
          rcases this with c | c
          exacts [hw1 c.1, hw2 c.1]
        · rw [e] at this
          rcases this with c | c
          exacts [hw1 c.2, hw2 c.2]
      rw [edit_adj, edit_adj, eH2, edit_adj, eH1, edit_adj, dsplit, asplit]
      constructor
      · rintro ⟨ne, c⟩
        refine ⟨ne, ?_⟩
        rcases c with ⟨c, nd⟩ | c | c | c
        · rw [not_or, not_or] at nd
          exact Or.inl ⟨⟨ne, Or.inl ⟨⟨ne, Or.inl ⟨c, nd.2.1⟩⟩, nd.2.2⟩⟩, nd.1⟩
        · exact Or.inr c
        · exact Or.inl ⟨⟨ne, Or.inl ⟨⟨ne, Or.inr c⟩, x1 c⟩⟩, x2 (Or.inl c)⟩
        · exact Or.inl ⟨⟨ne, Or.inr c⟩, x2 (Or.inr c)⟩
      · rintro ⟨ne, ⟨⟨_, c⟩, nw⟩ | c⟩
        · refine ⟨ne, ?_⟩
          rcases c with ⟨⟨_, c⟩, ny⟩ | c
          · rcases c with ⟨c, nx⟩ | c
            · exact Or.inl ⟨c, by rw [not_or, not_or]; exact ⟨nw, nx, ny⟩⟩
            · exact Or.inr (Or.inr (Or.inl c))
          · exact Or.inr (Or.inr (Or.inr c))
        · exact ⟨ne, Or.inr (Or.inl c)⟩
    rw [ecomp, e3]
    -- degrees
    have degJ : ∀ v, deg J v + (if v = w' ∨ v = a' then 1 else 0) = deg H2 v := by
      intro v; rw [eJ]; exact deg_del h2wa v
    have degK : ∀ v, deg (J ⊔ edge x' y') v + (if v = w' ∨ v = a' then 1 else 0)
        = deg H2 v + (if v = x' ∨ v = y' then 1 else 0) := by
      intro v
      rw [deg_add hJxy hxy', ← degJ v]
      omega
    have dx : deg H2 x' ≤ k := by
      rw [b6 x' (fun c => d12 _ hx c)]
      exact a4 x' rfl
    have dy : deg H2 y' ≤ k := b4 y' rfl
    have dw : deg H2 w' = k + 1 := by
      rw [b6 w' hw2, a6 w' hw1, hdeg w' hwM]
      have h1' := hfeas w'
      have h2' : ¬ deg F w' ≤ k := fun c => hns ((hslk w' hw'C).2 c)
      omega
    have outx : ∀ v : Fin n, v.val ∉ merged Q P → ¬ (v = w' ∨ v = a') ∧ ¬ (v = x' ∨ v = y') := by
      intro v hv
      refine ⟨?_, ?_⟩
      · rintro (e | e)
        exacts [hv (e ▸ hwM), hv (e ▸ haM)]
      · rintro (e | e)
        exacts [hv (e ▸ M1 hx), hv (e ▸ M2 hy)]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine sup_le (le_trans (eJ ▸ deleteEdges_le _) b1) (fun u v e => ?_)
      rw [edge_adj] at e
      rcases e.1 with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1, e2]; exact hxyG
      · rw [e1, e2]; exact hxyG.symm
    · exact IsAcyclic.sup_edge_of_not_reachable hnxy
        (b2.anti (eJ ▸ deleteEdges_le _))
    · have up : ∀ u v, RIn J (lift n (merged Q P)) u v →
          RIn (J ⊔ edge x' y') (lift n (merged Q P)) u v :=
        fun u v c => c.mono le_sup_left (Finset.Subset.refl _)
      have xy : RIn (J ⊔ edge x' y') (lift n (merged Q P)) x' y' :=
        .adj (Or.inr (by rw [edge_adj]; exact ⟨Or.inl ⟨rfl, rfl⟩, hxy'⟩)) xM yM
      have wa : RIn (J ⊔ edge x' y') (lift n (merged Q P)) w' a' := by
        rcases split with ⟨s1, s2⟩ | ⟨s1, s2⟩
        · exact ((up _ _ s1).symm.trans xy).trans (up _ _ s2).symm
        · exact ((up _ _ s2).trans xy.symm).trans (up _ _ s1)
      refine fconn_replace Fconn (fun u hu v hv e => ?_)
      by_cases c : s(u, v) = s(w', a')
      · rcases Sym2.eq_iff.1 c with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · rw [e1, e2]; exact wa
        · rw [e1, e2]; exact wa.symm
      · exact up _ _ (edgeJ u hu v hv e c)
    · intro v hv
      have ev : v = w' := Fin.val_injective hv
      have := degK v
      rw [ev, if_pos (Or.inl rfl), if_neg (fun c => c.elim hwx hwy), dw] at this
      rw [ev]
      omega
    · intro v
      have h' := degK v
      have := b5 v
      by_cases c : v = x' ∨ v = y'
      · have : deg H2 v ≤ k := by
          rcases c with e | e <;> rw [e]
          exacts [dx, dy]
        rw [if_pos c] at h'
        omega
      · rw [if_neg c] at h'
        omega
    · intro v hv
      obtain ⟨o1, o2⟩ := outx v hv
      have h' := degK v
      rw [if_neg o1, if_neg o2] at h'
      rw [Nat.add_zero, Nat.add_zero] at h'
      rw [h', b6 v (fun c => hv (M2 c)), a6 v (fun c => hv (M1 c))]

end MinDegST.Red
end

section
/-! Lemma 14.4. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

open Classical

namespace MinDegST.Red

open MinDegST.AddOne MinDegST.Reg SimpleGraph CongruencyTU

variable {n : ℕ} {G F : SimpleGraph (Fin n)} {k : ℕ}

/-! ## Rerunning the region procedure on a final region -/

structure RegInv (F : SimpleGraph (Fin n)) (T : Finset (Fin n))
    (Q : Finset (Finset (Fin n))) : Prop where
  ok : ∀ R ∈ Q, R ⊆ T ∧ FConn F R ∧ R.Nonempty
  disj : ∀ R ∈ Q, ∀ S ∈ Q, ∀ v, v ∈ R → v ∈ S → R = S

theorem RegInv.init (T : Finset (Fin n)) : RegInv F T (regionInit k F T) := by
  have mem : ∀ R ∈ regionInit k F T, ∃ a ∈ T, R = {a} := by
    intro R hR
    unfold regionInit at hR
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hR
    exact ⟨a, (Finset.mem_filter.1 ha).1, rfl⟩
  refine ⟨fun R hR => ?_, fun R hR S hS v h1 h2 => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := mem R hR
    refine ⟨by simpa using ha, fun u hu v hv => ?_, Finset.singleton_nonempty _⟩
    rw [Finset.mem_singleton] at hu hv
    rw [hu, hv]
    exact ⟨.nil, by simp⟩
  · obtain ⟨a, _, rfl⟩ := mem R hR
    obtain ⟨b, _, rfl⟩ := mem S hS
    rw [Finset.mem_singleton] at h1 h2
    rw [← h1, ← h2]

theorem step_mono {Q Q' : Finset (Finset (Fin n))} (h : RegionStep G F Q Q') :
    ∀ R ∈ Q, ∃ R' ∈ Q', R ⊆ R' := by
  obtain ⟨x, y, R1, R2, _, _, _, _, _, _, rfl⟩ := h
  intro R hR
  by_cases h : (R ∩ pathVerts F x y).Nonempty
  · refine ⟨_, Finset.mem_insert_self _ _, fun v hv => ?_⟩
    exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨R, Finset.mem_filter.2 ⟨hR, h⟩, hv⟩)
  · exact ⟨R, Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hR, h⟩), Finset.Subset.refl _⟩

theorem star_mono {Q Q' : Finset (Finset (Fin n))}
    (h : Relation.ReflTransGen (RegionStep G F) Q Q') : ∀ R ∈ Q, ∃ R' ∈ Q', R ⊆ R' := by
  induction h with
  | refl => exact fun R hR => ⟨R, hR, Finset.Subset.refl _⟩
  | tail _ s ih =>
    intro R hR
    obtain ⟨R', hR', h1⟩ := ih R hR
    obtain ⟨R'', hR'', h2⟩ := step_mono s R' hR'
    exact ⟨R'', hR'', h1.trans h2⟩

theorem step_inv {T : Finset (Fin n)} (hF : F.IsAcyclic) (hT : FConn F T)
    {Q Q' : Finset (Finset (Fin n))} (I : RegInv F T Q) (h : RegionStep G F Q Q') :
    RegInv F T Q' := by
  obtain ⟨x, y, R1, R2, h1, h2, _, hx, hy, _, rfl⟩ := h
  have hxT := (I.ok R1 h1).1 hx
  have hyT := (I.ok R2 h2).1 hy
  obtain ⟨P, hP⟩ : ∃ P, P = pathVerts F x y := ⟨_, rfl⟩
  rw [← hP]
  have PT : P ⊆ T := hP ▸ pathVerts_sub_conn hF hT hxT hyT
  have Pc : FConn F P := hP ▸ conn_pathVerts hF x y
  have xP : x ∈ P := by
    obtain ⟨q, _⟩ := hT x hxT y hyT
    exact hP ▸ mem_pathVerts.2 ⟨q.toPath, q.toPath.2, Walk.start_mem_support _⟩
  obtain ⟨M, hM⟩ : ∃ M, M = (Q.filter fun R => (R ∩ P).Nonempty).biUnion id ∪ P := ⟨_, rfl⟩
  rw [← hM]
  have inM : ∀ S ∈ Q, (S ∩ P).Nonempty → S ⊆ M := by
    intro S hS hm v hv
    rw [hM]
    exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨S, Finset.mem_filter.2 ⟨hS, hm⟩, hv⟩)
  have PM : P ⊆ M := hM ▸ Finset.subset_union_right
  have Mmem : ∀ v ∈ M, (∃ S ∈ Q, (S ∩ P).Nonempty ∧ v ∈ S) ∨ v ∈ P := by
    intro v hv
    rw [hM] at hv
    rcases Finset.mem_union.1 hv with hv | hv
    · obtain ⟨S, hS, hvS⟩ := Finset.mem_biUnion.1 hv
      exact Or.inl ⟨S, (Finset.mem_filter.1 hS).1, (Finset.mem_filter.1 hS).2, hvS⟩
    · exact Or.inr hv
  have Mc : FConn F M := by
    have toP : ∀ u ∈ M, ∃ p ∈ P, RIn F M u p := by
      intro u hu
      rcases Mmem u hu with ⟨S, hS, hm, huS⟩ | huP
      · obtain ⟨q, hq⟩ := hm
        rw [Finset.mem_inter] at hq
        refine ⟨q, hq.2, ?_⟩
        have : RIn F S u q := (I.ok S hS).2.1 u huS q hq.1
        exact this.mono le_rfl (inM S hS ⟨q, Finset.mem_inter.2 hq⟩)
      · exact ⟨u, huP, .refl hu⟩
    intro u hu v hv
    obtain ⟨p, hp, c1⟩ := toP u hu
    obtain ⟨q, hq, c2⟩ := toP v hv
    have c3 : RIn F P p q := Pc p hp q hq
    exact (c1.trans (c3.mono le_rfl PM)).trans c2.symm
  have apart : ∀ S ∈ Q, ¬ (S ∩ P).Nonempty → ∀ v ∈ S, v ∉ M := by
    intro S hS hn v hvS hvM
    rcases Mmem v hvM with ⟨R, hR, hm, hvR⟩ | hvP
    · exact hn (I.disj R hR S hS v hvR hvS ▸ hm)
    · exact hn ⟨v, Finset.mem_inter.2 ⟨hvS, hvP⟩⟩
  refine ⟨fun R hR => ?_, fun R hR S hS v hvR hvS => ?_⟩
  · rcases Finset.mem_insert.1 hR with rfl | hR
    · refine ⟨fun v hv => ?_, Mc, ⟨x, PM xP⟩⟩
      rcases Mmem v hv with ⟨S, hS, _, hvS⟩ | hvP
      · exact (I.ok S hS).1 hvS
      · exact PT hvP
    · exact I.ok R (Finset.mem_filter.1 hR).1
  · rcases Finset.mem_insert.1 hR with e1 | hR <;> rcases Finset.mem_insert.1 hS with e2 | hS
    · rw [e1, e2]
    · exact absurd (e1 ▸ hvR) (apart S (Finset.mem_filter.1 hS).1 (Finset.mem_filter.1 hS).2 v hvS)
    · exact absurd (e2 ▸ hvS) (apart R (Finset.mem_filter.1 hR).1 (Finset.mem_filter.1 hR).2 v hvR)
    · exact I.disj R (Finset.mem_filter.1 hR).1 S (Finset.mem_filter.1 hS).1 v hvR hvS

theorem star_inv {T : Finset (Fin n)} (hF : F.IsAcyclic) (hT : FConn F T)
    {Q : Finset (Finset (Fin n))}
    (h : Relation.ReflTransGen (RegionStep G F) (regionInit k F T) Q) : RegInv F T Q := by
  induction h with
  | refl => exact .init T
  | tail _ s ih => exact step_inv hF hT ih s

/-- Rerunning the procedure on a final region gives one region again. -/
theorem rerun {T C : Finset (Fin n)} (hF : F.IsAcyclic) (hT : FConn F T) (hC : FConn F C)
    {Q1 Q2 : Finset (Finset (Fin n))} (h1 : RegionOutcome G F k T Q1) (hCQ : C ∈ Q1)
    (h2 : RegionOutcome G F k C Q2) : ∃ R ∈ Q2, C ⊆ R := by
  have I2 := star_inv hF hC h2.1
  have closed : ∀ x y R1 R2, R1 ∈ Q2 → R2 ∈ Q2 → x ∈ R1 → y ∈ R2 → G.Adj x y → R1 = R2 := by
    intro x y R1 R2 a b c d e
    by_contra ne
    exact h2.2 ⟨_, x, y, R1, R2, a, b, ne, c, d, e, rfl⟩
  have key : ∀ Q, Relation.ReflTransGen (RegionStep G F) (regionInit k F T) Q →
      ∀ R ∈ Q, R ⊆ C → ∃ R' ∈ Q2, R ⊆ R' := by
    intro Q h
    induction h with
    | refl =>
      intro R hR hRC
      unfold regionInit at hR
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hR
      have haC : a ∈ C := hRC (Finset.mem_singleton_self _)
      refine star_mono h2.1 {a} ?_
      unfold regionInit
      exact Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨haC, (Finset.mem_filter.1 ha).2⟩, rfl⟩
    | tail h s ih =>
      have I := star_inv hF hT h
      obtain ⟨x, y, R1, R2, m1, m2, _, hx, hy, hxy, rfl⟩ := s
      intro R hR hRC
      rcases Finset.mem_insert.1 hR with rfl | hR
      swap
      · exact ih R (Finset.mem_filter.1 hR).1 hRC
      have hxT := (I.ok R1 m1).1 hx
      have hyT := (I.ok R2 m2).1 hy
      obtain ⟨P, hP⟩ : ∃ P, P = pathVerts F x y := ⟨_, rfl⟩
      rw [← hP] at hRC ⊢
      have ends : x ∈ P ∧ y ∈ P := by
        obtain ⟨q, _⟩ := hT x hxT y hyT
        rw [hP]
        exact ⟨mem_pathVerts.2 ⟨q.toPath, q.toPath.2, Walk.start_mem_support _⟩,
          mem_pathVerts.2 ⟨q.toPath, q.toPath.2, Walk.end_mem_support _⟩⟩
      have inC : ∀ S ∈ _, (S ∩ P).Nonempty → S ⊆ C := fun S hS hm v hv =>
        hRC (Finset.mem_union_left _
          (Finset.mem_biUnion.2 ⟨S, Finset.mem_filter.2 ⟨hS, hm⟩, hv⟩))
      have meet1 : (R1 ∩ P).Nonempty := ⟨x, Finset.mem_inter.2 ⟨hx, ends.1⟩⟩
      have meet2 : (R2 ∩ P).Nonempty := ⟨y, Finset.mem_inter.2 ⟨hy, ends.2⟩⟩
      obtain ⟨X, mX, sX⟩ := ih R1 m1 (inC R1 m1 meet1)
      obtain ⟨Y, mY, sY⟩ := ih R2 m2 (inC R2 m2 meet2)
      have e : X = Y := closed x y X Y mX mY (sX hx) (sY hy) hxy
      have PX : P ⊆ X := hP ▸ pathVerts_sub_conn hF (I2.ok X mX).2.1 (sX hx) (e ▸ sY hy)
      refine ⟨X, mX, fun v hv => ?_⟩
      rcases Finset.mem_union.1 hv with hv | hv
      · obtain ⟨S, hS, hvS⟩ := Finset.mem_biUnion.1 hv
        obtain ⟨hS, hm⟩ := Finset.mem_filter.1 hS
        obtain ⟨S', mS', sS⟩ := ih S hS (inC S hS hm)
        obtain ⟨q, hq⟩ := hm
        rw [Finset.mem_inter] at hq
        rw [I2.disj X mX S' mS' q (PX hq.2) (sS hq.1)]
        exact sS hvS
      · exact PX hv
  exact key Q1 h1.1 C hCQ (Finset.Subset.refl _)

/-! ## The theorem -/

theorem inside_adj (H : SimpleGraph (Fin n)) (C : Finset (Fin n)) (a b : Fin n) :
    (inside H C).Adj a b ↔ H.Adj a b ∧ a ∈ C ∧ b ∈ C := by
  unfold inside
  rw [fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact ⟨h.1.symm, h.2.2, h.2.1⟩
  · intro h
    exact ⟨h.1.ne, Or.inl h⟩

theorem edgeList_length {H : SimpleGraph (Fin n)} {l : List (Fin n × Fin n)}
    (h : IsEdgeListOf H l) : l.length = numEdges H := by
  unfold numEdges
  have e : H.edgeSet = ((l.map fun p => s(p.1, p.2)).toFinset : Set (Sym2 (Fin n))) := by
    ext e
    simp only [List.coe_toFinset, Set.mem_ofPred_eq]
    constructor
    · exact h.2.2 e
    · intro he
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
      exact h.1 p hp
  rw [e, Nat.card_eq_card_toFinset, Finset.toFinset_coe, List.toFinset_card_of_nodup h.2.1,
    List.length_map]

theorem card_le_of_fconn {G : SimpleGraph (Fin n)} {C : Finset (Fin n)}
    {l : List (Fin n × Fin n)} (hC : C.Nonempty) (hl : IsEdgeListOf (inside G C) l)
    (hc : ∀ a ∈ C, ∀ b ∈ C, ∃ p : G.Walk a b, ∀ v ∈ p.support, v ∈ C) :
    C.card ≤ l.length + 1 := by
  have conn : (G.induce (C : Set (Fin n))).Connected := by
    obtain ⟨c, hcc⟩ := hC
    have : Nonempty (C : Set (Fin n)) := ⟨⟨c, hcc⟩⟩
    refine ⟨fun u v => ?_⟩
    obtain ⟨p, hp⟩ := hc u.1 u.2 v.1 v.2
    exact ⟨p.induce (C : Set (Fin n)) hp⟩
  have h := conn.card_vert_le_card_edgeSet_add_one
  have h1 : Nat.card (C : Set (Fin n)) = C.card := by simp
  have h2 : Nat.card (G.induce (C : Set (Fin n))).edgeSet ≤ numEdges (inside G C) := by
    unfold numEdges
    refine Nat.card_le_card_of_injective (fun e => ⟨e.1.map Subtype.val, ?_⟩) (fun a b hab => ?_)
    · obtain ⟨e, he⟩ := e
      induction e using Sym2.ind with
      | _ a b =>
        rw [Sym2.map_mk, mem_edgeSet, inside_adj]
        exact ⟨he, a.2, b.2⟩
    · exact Subtype.ext (Sym2.map.injective Subtype.val_injective (Subtype.ext_iff.1 hab))
  rw [← edgeList_length hl] at h2
  omega

theorem main_thm :
    ∃ (P : CongruencyTU.Program) (width : ℕ) (K : ℝ) (c : ℕ), Deterministic P ∧ 0 < K ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (k : ℕ) (F : SimpleGraph (Fin n))
        (M : Finset (Molecule n)) (𝓡 : Finset (Finset (Fin n))) (C : Finset (Fin n)) (u : Fin n)
        (vs : List (Fin n)) (gs fs : List (Fin n × Fin n)),
        G.Connected → HasSpanningTreeLE G k → k < n →
        IsForestOf G F → Feasible k F → IsMolDecomp F M → IsRegionsOf G F k M 𝓡 →
        C ∈ 𝓡 → u ∈ C →
        vs.Nodup → vs.toFinset = C → IsEdgeListOf (inside G C) gs → IsEdgeListOf (inside F C) fs →
          WordBounded P (encRegionInput n k u F vs gs fs) width (n + numEdges (inside G C)) ∧
          HaltsWithin P (encRegionInput n k u F vs gs fs)
            (K * (numEdges (inside G C) : ℝ) * (Real.logb 2 ((n : ℝ) + 2)) ^ c + K)
            (fun out => ∃ F' : SimpleGraph (Fin n), EncodesEdges out (inside F' C) ∧
              F' \ inside F' C = F \ inside F C ∧
              IsForestOf G F' ∧ deg F' u ≤ k ∧ Feasible k F') := by
  refine ⟨RAM.program prog, Nat.size 3000 + 1, 600000, 1, RAM.deterministic_program _,
    by norm_num, ?_⟩
  intro n G k F M 𝓡 C u vs gs fs _ _ hk hF hfeas _ hreg hC huC hnd hvs hgs hfs
  obtain ⟨𝓡μ, hμ, h𝓡⟩ := hreg
  rw [h𝓡, Finset.mem_biUnion] at hC
  obtain ⟨μ, hμM, hCμ⟩ := hC
  have out1 := hμ μ hμM
  have hμc : FConn F (μ.verts F) := conn_verts F μ
  have I1 := star_inv hF.2 hμc out1.1
  have hCc : FConn F C := (I1.ok C hCμ).2.1
  obtain ⟨r, tl, hr⟩ : ∃ r tl, vs = r :: tl := by
    cases vs with
    | nil =>
      rw [← hvs] at huC
      simp at huC
    | cons a t => exact ⟨a, t, rfl⟩
  have hrC : r ∈ C := by rw [← hvs, hr]; simp
  have tree : Tree F C r 0 := ⟨hF.2, hCc, hrC, Or.inl rfl⟩
  obtain ⟨vsN, hvsN⟩ : ∃ l : List ℕ, l = vs.map Fin.val := ⟨_, rfl⟩
  obtain ⟨dFN, hdFN⟩ : ∃ g : ℕ → ℕ, g = fun a => if h : a < n then deg F ⟨a, h⟩ else 0 :=
    ⟨_, rfl⟩
  have dFv : ∀ a : Fin n, dFN a.val = deg F a := fun a => by simp [hdFN, a.isLt]
  have hset : vsN.toFinset = valSet C := by
    rw [← hvs, hvsN]
    ext a
    simp [valSet]
  have hmemN : ∀ a ∈ vsN, ∃ v ∈ C, v.val = a := fun a ha =>
    mem_valSet.1 (hset ▸ List.mem_toFinset.2 ha)
  have hin := @inside_adj n
  have hadj : ∀ a ∈ C, ∀ b ∈ C, (b.val ∈ eadj (valPairs gs) a.val ↔ G.Adj a b) := by
    intro a ha b hb
    rw [eadj_mem hgs]
    constructor
    · rintro ⟨b', e, h⟩
      have : b' = b := Fin.val_injective e
      exact this ▸ ((hin _ _ _ _).1 h).1
    · exact fun h => ⟨b, rfl, (hin _ _ _ _).2 ⟨h, ha, hb⟩⟩
  have hgsC : ∀ e ∈ valPairs gs, e.1 ∈ valSet C ∧ e.2 ∈ valSet C := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
    have := (hin _ _ _ _).1 (hgs.1 p hp)
    exact ⟨val_mem_valSet.2 this.2.1, val_mem_valSet.2 this.2.2⟩
  have hfsC : ∀ e ∈ valPairs fs, e.1 ∈ valSet C ∧ e.2 ∈ valSet C := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
    have := (hin _ _ _ _).1 (hfs.1 p hp)
    exact ⟨val_mem_valSet.2 this.2.1, val_mem_valSet.2 this.2.2⟩
  have hfl : ∀ a ∈ C, ∀ w, w ∈ eadj (valPairs fs) a.val ↔
      (w ∈ valSet C ∧ prF F r 0 w = a.val + 1) ∨ prF F r 0 a.val = w + 1 := by
    intro a ha w
    rw [eadj_mem hfs]
    have e : (∃ b : Fin n, b.val = w ∧ (inside F C).Adj a b)
        ↔ ∃ b ∈ C, b.val = w ∧ F.Adj a b := by
      constructor
      · rintro ⟨b, e, h⟩
        have := (hin _ _ _ _).1 h
        exact ⟨b, this.2.2, e, this.1⟩
      · rintro ⟨b, hb, e, h⟩
        exact ⟨b, e, (hin _ _ _ _).2 ⟨h, ha, hb⟩⟩
    rw [e, tree.nbr ha w]
    refine or_congr Iff.rfl ⟨fun h => h.2, fun h => ⟨fun c => ?_, h⟩⟩
    rw [prF_val, if_pos c] at h
    omega
  have hslk : ∀ v ∈ C, (dFN v.val ≤ k ↔ deg F v ≤ k) := fun v _ => by rw [dFv]
  have L1 : Loc n k u.val r.val vsN (prF F r 0) (depF F r) dFN (valPairs gs) (valPairs fs)
      (pathF F) := by
    refine
      { nodup := hvsN ▸ hnd.map Fin.val_injective
        head := ⟨tl.map Fin.val, by rw [hvsN, hr, List.map_cons]⟩
        lt := fun a ha => ?_
        k_le := hk.le
        tree := hset ▸ tree.rooted
        pr_root := by rw [prF_val, if_pos rfl]
        pr_le := fun a ha => ?_
        dep_le := fun a ha => ?_
        pfun := hset ▸ tree.pathFun
        dF_le := fun a ha => ?_
        gs_mem := fun e he => ?_
        fs_mem := fun e he => ?_
        fl_nodup := fun a _ => eadj_nodup_of hfs a
        fl_mem := fun a ha w => ?_
        covered := fun Q hQ => ?_ }
    · obtain ⟨v, _, rfl⟩ := hmemN a ha
      exact v.isLt
    · obtain ⟨v, hv, rfl⟩ := hmemN a ha
      exact tree.pr_le (Nat.zero_le _) (val_mem_valSet.2 hv)
    · obtain ⟨v, hv, rfl⟩ := hmemN a ha
      exact tree.dep_le (val_mem_valSet.2 hv)
    · obtain ⟨v, _, rfl⟩ := hmemN a ha
      rw [dFv]
      exact deg_le F v
    · have := hgsC e he
      rw [← hset] at this
      exact ⟨List.mem_toFinset.1 this.1, List.mem_toFinset.1 this.2⟩
    · have := hfsC e he
      rw [← hset] at this
      exact ⟨List.mem_toFinset.1 this.1, List.mem_toFinset.1 this.2⟩
    · obtain ⟨v, hv, rfl⟩ := hmemN a ha
      rw [hfl v hv w, ← List.mem_toFinset, hset]
    · rw [hset] at hQ
      have hQ' := hQ
      have o2 : RegionOutcome G F k C (Q.image (lift n)) :=
        outcome_transfer hF.2 hCc hadj hslk hQ'
      obtain ⟨R, hR, hCR⟩ := rerun hF.2 hμc hCc out1 hCμ o2
      obtain ⟨R0, hR0, rfl⟩ := Finset.mem_image.1 hR
      exact ⟨R0, hR0, mem_lift.1 (hCR huC)⟩
  obtain ⟨I, hI⟩ : ∃ I, I = input4 n k u.val vsN dFN (valPairs gs) (valPairs fs) := ⟨_, rfl⟩
  have hrec : (vs.flatMap fun v => [(v.val : ℤ), (deg F v : ℤ)])
      = (vsN.flatMap fun v => [v, dFN v]).map fun a : ℕ => (a : ℤ) := by
    rw [hvsN, List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr (fun v _ => ?_)
    simp [dFv]
  have henc : encRegionInput n k u F vs gs fs = I.map fun a : ℕ => (a : ℤ) := by
    rw [hI]
    unfold encRegionInput input4
    rw [hrec, ← pairs_cast gs, ← pairs_cast fs]
    simp [hvsN, valPairs_length]
  rw [henc]
  obtain ⟨m, hm⟩ : ∃ m, m = numEdges (inside G C) := ⟨_, rfl⟩
  rw [← hm]
  have hgm : gs.length = m := hm ▸ edgeList_length hgs
  have hfm : fs.length ≤ m := by
    rw [hm, edgeList_length hfs]
    unfold numEdges
    refine Nat.card_mono (Set.toFinite _) (edgeSet_mono (fun a b h => ?_))
    rw [hin] at h ⊢
    exact ⟨hF.1 h.1, h.2⟩
  have hvslen : vs.length = C.card := by rw [← hvs, List.toFinset_card_of_nodup hnd]
  have hCn : C.card ≤ n := le_trans (Finset.card_le_univ _) (by simp)
  have hCm : C.card ≤ m + 1 := by
    have := card_le_of_fconn (G := G) ⟨u, huC⟩ hgs (fun a ha b hb => by
      obtain ⟨p, hp⟩ := hCc a ha b hb
      refine ⟨p.mapLe hF.1, fun v hv => hp v ?_⟩
      rwa [Walk.support_mapLe_eq_support] at hv)
    omega
  have hvl : vsN.length = C.card := by rw [hvsN, List.length_map, hvslen]
  have hIlen : I.length = 6 + 2 * C.card + 2 * m + 2 * fs.length := by
    rw [hI, input4_length', hvl, valPairs_length, valPairs_length, hgm]
  obtain ⟨V, hVd⟩ : ∃ V, V = 3000 * (n + m + 2) := ⟨_, rfl⟩
  have hVbig : 200 * (n + I.length) + 2000 ≤ V := by omega
  have hIle : ∀ a ∈ I, a ≤ V := by
    intro a ha
    rw [hI] at ha
    simp only [input4, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap] at ha
    rcases ha with (((((rfl | rfl | rfl | rfl) | ⟨v, hv, ha⟩) | rfl) | ha) | rfl) | ha
    · omega
    · omega
    · have := u.isLt; omega
    · omega
    · obtain ⟨w, _, rfl⟩ := hmemN v hv
      rcases ha with rfl | rfl
      · have := w.isLt; omega
      · rw [dFv]
        have := deg_le F w
        omega
    · rw [valPairs_length]; omega
    · simp only [pairs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ha
      obtain ⟨e, he, ha⟩ := ha
      have := valPairs_lt gs e he
      rcases ha with rfl | rfl <;> omega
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
  have run := reduction_prog_spec L1 I hI σ0 s0 sseg szero (hσ0 ▸ hb) hVbig
  refine RAM.haltsWithin_of_runs (V := V) (C := 3000) hb (by omega) ?_
  rw [← hσ0]
  refine RAM.r_mono run ?_
  rintro t σ' ⟨ht, X, Y, A, Q, hist, hout, hZ⟩
  rw [hset] at hist hout
  refine ⟨?_, ?_⟩
  · rw [pow_one]
    have hlog := one_le_logb n
    have hsz := size_le_logb n
    obtain ⟨Lg, hX⟩ : ∃ X, X = Real.logb 2 ((n : ℝ) + 2) := ⟨_, rfl⟩
    rw [← hX] at hlog hsz ⊢
    rw [valPairs_length, valPairs_length, hvl, hgm] at ht
    have htN : t ≤ 20000 * (Nat.size n + 2) * (3 * m) + 20000 * (3 * m + 2) := by
      refine le_trans ht (Nat.add_le_add (Nat.mul_le_mul_left _ (by omega))
        (Nat.mul_le_mul_left _ (by omega)))
    have htR : (t : ℝ) ≤ 20000 * ((Nat.size n : ℝ) + 2) * (3 * (m : ℝ)) +
        20000 * (3 * (m : ℝ) + 2) := by exact_mod_cast htN
    have h1 : (t : ℝ) ≤ 20000 * (4 * Lg) * (3 * (m : ℝ)) + 20000 * (3 * (m : ℝ) + 2) := by
      refine le_trans htR ?_
      have : (0 : ℝ) ≤ 3 * (m : ℝ) := by positivity
      have := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsz (show (0 : ℝ) ≤ 20000 by norm_num)) this
      linarith
    have h2 : (m : ℝ) ≤ (m : ℝ) * Lg := le_mul_of_one_le_right (by positivity) hlog
    have h3 : (0 : ℝ) ≤ (m : ℝ) := by positivity
    nlinarith
  · -- the output
    obtain ⟨R, hR, huR⟩ := L1.covered Q (by rw [hset]; exact hout)
    obtain ⟨sub, _, tr⟩ := hist.tree tree.pathFun
    obtain ⟨Z, hZt, hZnd, hZin⟩ := tr R hR u.val huR
    -- `R` is the whole region
    have o2 : RegionOutcome G F k C (Q.image (lift n)) :=
      outcome_transfer hF.2 hCc hadj hslk hout
    obtain ⟨R', hR', hCR⟩ := rerun hF.2 hμc hCc out1 hCμ o2
    obtain ⟨R0, hR0, rfl⟩ := Finset.mem_image.1 hR'
    obtain ⟨_, disj, _⟩ := hist.tree tree.pathFun
    have eR : R = R0 := disj R hR R0 hR0 u.val huR (mem_lift.1 (hCR huC))
    have hRC : R = valSet C := by
      refine Finset.Subset.antisymm (sub R hR) (fun a ha => ?_)
      obtain ⟨v, hv, rfl⟩ := mem_valSet.1 ha
      rw [eR]
      exact mem_lift.1 (hCR hv)
    have hL : lift n R = C := by
      ext v
      rw [mem_lift, hRC, val_mem_valSet]
    have H := history (G := G) (k := k) (slk := fun v => dFN v ≤ k) hF.1 hfeas tree hadj hslk hist R hR
    obtain ⟨ok, good⟩ := H.2 u.val huR Z hZt
    obtain ⟨g1, g2, _, g4, g5, _⟩ := good F hF.1 hF.2 (fun _ _ _ _ => Iff.rfl) (fun _ _ => rfl) hfeas
    obtain ⟨F', hF'⟩ : ∃ F', F' = edit (fun v => dFN v ≤ k) X Y A F Z := ⟨_, rfl⟩
    rw [← hF'] at g1 g2 g4 g5
    have hin' : MinDegST.Red.Inside (fun v => dFN v ≤ k) X Y A R Z := hZin
    have inC : ∀ a : Fin n, a.val ∈ R → a ∈ C := fun a ha => by
      rwa [← hL, mem_lift]
    have hZ' := hZ Z hZt hZnd
    obtain ⟨D, hD, hfin⟩ := hZ'
    obtain ⟨o0, oseg⟩ := hfin _ rfl
    rw [out_facts o0 oseg]
    refine ⟨F', ?_, ?_, ⟨g1, g2⟩, g4 u rfl, g5⟩
    swap
    · ext a b
      rw [sdiff_adj, sdiff_adj, hin, hin]
      by_cases c : a ∈ C ∧ b ∈ C
      · constructor
        · rintro ⟨h1, h2⟩
          exact absurd ⟨h1, c⟩ h2
        · rintro ⟨h1, h2⟩
          exact absurd ⟨h1, c⟩ h2
      · have e : F'.Adj a b ↔ F.Adj a b := by
          rw [hF']
          refine hin'.adj_iff (fun h => c ⟨inC _ h.1, inC _ h.2⟩)
        rw [e]
    · -- the listed edges
      have lt1 : ∀ z ∈ Z, ¬ dFN z ≤ k → X z < n ∧ Y z < n := by
        intro z hz hs
        have := (hin' z hz).2 hs
        exact ⟨lt_of_mem_valSet (sub R hR this.1), lt_of_mem_valSet (sub R hR this.2.1)⟩
      have hDZ : ∀ z, z ∈ D ↔ z ∈ Z := fun z => hD.mem_iff
      have hzn : 0 < n := by omega
      obtain ⟨toF, htoF⟩ : ∃ f : ℕ → Fin n, f = fun a => if h : a < n then ⟨a, h⟩
          else ⟨0, hzn⟩ := ⟨_, rfl⟩
      have toF_val : ∀ a < n, (toF a).val = a := fun a ha => by
        rw [htoF]; simp [ha]
      obtain ⟨added, hadded⟩ : ∃ l : List (Fin n × Fin n),
          l = (D.filter fun z => ¬ dFN z ≤ k).map fun z => (toF (X z), toF (Y z)) := ⟨_, rfl⟩
      obtain ⟨keptF, hkeptF⟩ : ∃ l : List (Fin n × Fin n),
          l = fs.filter fun p => ¬ Del (fun v => dFN v ≤ k) A Z p.1.val p.2.val := ⟨_, rfl⟩
      have memD : ∀ z, z ∈ (D.filter fun z => ¬ dFN z ≤ k) ↔ z ∈ Z ∧ ¬ dFN z ≤ k := by
        intro z
        rw [List.mem_filter, hDZ, decide_eq_true_eq]
      have eadds : valPairs added = adds (fun v => dFN v ≤ k) X Y D := by
        unfold valPairs adds
        rw [hadded, List.map_map]
        refine List.map_congr_left (fun z hz => ?_)
        obtain ⟨hz, hs⟩ := (memD z).1 hz
        obtain ⟨a, b⟩ := lt1 z hz hs
        simp [toF_val _ a, toF_val _ b]
      have edel : ∀ a b : ℕ, Deleted (mark (fun v => dFN v ≤ k) A D) (a, b) ↔ Del (fun v => dFN v ≤ k) A Z a b := by
        intro a b
        unfold Deleted mark Del
        constructor
        · rintro (h | h)
          · split at h
            · rename_i c
              exact ⟨a, (hDZ a).1 c.1, c.2, Or.inl ⟨rfl, by simp only at h; omega⟩⟩
            · simp at h
          · split at h
            · rename_i c
              exact ⟨b, (hDZ b).1 c.1, c.2, Or.inr ⟨rfl, by simp only at h; omega⟩⟩
            · simp at h
        · rintro ⟨z, hz, hs, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩
          · left
            subst e1
            rw [if_pos ⟨(hDZ _).2 hz, hs⟩, e2]
          · right
            subst e1
            rw [if_pos ⟨(hDZ _).2 hz, hs⟩, e2]
      have ekept : valPairs keptF = kept (mark (fun v => dFN v ≤ k) A D) (valPairs fs) := by
        unfold valPairs kept
        rw [hkeptF, List.filter_map]
        congr 1
        refine List.filter_congr (fun p _ => ?_)
        simp only [Function.comp_apply]
        exact decide_eq_decide.2 (not_congr (edel _ _).symm)
      have addedF : ∀ p ∈ added, Add (fun v => dFN v ≤ k) X Y Z p.1.val p.2.val ∧ G.Adj p.1 p.2 ∧
          ¬ F.Adj p.1 p.2 ∧ p.1 ∈ C ∧ p.2 ∈ C := by
        intro p hp
        rw [hadded] at hp
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hp
        obtain ⟨hz, hs⟩ := (memD z).1 hz
        obtain ⟨a, b⟩ := lt1 z hz hs
        have m := (hin' z hz).2 hs
        have := ok.1 z hz hs _ _ (toF_val _ a) (toF_val _ b)
        refine ⟨⟨z, hz, hs, Or.inl ⟨toF_val _ a, toF_val _ b⟩⟩, this.1, this.2,
          inC _ (by show (toF (X z)).val ∈ R; rw [toF_val _ a]; exact m.1),
          inC _ (by show (toF (Y z)).val ∈ R; rw [toF_val _ b]; exact m.2.1)⟩
      have keptmem : ∀ p ∈ keptF, p ∈ fs ∧ ¬ Del (fun v => dFN v ≤ k) A Z p.1.val p.2.val := by
        intro p hp
        rw [hkeptF, List.mem_filter] at hp
        exact ⟨hp.1, of_decide_eq_true hp.2⟩
      refine ⟨added ++ keptF, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro p hp
        rw [hin, hF', edit_adj]
        rcases List.mem_append.1 hp with hp | hp
        · obtain ⟨a1, a2, _, a4, a5⟩ := addedF p hp
          exact ⟨⟨a2.ne, Or.inr a1⟩, a4, a5⟩
        · obtain ⟨a1, a2⟩ := keptmem p hp
          have := (hin _ _ _ _).1 (hfs.1 p a1)
          exact ⟨⟨this.1.ne, Or.inl ⟨this.1, a2⟩⟩, this.2⟩
      · rw [List.map_append, List.nodup_append]
        refine ⟨?_, ?_, ?_⟩
        · have e : (added.map fun p => s(p.1, p.2)).map (Sym2.map Fin.val)
              = (D.filter fun z => ¬ dFN z ≤ k).map fun z => s(X z, Y z) := by
            rw [hadded, List.map_map, List.map_map]
            refine List.map_congr_left (fun z hz => ?_)
            obtain ⟨hz, hs⟩ := (memD z).1 hz
            obtain ⟨a, b⟩ := lt1 z hz hs
            simp [toF_val _ a, toF_val _ b]
          refine List.Nodup.of_map (Sym2.map Fin.val) ?_
          rw [e]
          exact ((hD.filter _).map _).nodup_iff.2 ok.2
        · rw [hkeptF]
          exact hfs.2.1.sublist (List.filter_sublist.map _)
        · intro e1 h1 e2 h2 ee
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h1
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h2
          have a := (addedF p hp).2.2.1
          have b := ((hin _ _ _ _).1 (hfs.1 q (keptmem q hq).1)).1
          apply a
          rw [← mem_edgeSet, ee, mem_edgeSet]
          exact b
      · intro e he
        induction e using Sym2.ind with
        | _ a b =>
          rw [mem_edgeSet, hin] at he
          obtain ⟨he, haC, hbC⟩ := he
          rw [hF', edit_adj] at he
          rw [List.map_append, List.mem_append]
          obtain ⟨ne, ⟨hFab, nd⟩ | hadd⟩ := he
          · right
            have : s(a, b) ∈ fs.map fun p => s(p.1, p.2) :=
              hfs.2.2 _ ((hin _ _ _ _).2 ⟨hFab, haC, hbC⟩)
            obtain ⟨p, hp, e⟩ := List.mem_map.1 this
            refine List.mem_map.2 ⟨p, ?_, e⟩
            rw [hkeptF, List.mem_filter, decide_eq_true_eq]
            refine ⟨hp, fun c => nd ?_⟩
            rcases Sym2.eq_iff.1 e with ⟨e1, e2⟩ | ⟨e1, e2⟩
            · rwa [e1, e2] at c
            · rw [e1, e2] at c
              exact c.symm
          · left
            obtain ⟨z, hz, hs, h⟩ := hadd
            obtain ⟨xz, yz⟩ := lt1 z hz hs
            refine List.mem_map.2 ⟨(toF (X z), toF (Y z)), ?_, ?_⟩
            · rw [hadded]
              exact List.mem_map.2 ⟨z, (memD z).2 ⟨hz, hs⟩, rfl⟩
            · rcases h with ⟨e1, e2⟩ | ⟨e1, e2⟩
              · have ea : toF (X z) = a := Fin.val_injective (by rw [toF_val _ xz, e1])
                have eb : toF (Y z) = b := Fin.val_injective (by rw [toF_val _ yz, e2])
                rw [ea, eb]
              · have ea : toF (X z) = b := Fin.val_injective (by rw [toF_val _ xz, e1])
                have eb : toF (Y z) = a := Fin.val_injective (by rw [toF_val _ yz, e2])
                show s(toF (X z), toF (Y z)) = s(a, b)
                rw [ea, eb]
                exact Sym2.eq_swap
      · rw [List.map_append]
        have e1 := pairs_cast added
        have e2 := pairs_cast keptF
        rw [eadds] at e1
        rw [ekept] at e2
        unfold encPairs at e1 e2 ⊢
        rw [List.flatMap_append, ← e1, ← e2]

end MinDegST.Red
end

section
namespace MinDegST.AddOne

theorem chk_solution :
    ∃ (P : CongruencyTU.Program) (width : ℕ) (K : ℝ) (c : ℕ), Deterministic P ∧ 0 < K ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (k : ℕ) (F : SimpleGraph (Fin n))
        (M : Finset (Molecule n)) (𝓡 : Finset (Finset (Fin n))) (C : Finset (Fin n)) (u : Fin n)
        (vs : List (Fin n)) (gs fs : List (Fin n × Fin n)),
        G.Connected → HasSpanningTreeLE G k → k < n →
        IsForestOf G F → Feasible k F → IsMolDecomp F M → IsRegionsOf G F k M 𝓡 →
        C ∈ 𝓡 → u ∈ C →
        vs.Nodup → vs.toFinset = C → IsEdgeListOf (inside G C) gs → IsEdgeListOf (inside F C) fs →
          WordBounded P (encRegionInput n k u F vs gs fs) width (n + numEdges (inside G C)) ∧
          HaltsWithin P (encRegionInput n k u F vs gs fs)
            (K * (numEdges (inside G C) : ℝ) * (Real.logb 2 ((n : ℝ) + 2)) ^ c + K)
            (fun out => ∃ F' : SimpleGraph (Fin n), EncodesEdges out (inside F' C) ∧
              F' \ inside F' C = F \ inside F C ∧
              IsForestOf G F' ∧ deg F' u ≤ k ∧ Feasible k F') := MinDegST.Red.main_thm

end MinDegST.AddOne

end

theorem solution : type_of% @MinDegST.AddOne.chk_solution := @MinDegST.AddOne.chk_solution
