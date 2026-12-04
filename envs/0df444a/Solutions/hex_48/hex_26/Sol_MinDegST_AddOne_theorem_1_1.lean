-- Prove2me | solution 1 for MinDegST.AddOne.theorem_1_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T01:16:50.218178+00:00
-- url     : https://prove2.me/submissions/0e8ecce1-0d94-4d09-ad77-d9955f3e3d42
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Set
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.ByContra
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Algebra.Group.Action.Defs
import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt
import Definitions.hex_3b.hex_0b.Def_CongruencyTU_Machine
import Definitions.hex_70.hex_f7.Def_MinDegST_AddOne_Machine
import Definitions.hex_fe.hex_ac.Def_MinDegST_ChainProgram
import Definitions.hex_fb.hex_77.Def_MinDegST_DriverProgram
import Definitions.hex_0f.hex_30.Def_MinDegST_AddOne_Graph
import Theorems.hex_a0.hex_ab.Thm_MinDegST_AddOne_theorem_13_1_total
import Theorems.hex_db.hex_5c.Thm_MinDegST_AddOne_lemma_13_2
import Theorems.hex_b9.hex_ef.Thm_MinDegST_RAM_relocate_spec
import Theorems.hex_fe.hex_fd.Thm_MinDegST_RAM_writeOut_spec
import Theorems.hex_40.hex_08.Thm_MinDegST_Driver_mainStmt_spec
import Theorems.hex_e8.hex_c7.Thm_MinDegST_Driver_main_trivial_spec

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

theorem r_seq {a b : Stmt}
    (h : Runs V a σ (fun k1 σ1 => Runs V b σ1 (fun k2 σ2 => Q (k1 + k2) σ2))) :
    Runs V (.seq a b) σ Q := by
  obtain ⟨k1, σ1, h1, k2, σ2, h2, hQ⟩ := h
  exact ⟨k1 + k2, σ2, .seq _ _ _ _ _ _ _ h1 h2, hQ⟩

end rules

/-! ### Rules for natural-number values -/

section natRules
variable {V : ℕ} {σ : Regs} {Q : ℕ → Regs → Prop}

theorem exec_bounded {s : Stmt} {σ σ' : Regs} {k : ℕ} (h : Exec V s σ k σ') :
    Bounded V σ → Bounded V σ' := by
  induction h with
  | skip σ => exact id
  | const d c σ hv => exact fun hb => bounded_update hb d hv
  | copy d s σ => exact fun hb => bounded_update hb d (hb s)
  | add d a b σ hv => exact fun hb => bounded_update hb d hv
  | sub d a b σ hv => exact fun hb => bounded_update hb d hv
  | mul d a b σ hv => exact fun hb => bounded_update hb d hv
  | div d a b σ hv => exact fun hb => bounded_update hb d hv
  | mod d a b σ hv => exact fun hb => bounded_update hb d hv
  | load d a σ => exact fun hb => bounded_update hb d (hb _)
  | store a s σ => exact fun hb => bounded_update hb _ (hb s)
  | seq s t σ σ₁ σ₂ k₁ k₂ _ _ ih1 ih2 => exact fun hb => ih2 (ih1 hb)
  | ifle_t x y s t σ σ' k _ _ ih => exact ih
  | ifle_f x y s t σ σ' k _ _ ih => exact ih
  | while_done x y body σ _ => exact id
  | while_step x y body σ σ₁ σ₂ k₁ k₂ _ _ _ ih1 ih2 => exact fun hb => ih2 (ih1 hb)

/-- Boundedness of the registers is preserved and may be added to any postcondition. -/
theorem r_bounded {s : Stmt} (hb : Bounded V σ) (h : Runs V s σ Q) :
    Runs V s σ (fun k σ' => Q k σ' ∧ Bounded V σ') := by
  obtain ⟨k, σ', h1, h2⟩ := h
  exact ⟨k, σ', h1, h2, exec_bounded h1 hb⟩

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

theorem deterministic_program (s : Stmt) : Deterministic (program s) := program_det s

end MinDegST.RAM
end

section
/-! Calling an arbitrary deterministic program of the mission's RAM as a subroutine. -/

set_option autoImplicit false

namespace MinDegST.Sim

open CongruencyTU MinDegST.AddOne MinDegST.RAM Function

def toOp : Instr → Op
  | .const d c => .const d c
  | .copy d s => .copy d s
  | .add d a b => .add d a b
  | .sub d a b => .sub d a b
  | .mul d a b => .mul d a b
  | .div d a b => .div d a b
  | .mod d a b => .mod d a b
  | .jle a b t => .jle a b t
  | .load d a => .load d a
  | .store a s => .store a s
  | .coin _ => .halt
  | .query _ => .halt
  | .halt => .halt

variable {P : CongruencyTU.Program} {I : List ℤ}

abbrev runD (P : CongruencyTU.Program) (I : List ℤ) (t : ℕ) : State :=
  CongruencyTU.run P noOracle noCoins I t

def start (I : List ℤ) : St := ⟨0, (initState I).reg⟩

lemma isHalt_iff (hP : Deterministic P) (s : State) :
    isHalt (P.map toOp) ⟨s.pc, s.reg⟩ ↔ isHalted P s = true := by
  unfold isHalt isHalted
  simp only [List.getElem?_map]
  cases h : P[s.pc]? with
  | none => simp
  | some i =>
    have hm := List.mem_of_getElem? h
    cases i with
    | coin d => exact absurd hm (hP.1 d)
    | query a => exact absurd hm (hP.2 a)
    | _ => simp [toOp]

lemma step_eq (hP : Deterministic P) (s : State) :
    stepOp (P.map toOp) ⟨s.pc, s.reg⟩ =
      ⟨(step P noOracle noCoins s).pc, (step P noOracle noCoins s).reg⟩ ∧
    (step P noOracle noCoins s).cost = s.cost + (if isHalted P s then 0 else 1) := by
  unfold stepOp step isHalted
  simp only [List.getElem?_map]
  cases h : P[s.pc]? with
  | none => simp
  | some i =>
    have hm := List.mem_of_getElem? h
    cases i with
    | coin d => exact absurd hm (hP.1 d)
    | query a => exact absurd hm (hP.2 a)
    | _ => simp [toOp, St.set, State.setNext]

lemma iterate_eq (hP : Deterministic P) (t : ℕ) :
    (stepOp (P.map toOp))^[t] (start I) = ⟨(runD P I t).pc, (runD P I t).reg⟩ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [iterate_succ_apply', ih, (step_eq hP _).1]
    rfl

lemma step_halted (s : State) (h : isHalted P s = true) : step P noOracle noCoins s = s := by
  unfold isHalted at h
  unfold step
  cases hs : P[s.pc]? with
  | none => rfl
  | some i =>
    rw [hs] at h
    cases i <;> simp_all

lemma run_stable {t u : ℕ} (h : isHalted P (runD P I t) = true) (htu : t ≤ u) :
    runD P I u = runD P I t := by
  induction u, htu using Nat.le_induction with
  | base => rfl
  | succ u _ ih =>
    have : runD P I (u+1) = step P noOracle noCoins (runD P I u) := rfl
    rw [this, ih, step_halted _ h]

lemma cost_eq (hP : Deterministic P) (t : ℕ) (h : ∀ u < t, ¬ isHalted P (runD P I u) = true) :
    (runD P I t).cost = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have : runD P I (t+1) = step P noOracle noCoins (runD P I t) := rfl
    rw [this, (step_eq hP _).2, ih (fun u hu => h u (by omega)), if_neg (h t (by omega))]

/-- `HaltsWithin` gives a halting step number within the budget. -/
lemma halting_step (hP : Deterministic P) {B : ℝ} {Good : List ℤ → Prop}
    (h : HaltsWithin P I B Good) :
    ∃ t : ℕ, (t:ℝ) ≤ B ∧ isHalted P (runD P I t) = true ∧ Good (outputOf (runD P I t)) := by
  classical
  obtain ⟨t, ht, hc, hg⟩ := h
  have ex : ∃ u, isHalted P (runD P I u) = true := ⟨t, ht⟩
  have h0 := Nat.find_spec ex
  have hle : Nat.find ex ≤ t := Nat.find_min' ex ht
  have e : runD P I t = runD P I (Nat.find ex) := run_stable h0 hle
  refine ⟨Nat.find ex, ?_, h0, e ▸ hg⟩
  have : (runD P I t).cost = Nat.find ex := by
    rw [e]; exact cost_eq hP _ (fun u hu => Nat.find_min ex hu)
  rw [← this]
  exact hc

/-- A bound on the static addresses, constants, jump targets and the length of a program. -/
def Op.size : Op → ℕ
  | .const d c => d + c.natAbs
  | .copy d s => d + s
  | .add d a b => d + a + b
  | .sub d a b => d + a + b
  | .mul d a b => d + a + b
  | .div d a b => d + a + b
  | .mod d a b => d + a + b
  | .jle a b t => a + b + t
  | .load d a => d + a
  | .store a s => a + s
  | .halt => 0

lemma Op.fits_of_size {o : Op} {V : ℕ} (h : o.size ≤ V) : o.Fits V := by
  cases o <;> simp only [Op.size, Op.Fits] at * <;> omega

/-- The constant of a program: every bound `V ≥ progSize P` may be used to call it. -/
def progSize (P : CongruencyTU.Program) : ℕ :=
  P.length + ((P.map toOp).map Op.size).sum

lemma fits_prog {V : ℕ} (h : progSize P ≤ V) :
    (P.map toOp).length ≤ V ∧ ∀ o ∈ P.map toOp, o.Fits V := by
  unfold progSize at h
  refine ⟨by simp; omega, fun o ho => Op.fits_of_size ?_⟩
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := Op.size) ho)
  omega

end MinDegST.Sim
end

section
/-! Pure facts: connectivity of edge lists, the union-find state, degrees. -/

set_option autoImplicit false

namespace MinDegST.Driver

open Function

lemma pairs_cons (e : ℕ × ℕ) (l : List (ℕ × ℕ)) : pairs (e :: l) = e.1 :: e.2 :: pairs l := rfl

lemma pairs_length (l : List (ℕ × ℕ)) : (pairs l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons e l ih => rw [pairs_cons]; simp only [List.length_cons, ih]; omega

lemma conn_refl (p : List (ℕ × ℕ)) (u : ℕ) : Conn p u u := Relation.EqvGen.refl u

lemma conn_symm {p : List (ℕ × ℕ)} {u v : ℕ} (h : Conn p u v) : Conn p v u :=
  Relation.EqvGen.symm _ _ h

lemma conn_trans {p : List (ℕ × ℕ)} {u v w : ℕ} (h : Conn p u v) (h' : Conn p v w) : Conn p u w :=
  Relation.EqvGen.trans _ _ _ h h'

lemma conn_mem {p : List (ℕ × ℕ)} {u v : ℕ} (h : (u, v) ∈ p) : Conn p u v :=
  Relation.EqvGen.rel _ _ h

lemma conn_nil {u v : ℕ} (h : Conn [] u v) : u = v := by
  unfold Conn at h
  induction h with
  | rel _ _ h => simp at h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

lemma conn_mono {p p' : List (ℕ × ℕ)} (hp : ∀ e ∈ p, e ∈ p') {u v : ℕ} (h : Conn p u v) :
    Conn p' u v := by
  unfold Conn at h
  induction h with
  | rel x y h => exact conn_mem (hp _ h)
  | refl x => exact conn_refl _ _
  | symm x y _ ih => exact conn_symm ih
  | trans x y z _ _ ih ih' => exact conn_trans ih ih'

lemma conn_snoc {p : List (ℕ × ℕ)} {a b u v : ℕ} :
    Conn (p ++ [(a, b)]) u v ↔
      Conn p u v ∨ (Conn p u a ∧ Conn p b v) ∨ (Conn p u b ∧ Conn p a v) := by
  constructor
  · intro h
    unfold Conn at h
    induction h with
    | rel x y h =>
      rcases List.mem_append.1 h with h | h
      · exact Or.inl (conn_mem h)
      · simp only [List.mem_singleton, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact Or.inr (Or.inl ⟨conn_refl _ _, conn_refl _ _⟩)
    | refl x => exact Or.inl (conn_refl _ _)
    | symm x y _ ih =>
      rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (conn_symm h)
      · exact Or.inr (Or.inr ⟨conn_symm h2, conn_symm h1⟩)
      · exact Or.inr (Or.inl ⟨conn_symm h2, conn_symm h1⟩)
    | trans x y z _ _ ih ih' =>
      rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases ih' with k | ⟨k1, k2⟩ | ⟨k1, k2⟩
      · exact Or.inl (conn_trans h k)
      · exact Or.inr (Or.inl ⟨conn_trans h k1, k2⟩)
      · exact Or.inr (Or.inr ⟨conn_trans h k1, k2⟩)
      · exact Or.inr (Or.inl ⟨h1, conn_trans h2 k⟩)
      · exact Or.inr (Or.inl ⟨h1, k2⟩)
      · exact Or.inl (conn_trans h1 k2)
      · exact Or.inr (Or.inr ⟨h1, conn_trans h2 k⟩)
      · exact Or.inl (conn_trans h1 k2)
      · exact Or.inr (Or.inr ⟨h1, k2⟩)
  · have mono : ∀ x y, Conn p x y → Conn (p ++ [(a, b)]) x y := fun x y h =>
      conn_mono (fun e he => List.mem_append_left _ he) h
    have ab : Conn (p ++ [(a, b)]) a b := conn_mem (by simp)
    rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact mono _ _ h
    · exact conn_trans (mono _ _ h1) (conn_trans ab (mono _ _ h2))
    · exact conn_trans (mono _ _ h1) (conn_trans (conn_symm ab) (mono _ _ h2))

lemma forestL_nil : ForestL [] := fun p e s h => by simp at h

lemma forestL_snoc {p : List (ℕ × ℕ)} {e : ℕ × ℕ} :
    ForestL (p ++ [e]) ↔ ForestL p ∧ ¬ Conn p e.1 e.2 := by
  constructor
  · intro h
    refine ⟨fun p' e' s hp => h p' e' (s ++ [e]) (by rw [hp]; simp), h p e [] (by simp)⟩
  · rintro ⟨h, hne⟩ p' e' s hp
    rcases List.eq_nil_or_concat s with rfl | ⟨s', x, rfl⟩
    · obtain ⟨h1, h2⟩ := List.append_inj' hp rfl
      simp only [List.cons.injEq, and_true] at h2
      subst h1 h2
      exact hne
    · have hp' : p ++ [e] = (p' ++ e' :: s') ++ [x] := by simpa using hp
      exact h p' e' s' (List.append_inj' hp' rfl).1

lemma degL_nil (v : ℕ) : degL [] v = 0 := rfl

lemma degL_snoc (p : List (ℕ × ℕ)) (a b v : ℕ) :
    degL (p ++ [(a, b)]) v = degL p v + (if a = v then 1 else 0) + (if b = v then 1 else 0) := by
  unfold degL
  simp only [List.countP_append, List.countP_singleton, beq_iff_eq]
  omega

lemma good_nil (n : ℕ) (E : List (ℕ × ℕ)) (k : ℕ) : Good n E k [] :=
  ⟨fun e he => by simp at he, forestL_nil, fun v => by simp [degL_nil]⟩

/-! ## Union-find -/

def cls (n : ℕ) (rep : ℕ → ℕ) (r : ℕ) : Finset ℕ := (Finset.range n).filter fun u => rep u = r

structure UF (n : ℕ) (p : List (ℕ × ℕ)) (pa sz rep : ℕ → ℕ) : Prop where
  rep_lt : ∀ v < n, rep v < n
  rep_rep : ∀ v < n, rep (rep v) = rep v
  root : ∀ v < n, pa v = 0 ↔ rep v = v
  par : ∀ v < n, pa v ≠ 0 → pa v - 1 < n ∧ rep (pa v - 1) = rep v ∧ 2 * sz v ≤ sz (pa v - 1)
  sz_pos : ∀ v < n, 1 ≤ sz v
  sz_le : ∀ v < n, sz v ≤ n
  sz_root : ∀ v < n, pa v = 0 → sz v = (cls n rep v).card
  conn : ∀ u < n, ∀ v < n, rep u = rep v ↔ Conn p u v

lemma uf_nil (n : ℕ) : UF n [] (fun _ => 0) (fun _ => 1) id := by
  refine ⟨fun v h => h, fun _ _ => rfl, fun _ _ => by simp, fun _ _ h => absurd rfl h,
    fun _ _ => le_rfl, fun v h => by omega, fun v h _ => ?_, fun u _ v _ => ?_⟩
  · have : cls n id v = {v} := by
      ext u
      simp only [cls, id_eq, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      omega
    rw [this]; rfl
  · refine ⟨fun h => ?_, conn_nil⟩
    simp only [id_eq] at h
    subst h
    exact conn_refl _ _

lemma uf_card_two {n : ℕ} {p : List (ℕ × ℕ)} {pa sz rep : ℕ → ℕ} (h : UF n p pa sz rep)
    {x y : ℕ} (hx : x < n) (hy : y < n) (hpx : pa x = 0) (hpy : pa y = 0) (hxy : x ≠ y) :
    sz x + sz y ≤ n ∧ (cls n rep x ∪ cls n rep y).card = sz x + sz y := by
  have hd : Disjoint (cls n rep x) (cls n rep y) := by
    rw [Finset.disjoint_left]
    intro u hu hu'
    simp only [cls, Finset.mem_filter] at hu hu'
    exact hxy (hu.2.symm.trans hu'.2)
  have hc : (cls n rep x ∪ cls n rep y).card = sz x + sz y := by
    rw [Finset.card_union_of_disjoint hd, h.sz_root x hx hpx, h.sz_root y hy hpy]
  refine ⟨?_, hc⟩
  rw [← hc]
  refine le_trans (Finset.card_le_card (t := Finset.range n) ?_) (by simp)
  exact Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)

/-- Link the root `x` below the root `y`. -/
lemma uf_union {n : ℕ} {p : List (ℕ × ℕ)} {pa sz rep : ℕ → ℕ} (h : UF n p pa sz rep)
    {a b x y : ℕ} (ha : a < n) (hb : b < n) (hab : rep a ≠ rep b)
    (hxy : x = rep a ∧ y = rep b ∨ x = rep b ∧ y = rep a) (hs : sz x ≤ sz y) :
    UF n (p ++ [(a, b)]) (update pa x (y + 1)) (update sz y (sz x + sz y))
      (fun v => if rep v = x then y else rep v) := by
  have hxn : x < n := by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact h.rep_lt _ ‹_›
  have hyn : y < n := by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact h.rep_lt _ ‹_›
  have hrx : rep x = x := by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact h.rep_rep _ ‹_›
  have hry : rep y = y := by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact h.rep_rep _ ‹_›
  have hne : x ≠ y := by
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hab, hab.symm]
  have hpx : pa x = 0 := (h.root x hxn).2 hrx
  have hpy : pa y = 0 := (h.root y hyn).2 hry
  obtain ⟨hsum, hcard⟩ := uf_card_two h hxn hyn hpx hpy hne
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    show (if rep v = x then y else rep v) < n
    split_ifs
    exacts [hyn, h.rep_lt v hv]
  · intro v hv
    by_cases c : rep v = x
    · simp [c, hry, hne.symm]
    · simp [c, h.rep_rep v hv]
  · intro v hv
    show _ ↔ (if rep v = x then y else rep v) = v
    by_cases e : v = x
    · subst e
      rw [update_self, if_pos hrx]
      exact ⟨fun c => by omega, fun c => absurd c.symm hne⟩
    · rw [update_of_ne e]
      by_cases c : rep v = x
      · rw [if_pos c]
        constructor
        · intro hp
          exact absurd (((h.root v hv).1 hp).symm.trans c) e
        · intro c'
          subst c'
          exact absurd (hry.symm.trans c) hne.symm
      · rw [if_neg c]; exact h.root v hv
  · intro v hv hp
    by_cases e : v = x
    · subst e
      rw [update_self, Nat.add_sub_cancel]
      refine ⟨hyn, ?_, ?_⟩
      · simp [hry, hne.symm, hrx]
      · rw [update_of_ne hne, update_self]; omega
    · rw [update_of_ne e] at hp ⊢
      obtain ⟨h1, h2, h3⟩ := h.par v hv hp
      refine ⟨h1, by simp only [h2], ?_⟩
      have vy : v ≠ y := fun c => hp (c ▸ hpy)
      rw [update_of_ne vy]
      by_cases c : pa v - 1 = y
      · rw [c, update_self]; rw [c] at h3; omega
      · rw [update_of_ne c]; exact h3
  · intro v hv
    rw [update_apply]
    split_ifs
    · have := h.sz_pos y hyn; omega
    · exact h.sz_pos v hv
  · intro v hv
    rw [update_apply]
    split_ifs
    exacts [hsum, h.sz_le v hv]
  · intro v hv hp
    have vx : v ≠ x := fun c => by rw [c, update_self] at hp; omega
    rw [update_of_ne vx] at hp
    have hrv : rep v = v := (h.root v hv).1 hp
    by_cases vy : v = y
    · subst vy
      rw [update_self, ← hcard]
      congr 1
      ext u
      simp only [cls, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      by_cases c : rep u = x
      · simp only [c, ↓reduceIte, and_true]
        exact ⟨fun h => h.elim id And.left, fun h => Or.inl h⟩
      · simp only [c, ↓reduceIte, and_false, false_or]
    · rw [update_of_ne vy, h.sz_root v hv hp]
      congr 1
      ext u
      simp only [cls, Finset.mem_filter, Finset.mem_range]
      by_cases c : rep u = x
      · rw [if_pos c, c]
        constructor
        · rintro ⟨_, e⟩; exact absurd e.symm vx
        · rintro ⟨_, e⟩; exact absurd e.symm vy
      · rw [if_neg c]
  · intro u hu v hv
    rw [conn_snoc, ← h.conn u hu v hv, ← h.conn u hu a ha, ← h.conn b hb v hv,
      ← h.conn u hu b hb, ← h.conn a ha v hv]
    show (if rep u = x then y else rep u) = (if rep v = x then y else rep v) ↔ _
    rcases hxy with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> subst e1 e2 <;> split_ifs <;> grind

end MinDegST.Driver
end

section
/-! Small lemmas shared by the phase proofs. -/

set_option autoImplicit false

namespace MinDegST.Driver

open MinDegST.RAM MinDegST.Sim Function

lemma lay (q : Par) : q.B + 2 * q.m + 102 = q.HA ∧ q.HA + q.n * q.n = q.PA ∧ q.PA + q.n = q.SZ ∧
    q.SZ + q.n = q.DG ∧ q.DG + q.n = q.FC ∧ q.FC + 2 * q.n = q.BS ∧ q.BS + 2 * q.n + 8 = q.BL := by
  unfold Par.BL Par.BS Par.FC Par.DG Par.SZ Par.PA Par.HA
  omega

lemma getD_out (l : List ℕ) (i : ℕ) (h : l.length ≤ i) : l.getD i 0 = 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none h, Option.getD_none]

lemma emem_nil (σ : Regs) (a : ℕ) : EMem σ a [] := fun j hj => by simp at hj

lemma memOf_bound {I : List ℕ} {V : ℕ} (hL : I.length ≤ V) (h : ∀ a ∈ I, a ≤ V) (j : ℕ) :
    (memOf I j).natAbs ≤ V := by
  unfold memOf
  split_ifs
  · simpa using hL
  · rw [Int.natAbs_natCast, List.getD_eq_getElem?_getD]
    cases hj : I[j - 1]? with
    | none => simp
    | some z => exact h z (List.mem_of_getElem? hj)

lemma size_le_self (n : ℕ) : Nat.size n ≤ n := Nat.size_le.2 Nat.lt_two_pow_self

end MinDegST.Driver
end

section
/-! Edge lists of naturals as forests of `Fin n`. -/

set_option autoImplicit false

open Classical

namespace MinDegST.Driver

open MinDegST.AddOne SimpleGraph Function

variable {n : ℕ}

def valPairs (l : List (Fin n × Fin n)) : List (ℕ × ℕ) := l.map fun p => (p.1.val, p.2.val)

lemma valPairs_length (l : List (Fin n × Fin n)) : (valPairs l).length = l.length :=
  List.length_map _

lemma valPairs_lt (l : List (Fin n × Fin n)) : ∀ e ∈ valPairs l, e.1 < n ∧ e.2 < n := by
  intro e he
  obtain ⟨p, _, rfl⟩ := List.mem_map.1 he
  exact ⟨p.1.isLt, p.2.isLt⟩

lemma pairs_cast (l : List (Fin n × Fin n)) :
    encPairs l = (pairs (valPairs l)).map (fun a : ℕ => (a : ℤ)) := by
  unfold pairs valPairs encPairs
  rw [List.flatMap_map, List.map_flatMap]
  exact List.flatMap_congr (fun p _ => rfl)

lemma mem_valPairs {l : List (Fin n × Fin n)} {a b : Fin n} :
    (a.val, b.val) ∈ valPairs l ↔ (a, b) ∈ l := by
  unfold valPairs
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨x, y⟩, h, e⟩
    simp only [Prod.mk.injEq] at e
    rwa [← Fin.ext e.1, ← Fin.ext e.2]
  · intro h; exact ⟨_, h, rfl⟩

lemma exists_lift (p : List (ℕ × ℕ)) (h : ∀ e ∈ p, e.1 < n ∧ e.2 < n) :
    ∃ fs : List (Fin n × Fin n), valPairs fs = p := by
  induction p with
  | nil => exact ⟨[], rfl⟩
  | cons e p ih =>
    obtain ⟨fs, hfs⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have := h e List.mem_cons_self
    refine ⟨(⟨e.1, this.1⟩, ⟨e.2, this.2⟩) :: fs, ?_⟩
    unfold valPairs at hfs ⊢
    rw [List.map_cons, hfs]

/-- The graph of an edge list. -/
def gr (n : ℕ) (p : List (ℕ × ℕ)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun a b => (a.val, b.val) ∈ p

lemma gr_adj {p : List (ℕ × ℕ)} {a b : Fin n} :
    (gr n p).Adj a b ↔ a ≠ b ∧ ((a.val, b.val) ∈ p ∨ (b.val, a.val) ∈ p) :=
  fromRel_adj _ _ _

lemma conn_reach {p : List (ℕ × ℕ)} (h : ∀ e ∈ p, e.1 < n ∧ e.2 < n) (u v : Fin n) :
    Conn p u.val v.val ↔ (gr n p).Reachable u v := by
  constructor
  · intro hc
    have key : ∀ x y, Conn p x y →
        x = y ∨ ∃ (hx : x < n) (hy : y < n), (gr n p).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
      intro x y hxy
      unfold Conn at hxy
      induction hxy with
      | rel x y hm =>
        have := h _ hm
        by_cases e : x = y
        · exact Or.inl e
        refine Or.inr ⟨this.1, this.2, Adj.reachable ?_⟩
        exact gr_adj.2 ⟨fun c => e (congrArg Fin.val c), Or.inl hm⟩
      | refl => exact Or.inl rfl
      | symm x y _ ih =>
        rcases ih with e | ⟨hx, hy, r⟩
        · exact Or.inl e.symm
        · exact Or.inr ⟨hy, hx, r.symm⟩
      | trans x y z _ _ ih ih' =>
        rcases ih with e | ⟨hx, hy, r⟩
        · subst e; exact ih'
        rcases ih' with e | ⟨_, hz, r'⟩
        · subst e; exact Or.inr ⟨hx, hy, r⟩
        exact Or.inr ⟨hx, hz, r.trans r'⟩
    rcases key _ _ hc with e | ⟨_, _, r⟩
    · rw [Fin.ext e]
    · exact r
  · rintro ⟨w⟩
    induction w with
    | nil => exact conn_refl _ _
    | cons hadj _ ih =>
      refine conn_trans ?_ ih
      rcases (gr_adj.1 hadj).2 with m | m
      · exact conn_mem m
      · exact conn_symm (conn_mem m)

lemma gr_snoc (p : List (ℕ × ℕ)) (a b : Fin n) :
    gr n (p ++ [(a.val, b.val)]) = gr n p ⊔ edge a b := by
  ext x y
  simp only [sup_adj, gr_adj, edge_adj, List.mem_append, List.mem_singleton, Prod.mk.injEq,
    Fin.val_inj]
  tauto

lemma gr_nil : gr n [] = ⊥ := by
  ext x y
  simp [gr_adj]

/-- Facts about a forest list. -/
lemma forest_facts (p : List (ℕ × ℕ)) (h : ∀ e ∈ p, e.1 < n ∧ e.2 < n) (hf : ForestL p) :
    (gr n p).IsAcyclic ∧
    (∃ pa sz rep : ℕ → ℕ, UF n p pa sz rep ∧ ((Finset.range n).image rep).card + p.length = n) ∧
    (∀ v : Fin n, deg (gr n p) v = degL p v.val) ∧
    ∀ fs : List (Fin n × Fin n), valPairs fs = p → IsEdgeListOf (gr n p) fs := by
  induction p using List.reverseRecOn with
  | nil =>
    refine ⟨by rw [gr_nil]; exact isAcyclic_bot, ⟨_, _, _, uf_nil n, by simp⟩, fun v => ?_,
      fun fs hfs => ?_⟩
    · rw [degL_nil]
      unfold deg
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w _
      rw [gr_nil]; simp
    · have : fs = [] := by
        cases fs with
        | nil => rfl
        | cons a t => simp [valPairs] at hfs
      subst this
      refine ⟨by simp, by simp, fun e he => ?_⟩
      rw [gr_nil] at he; simp at he
  | append_singleton p e ih =>
    obtain ⟨x, y⟩ := e
    have h' : ∀ e ∈ p, e.1 < n ∧ e.2 < n := fun e he => h e (List.mem_append_left _ he)
    have hxy := h (x, y) (by simp)
    obtain ⟨hf1, hf2⟩ := forestL_snoc.1 hf
    obtain ⟨hac, ⟨pa, sz, rep, U, hcard⟩, hdeg, hel⟩ := ih h' hf1
    obtain ⟨a, rfl⟩ : ∃ a : Fin n, a.val = x := ⟨⟨x, hxy.1⟩, rfl⟩
    obtain ⟨b, rfl⟩ : ∃ b : Fin n, b.val = y := ⟨⟨y, hxy.2⟩, rfl⟩
    have hnr : ¬ (gr n p).Reachable a b := fun r => hf2 ((conn_reach h' a b).2 r)
    have hab : a ≠ b := fun e => hnr (by rw [e])
    have hnadj : ¬ (gr n p).Adj a b := fun c => hnr c.reachable
    have hrep : rep a.val ≠ rep b.val := fun c => hf2 ((U.conn _ a.isLt _ b.isLt).1 c)
    refine ⟨by rw [gr_snoc]; exact hac.sup_edge_of_not_reachable hnr, ?_, fun v => ?_,
      fun fs hfs => ?_⟩
    · have key : ∀ X Y : ℕ, (X = rep a.val ∧ Y = rep b.val ∨ X = rep b.val ∧ Y = rep a.val) →
          sz X ≤ sz Y → ∃ pa' sz' rep' : ℕ → ℕ, UF n (p ++ [(a.val, b.val)]) pa' sz' rep' ∧
            ((Finset.range n).image rep').card + (p ++ [(a.val, b.val)]).length = n := by
        intro X Y hXY hs
        refine ⟨_, _, _, uf_union U a.isLt b.isLt hrep hXY hs, ?_⟩
        have hX : X ∈ (Finset.range n).image rep := by
          rcases hXY with ⟨e, _⟩ | ⟨e, _⟩
          · exact Finset.mem_image.2 ⟨_, Finset.mem_range.2 a.isLt, e.symm⟩
          · exact Finset.mem_image.2 ⟨_, Finset.mem_range.2 b.isLt, e.symm⟩
        have hY : Y ∈ (Finset.range n).image rep := by
          rcases hXY with ⟨_, e⟩ | ⟨_, e⟩
          · exact Finset.mem_image.2 ⟨_, Finset.mem_range.2 b.isLt, e.symm⟩
          · exact Finset.mem_image.2 ⟨_, Finset.mem_range.2 a.isLt, e.symm⟩
        have hne : X ≠ Y := by
          rcases hXY with ⟨e, f⟩ | ⟨e, f⟩
          · rw [e, f]; exact hrep
          · rw [e, f]; exact hrep.symm
        have : (Finset.range n).image (fun v => if rep v = X then Y else rep v)
            = ((Finset.range n).image rep).erase X := by
          ext r
          simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_range]
          constructor
          · rintro ⟨v, hv, rfl⟩
            split_ifs with c
            · refine ⟨hne.symm, ?_⟩
              simpa using hY
            · exact ⟨c, v, hv, rfl⟩
          · rintro ⟨hr, v, hv, rfl⟩
            exact ⟨v, hv, by rw [if_neg hr]⟩
        rw [this, Finset.card_erase_of_mem hX, List.length_append, List.length_singleton]
        have := Finset.card_pos.2 ⟨X, hX⟩
        omega
      rcases le_total (sz (rep a.val)) (sz (rep b.val)) with c | c
      · exact key _ _ (Or.inl ⟨rfl, rfl⟩) c
      · exact key _ _ (Or.inr ⟨rfl, rfl⟩) c
    · rw [degL_snoc, ← hdeg v]
      unfold deg
      have e : (Finset.univ.filter fun w => (gr n (p ++ [(a.val, b.val)])).Adj v w)
          = (Finset.univ.filter fun w => (gr n p).Adj v w) ∪
            ((if a.val = v.val then {b} else ∅) ∪ (if b.val = v.val then {a} else ∅)) := by
        ext w
        rw [gr_snoc]
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, sup_adj,
          edge_adj, Fin.val_inj]
        refine or_congr Iff.rfl ?_
        split_ifs with c1 c2 c2
        all_goals simp only [Finset.mem_singleton, Finset.notMem_empty, or_false, false_or]
        · exact absurd (c1.trans c2.symm) hab
        · subst c1
          constructor
          · rintro ⟨⟨_, h⟩ | ⟨h, _⟩, _⟩
            exacts [h, absurd h.symm c2]
          · intro h; exact ⟨Or.inl ⟨rfl, h⟩, fun c => hab (c.trans h)⟩
        · subst c2
          constructor
          · rintro ⟨⟨h, _⟩ | ⟨_, h⟩, _⟩
            exacts [absurd h.symm c1, h]
          · intro h; exact ⟨Or.inr ⟨rfl, h⟩, fun c => hab (c.trans h).symm⟩
        · refine iff_of_false ?_ id
          rintro ⟨⟨h, _⟩ | ⟨h, _⟩, _⟩
          exacts [c1 h.symm, c2 h.symm]
      rw [e, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
      · split_ifs <;> simp
      · split_ifs with c1 c2 <;> simp [hab.symm]
      · rw [Finset.disjoint_left]
        intro w hw hw'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        rw [Finset.mem_union] at hw'
        rcases hw' with hw' | hw'
        · split_ifs at hw' with c
          · rw [Finset.mem_singleton] at hw'
            subst hw'
            exact hnadj (Fin.ext c.symm ▸ hw)
          · simp at hw'
        · split_ifs at hw' with c
          · rw [Finset.mem_singleton] at hw'
            subst hw'
            exact hnadj (Fin.ext c.symm ▸ hw).symm
          · simp at hw'
    · obtain ⟨f0, l, rfl⟩ : ∃ f0 l, fs = f0 ++ [l] := by
        rcases List.eq_nil_or_concat fs with rfl | ⟨f0, l, rfl⟩
        · simp [valPairs] at hfs
        · exact ⟨f0, l, by simp⟩
      unfold valPairs at hfs
      rw [List.map_append] at hfs
      obtain ⟨e1, e2⟩ := List.append_inj' hfs rfl
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, Prod.mk.injEq] at e2
      have el : l = (a, b) := Prod.ext (Fin.ext e2.1) (Fin.ext e2.2)
      subst el
      have I := hel f0 e1
      have hmono : gr n p ≤ gr n (p ++ [(a.val, b.val)]) := by rw [gr_snoc]; exact le_sup_left
      have hnew : (gr n (p ++ [(a.val, b.val)])).Adj a b := by
        rw [gr_snoc, sup_adj, edge_adj]
        exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hab⟩
      refine ⟨fun q hq => ?_, ?_, fun e he => ?_⟩
      · rcases List.mem_append.1 hq with hq | hq
        · exact hmono (I.1 q hq)
        · rw [List.mem_singleton.1 hq]; exact hnew
      · rw [List.map_append, List.nodup_append]
        refine ⟨I.2.1, by simp, fun s hs t ht => ?_⟩
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at ht
        subst ht
        rintro rfl
        obtain ⟨q, hq, e⟩ := List.mem_map.1 hs
        have := I.1 q hq
        rw [← mem_edgeSet, e] at this
        exact hnadj this
      · rw [gr_snoc, edgeSet_sup] at he
        rw [List.map_append, List.mem_append]
        rcases he with he | he
        · exact Or.inl (I.2.2 e he)
        · refine Or.inr ?_
          rw [edgeSet_edge_of_ne hab] at he
          simpa using he

lemma numComponents_gr {p : List (ℕ × ℕ)} (h : ∀ e ∈ p, e.1 < n ∧ e.2 < n) (hf : ForestL p) :
    numComponents (gr n p) + p.length = n := by
  obtain ⟨_, ⟨pa, sz, rep, U, hcard⟩, _, _⟩ := forest_facts p h hf
  have same : ∀ u v : Fin n, rep u.val = rep v.val ↔ (gr n p).Reachable u v := fun u v =>
    (U.conn _ u.isLt _ v.isLt).trans (conn_reach h u v)
  have : numComponents (gr n p) = ((Finset.range n).image rep).card := by
    unfold numComponents
    rw [← Nat.card_eq_finsetCard]
    let f : (gr n p).ConnectedComponent → (Finset.range n).image rep :=
      Quot.lift (fun v => ⟨rep v.val, Finset.mem_image.2 ⟨_, Finset.mem_range.2 v.isLt, rfl⟩⟩)
        (fun u v r => Subtype.ext ((same u v).2 r))
    refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
    · intro c d
      refine Quot.induction_on₂ c d (fun u v e => ?_)
      exact Quot.sound ((same u v).1 (congrArg Subtype.val e))
    · rintro ⟨r, hr⟩
      obtain ⟨v, hv, e⟩ := Finset.mem_image.1 hr
      exact ⟨Quot.mk _ ⟨v, Finset.mem_range.1 hv⟩, Subtype.ext e⟩
  omega

lemma forest_length {p : List (ℕ × ℕ)} (h : ∀ e ∈ p, e.1 < n ∧ e.2 < n) (hf : ForestL p)
    (hn : 0 < n) : p.length + 1 ≤ n := by
  have := numComponents_gr h hf
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : 0 < numComponents (gr n p) := by
    unfold numComponents
    exact Nat.card_pos
  omega

/-! ## Edge lists of forests -/

lemma gr_eq {H : SimpleGraph (Fin n)} {l : List (Fin n × Fin n)} (h : IsEdgeListOf H l) :
    gr n (valPairs l) = H := by
  ext a b
  rw [gr_adj, mem_valPairs, mem_valPairs]
  constructor
  · rintro ⟨_, m | m⟩
    exacts [h.1 _ m, (h.1 _ m).symm]
  · intro hab
    refine ⟨hab.ne, ?_⟩
    obtain ⟨q, hq, e⟩ := List.mem_map.1 (h.2.2 s(a, b) hab)
    rcases Sym2.eq_iff.1 e with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · left; rw [← e1, ← e2]; exact hq
    · right; rw [← e1, ← e2]; exact hq

lemma forestL_of_acyclic {H : SimpleGraph (Fin n)} {l : List (Fin n × Fin n)}
    (h : IsEdgeListOf H l) (hac : H.IsAcyclic) : ForestL (valPairs l) := by
  intro p e s hsplit hc
  unfold valPairs at hsplit
  obtain ⟨l1, l2, rfl, h1, h2⟩ := List.map_eq_append_iff.1 hsplit
  obtain ⟨x, l3, rfl, hx, _⟩ := List.map_eq_cons_iff.1 h2
  subst hx
  have hadj : H.Adj x.1 x.2 := h.1 x (by simp)
  have hp : ∀ q ∈ p, q.1 < n ∧ q.2 < n := by
    rw [← h1]; exact valPairs_lt l1
  have hr := (conn_reach hp x.1 x.2).1 hc
  have hnd := h.2.1
  rw [List.map_append, List.map_cons, List.nodup_append] at hnd
  have hle : gr n p ≤ H.deleteEdges {s(x.1, x.2)} := by
    intro a b hab
    rw [← h1] at hab
    change (gr n (valPairs l1)).Adj a b at hab
    rw [gr_adj, mem_valPairs, mem_valPairs] at hab
    rw [deleteEdges_adj, Set.mem_singleton_iff]
    have key : ∀ q ∈ l1, s(q.1, q.2) ≠ s(x.1, x.2) := fun q hq c =>
      hnd.2.2 _ (List.mem_map.2 ⟨q, hq, rfl⟩) _ List.mem_cons_self c
    rcases hab.2 with m | m
    · exact ⟨h.1 _ (List.mem_append_left _ m), key _ m⟩
    · exact ⟨(h.1 _ (List.mem_append_left _ m)).symm, Sym2.eq_swap.trans_ne (key _ m)⟩
  have hb := (isAcyclic_iff_forall_adj_isBridge.1 hac) hadj
  rw [isBridge_iff] at hb
  exact hb (hr.mono hle)

lemma numComponents_list {H : SimpleGraph (Fin n)} {l : List (Fin n × Fin n)}
    (h : IsEdgeListOf H l) (hac : H.IsAcyclic) : numComponents H + l.length = n := by
  have := numComponents_gr (valPairs_lt l) (forestL_of_acyclic h hac)
  rwa [gr_eq h, valPairs_length] at this

lemma good_of_graph {G H : SimpleGraph (Fin n)} {es l : List (Fin n × Fin n)} {k : ℕ}
    (hes : IsEdgeListOf G es) (hl : IsEdgeListOf H l) (hF : IsForestOf G H) (hfe : Feasible k H) :
    Good n (valPairs es) k (valPairs l) := by
  have hforest := forestL_of_acyclic hl hF.2
  refine ⟨fun e he => ?_, hforest, fun v => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 he
    refine ⟨q.1.isLt, q.2.isLt, ?_⟩
    have := hF.1 (hl.1 q hq)
    rw [← gr_eq hes, gr_adj] at this
    exact this.2
  · by_cases hv : v < n
    · have := (forest_facts _ (valPairs_lt l) hforest).2.2.1 ⟨v, hv⟩
      rw [gr_eq hl] at this
      have hf := hfe ⟨v, hv⟩
      simp only at this
      omega
    · have z : degL (valPairs l) v = 0 := by
        unfold degL
        rw [List.countP_eq_zero.2, List.countP_eq_zero.2]
        · intro e he
          have := (valPairs_lt l e he).2
          simp only [beq_iff_eq]; omega
        · intro e he
          have := (valPairs_lt l e he).1
          simp only [beq_iff_eq]; omega
      omega

lemma graph_of_good {G : SimpleGraph (Fin n)} {es : List (Fin n × Fin n)} {k : ℕ}
    {p : List (ℕ × ℕ)} (hes : IsEdgeListOf G es) (h : Good n (valPairs es) k p) :
    ∃ (H : SimpleGraph (Fin n)) (l : List (Fin n × Fin n)), valPairs l = p ∧ IsEdgeListOf H l ∧
      IsForestOf G H ∧ Feasible k H ∧ numComponents H + p.length = n := by
  have hlt : ∀ e ∈ p, e.1 < n ∧ e.2 < n := fun e he => ⟨(h.edge e he).1, (h.edge e he).2.1⟩
  obtain ⟨hac, _, hdeg, hel⟩ := forest_facts p hlt h.forest
  obtain ⟨l, hl⟩ := exists_lift p hlt
  refine ⟨gr n p, l, hl, hel l hl, ⟨fun a b hab => ?_, hac⟩, fun v => ?_,
    numComponents_gr hlt h.forest⟩
  · rw [← gr_eq hes, gr_adj]
    rw [gr_adj] at hab
    refine ⟨hab.1, ?_⟩
    rcases hab.2 with m | m
    · exact (h.edge _ m).2.2
    · exact Or.symm (h.edge _ m).2.2
  · rw [hdeg]; exact h.deg _

end MinDegST.Driver
end

section
/-! Theorem 1.1 from `theorem_13_1_total` and `lemma_13_2`. -/

set_option autoImplicit false

open Classical

namespace MinDegST.Driver

open MinDegST.AddOne SimpleGraph CongruencyTU MinDegST.Sim Function

/-! ## Calls of a mission program -/

lemma word_lt {x w scale : ℕ} (h : Nat.size x ≤ w * (1 + Nat.log2 (2 + scale))) :
    x ≤ (2 * (scale + 2)) ^ w := by
  have h1 : x < 2 ^ (w * (1 + Nat.log2 (2 + scale))) := Nat.size_le.1 h
  have h2 : 2 ^ (1 + Nat.log2 (2 + scale)) ≤ 2 * (scale + 2) := by
    rw [pow_add, pow_one]
    refine Nat.mul_le_mul_left _ ?_
    rw [Nat.add_comm scale 2]
    exact Nat.log2_self_le (by omega)
  rw [Nat.mul_comm w, pow_mul] at h1
  exact le_of_lt (lt_of_lt_of_le h1 (Nat.pow_le_pow_left h2 _))

lemma inp_cast {n k : ℕ} (es fs : List (Fin n × Fin n)) :
    encForestInput n es k fs
      = (inp n (valPairs es) k (valPairs fs)).map (fun a : ℕ => (a : ℤ)) := by
  unfold encForestInput encGraph inp
  rw [pairs_cast es, pairs_cast fs]
  simp [valPairs_length]

lemma init_memOf (I : List ℕ) :
    (initState (I.map fun a : ℕ => (a : ℤ))).reg = memOf I := by
  funext j
  unfold initState memOf
  simp only [List.length_map]
  split_ifs
  · rfl
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases I[j - 1]? <;> rfl

lemma start_eq (I : List ℕ) :
    start (I.map fun a : ℕ => (a : ℤ)) = (⟨0, memOf I⟩ : St) := by
  unfold start
  rw [init_memOf]

/-- A halting step of a program with a guarantee, as a halting step of its emulation. -/
lemma halts_of {P : CongruencyTU.Program} (hP : Deterministic P) {I : List ℕ} {V t : ℕ}
    (hbd : ∀ u j, ((runD P (I.map fun a : ℕ => (a : ℤ)) u).reg j).natAbs ≤ V)
    (h : isHalted P (runD P (I.map fun a : ℕ => (a : ℤ)) t) = true) :
    Halts (P.map toOp) V ⟨0, memOf I⟩ t ∧
      ((stepOp (P.map toOp))^[t] ⟨0, memOf I⟩).mem
        = (runD P (I.map fun a : ℕ => (a : ℤ)) t).reg := by
  have e : ∀ u, (stepOp (P.map toOp))^[u] ⟨0, memOf I⟩ =
      ⟨(runD P (I.map fun a : ℕ => (a : ℤ)) u).pc, (runD P (I.map fun a : ℕ => (a : ℤ)) u).reg⟩ :=
    fun u => by rw [← start_eq]; exact iterate_eq hP u
  refine ⟨⟨?_, fun u _ => ?_⟩, by rw [e]⟩
  · rw [e, isHalt_iff hP]; exact h
  · rw [e]; exact hbd u

lemma shows_of {s : State} {l : List (ℕ × ℕ)}
    (h : outputOf s = (pairs l).map fun a : ℕ => (a : ℤ)) (hl : 1 ≤ l.length) :
    Shows s.reg l := by
  have hlen := congrArg List.length h
  simp only [outputOf, readBlock, List.length_map, List.length_range, pairs_length] at hlen
  refine ⟨by omega, fun j hj => ?_⟩
  have hj' : j < (outputOf s).length := by
    rw [h, List.length_map, pairs_length]; exact hj
  have h1 : (outputOf s)[j] = s.reg (j + 1) := by
    simp only [outputOf, readBlock, List.getElem_map, List.getElem_range]
    congr 1; omega
  have h2 : (outputOf s)[j] = ((pairs l).getD j 0 : ℕ) := by
    simp only [h, List.getElem_map]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [pairs_length]; exact hj),
      Option.getD_some]
  rw [← h1, h2]

/-! ## Graphs -/

lemma vertices_le_edges {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected)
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

lemma deg_le_pred {n : ℕ} (H : SimpleGraph (Fin n)) (v : Fin n) : deg H v ≤ n - 1 := by
  unfold deg
  have : (Finset.univ.filter fun w => H.Adj v w) ⊆ Finset.univ.erase v := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact Finset.mem_erase.2 ⟨hw.ne', Finset.mem_univ _⟩
  refine le_trans (Finset.card_le_card this) ?_
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

lemma has_top {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected) :
    HasSpanningTreeLE G (n - 1) := by
  obtain ⟨T, hle, hT⟩ := hG.exists_isTree_le
  exact ⟨T, ⟨hle, hT⟩, deg_le_pred T⟩

lemma has_mono {n : ℕ} {G : SimpleGraph (Fin n)} (a b : ℕ) (h : HasSpanningTreeLE G a)
    (hab : a ≤ b) : HasSpanningTreeLE G b := by
  obtain ⟨T, hT, hd⟩ := h
  exact ⟨T, hT, fun v => le_trans (hd v) hab⟩

/-! ## Words -/

lemma size_word {v M d scale : ℕ} (h : v ≤ M * (scale + 2) ^ d) :
    Nat.size v ≤ (Nat.size M + d) * (1 + Nat.log2 (2 + scale)) := by
  have h1 : scale + 2 < 2 ^ (Nat.log2 (2 + scale) + 1) := by
    rw [Nat.add_comm scale 2, Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by norm_num) _
  have h2 : M < 2 ^ Nat.size M := Nat.lt_size_self M
  have h3 : v < 2 ^ (Nat.size M + (Nat.log2 (2 + scale) + 1) * d) := by
    rw [pow_add, pow_mul]
    calc v ≤ M * (scale + 2) ^ d := h
      _ ≤ M * (2 ^ (Nat.log2 (2 + scale) + 1)) ^ d :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1.le _)
      _ < 2 ^ Nat.size M * (2 ^ (Nat.log2 (2 + scale) + 1)) ^ d :=
        Nat.mul_lt_mul_of_pos_right h2 (Nat.pow_pos (Nat.pow_pos (by norm_num)))
  refine le_trans (Nat.size_le.mpr h3) ?_
  have : (Nat.size M + d) * (1 + Nat.log2 (2 + scale)) =
      Nat.size M + (Nat.log2 (2 + scale) + 1) * d + Nat.size M * Nat.log2 (2 + scale) := by ring
  omega

lemma mono_term {c M s e d : ℕ} (hs : 1 ≤ s) (hed : e ≤ d) (h : c ≤ M) :
    c * s ^ e ≤ M * s ^ d :=
  Nat.mul_le_mul h (Nat.pow_le_pow_right hs hed)

/-! ## The value bound of the driver -/

def deg0 (W c2 : ℕ) : ℕ := 2 * W + c2 + 4

def coef (W Z C K1 K2 : ℕ) : ℕ :=
  1000 + (2 * C + 4) * (2 ^ W + Z + 1) + (2 ^ W + Z) * (2 ^ W + Z) + 2 * (2 ^ W + Z) + 2 + C +
    2 * K1 + 2 * K2

def VoOf (q : Par) : ℕ :=
  q.BL + (q.Jmax + 2) * (q.V + 1) + q.V * q.V + 2 * q.V + 2 + (q.C * q.n * q.n + q.n * q.n + 100) +
    q.T1 + q.T2 + (q.B + 2 * q.m + 200) + 32 * (q.m + 2 * (2 + 2 * q.m)) + 100

lemma VoOf_le {n W Z C K1 K2 c2 B1 : ℕ} {E : List (ℕ × ℕ)} {P1 P2 : List Op}
    (hn : n ≤ E.length + 1) :
    VoOf (parOf n E (160 * E.length + 160) W Z C K1 K2 c2 B1 P1 P2)
      ≤ (10 * coef W Z C K1 K2) * (n + E.length + 2) ^ deg0 W c2 := by
  obtain ⟨q, hq⟩ : ∃ q, q = parOf n E (160 * E.length + 160) W Z C K1 K2 c2 B1 P1 P2 := ⟨_, rfl⟩
  rw [← hq]
  have qn : q.n = n := by rw [hq]; rfl
  have qm : q.m = E.length := by rw [Par.m, hq]; rfl
  have qB : q.B = 160 * E.length + 160 := by rw [hq]; rfl
  have qC : q.C = C := by rw [hq]; rfl
  have qV : q.V = (2 * (n + E.length + 2)) ^ W + Z := by rw [hq]; rfl
  have qT1 : q.T1 = K1 * (E.length * n + 1) := by rw [hq]; rfl
  have qT2 : q.T2 = K2 * (E.length * Nat.size (n + 2) ^ c2 + 1) := by rw [hq]; rfl
  have qJ : q.Jmax = (n + 3) * ((C + 1) * (Nat.sqrt n + 1)) := by
    unfold Par.Jmax Par.J1
    rw [qn, qC]
  obtain ⟨s, hs⟩ : ∃ s, s = n + E.length + 2 := ⟨_, rfl⟩
  rw [← hs]
  have hs2 : 2 ≤ s := by omega
  have hs1 : 1 ≤ s := by omega
  obtain ⟨M, hM⟩ : ∃ M, M = coef W Z C K1 K2 := ⟨_, rfl⟩
  rw [← hM]
  obtain ⟨d, hd⟩ : ∃ d, d = deg0 W c2 := ⟨_, rfl⟩
  rw [← hd]
  unfold deg0 at hd
  unfold coef at hM
  obtain ⟨A, hA⟩ : ∃ A, A = 2 ^ W + Z := ⟨_, rfl⟩
  rw [← hA] at hM
  -- linear and quadratic terms
  have sq : s ^ 2 = s * s := pow_two s
  have s_sq : s ≤ s * s := Nat.le_mul_self s
  have nn : n * n ≤ s * s := Nat.mul_le_mul (by omega) (by omega)
  have mn : E.length * n ≤ s * s := Nat.mul_le_mul (by omega) (by omega)
  have s1 : 1 ≤ s * s := by omega
  -- V
  have hV : q.V ≤ A * s ^ W := by
    rw [qV, hA, ← hs, Nat.mul_pow, Nat.add_mul]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))) _
  have hV1 : q.V + 1 ≤ (A + 1) * s ^ W := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add hV (Nat.one_le_pow _ _ hs1)
  have hJ : q.Jmax + 2 ≤ (2 * C + 4) * s ^ 2 := by
    rw [qJ, sq]
    have h1 : Nat.sqrt n + 1 ≤ s := by
      have := Nat.sqrt_le_self n; omega
    have h2 : n + 3 ≤ 2 * s := by omega
    have h3 : (n + 3) * ((C + 1) * (Nat.sqrt n + 1)) ≤ (2 * s) * ((C + 1) * s) :=
      Nat.mul_le_mul h2 (Nat.mul_le_mul_left _ h1)
    have e : (2 * s) * ((C + 1) * s) + 2 * (s * s) = (2 * C + 4) * (s * s) := by ring
    omega
  have t1 : (q.Jmax + 2) * (q.V + 1) ≤ ((2 * C + 4) * (A + 1)) * s ^ d := by
    refine le_trans (Nat.mul_le_mul hJ hV1) ?_
    have e : (2 * C + 4) * s ^ 2 * ((A + 1) * s ^ W) = ((2 * C + 4) * (A + 1)) * s ^ (2 + W) := by
      rw [pow_add]; ring
    rw [e]
    exact mono_term hs1 (by omega) le_rfl
  have t2 : q.V * q.V ≤ (A * A) * s ^ d := by
    refine le_trans (Nat.mul_le_mul hV hV) ?_
    have e : A * s ^ W * (A * s ^ W) = (A * A) * s ^ (W + W) := by rw [pow_add]; ring
    rw [e]
    exact mono_term hs1 (by omega) le_rfl
  have t3 : 2 * q.V ≤ (2 * A) * s ^ d := by
    refine le_trans (Nat.mul_le_mul_left 2 hV) ?_
    rw [← Nat.mul_assoc]
    exact mono_term hs1 (by omega) le_rfl
  have s2d : s ^ 2 ≤ s ^ d := Nat.pow_le_pow_right hs1 (by omega)
  have t4 : q.C * q.n * q.n ≤ C * s ^ d := by
    rw [qC, qn, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (le_trans nn (sq ▸ s2d))
  have t5 : q.T1 ≤ (2 * K1) * s ^ d := by
    rw [qT1]
    have h1 : E.length * n + 1 ≤ 2 * (s * s) := by omega
    refine le_trans (Nat.mul_le_mul_left _ h1) ?_
    have e : K1 * (2 * (s * s)) = (2 * K1) * s ^ 2 := by rw [sq]; ring
    rw [e]
    exact Nat.mul_le_mul_left _ s2d
  have t6 : q.T2 ≤ (2 * K2) * s ^ d := by
    rw [qT2]
    have hsz : Nat.size (n + 2) ≤ s := by
      have h1 : Nat.size (n + 2) ≤ n + 2 := size_le_self _
      by_cases h : E.length = 0
      · have : n ≤ 1 := by omega
        have : Nat.size (n + 2) ≤ 2 := Nat.size_le.2 (by omega)
        omega
      · omega
    have h1 : E.length * Nat.size (n + 2) ^ c2 + 1 ≤ 2 * s ^ (c2 + 1) := by
      have h2 : E.length * Nat.size (n + 2) ^ c2 ≤ s * s ^ c2 :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hsz _)
      rw [← pow_succ'] at h2
      have := Nat.one_le_pow (c2 + 1) s hs1
      omega
    refine le_trans (Nat.mul_le_mul_left _ h1) ?_
    have e : K2 * (2 * s ^ (c2 + 1)) = (2 * K2) * s ^ (c2 + 1) := by ring
    rw [e]
    exact mono_term hs1 (by omega) le_rfl
  have small : q.BL + (q.n * q.n + 100) + (q.B + 2 * q.m + 200)
      + 32 * (q.m + 2 * (2 + 2 * q.m)) + 100 + 2 ≤ 900 * s ^ d := by
    have L := lay q
    rw [qn, qm, qB] at L
    have h1 : q.BL + (n * n + 100) + (160 * E.length + 160 + 2 * E.length + 200)
        + 32 * (E.length + 2 * (2 + 2 * E.length)) + 100 + 2 ≤ 900 * (s * s) := by omega
    rw [qn, qm, qB]
    exact le_trans h1 (Nat.mul_le_mul_left _ (sq ▸ s2d))
  have one : 1 ≤ s ^ d := Nat.one_le_pow _ _ hs1
  have total : VoOf q ≤ M * s ^ d := by
    have e : M * s ^ d = 1000 * s ^ d + ((2 * C + 4) * (A + 1)) * s ^ d + (A * A) * s ^ d
        + (2 * A) * s ^ d + 2 * s ^ d + C * s ^ d + (2 * K1) * s ^ d + (2 * K2) * s ^ d := by
      rw [hM]; ring
    unfold VoOf
    omega
  exact le_trans total (Nat.mul_le_mul_right _ (by omega))

/-! ## The final time bound -/

lemma size_le_rpow (η : ℝ) (hη : 0 < η) :
    ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, 2 ≤ n → (Nat.size (n + 2) : ℝ) ≤ M * (n : ℝ) ^ η := by
  have hl : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(2 : ℝ) ^ η / (η * Real.log 2) + 2, by positivity, fun n hn => ?_⟩
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ η := Real.one_le_rpow (by linarith) hη.le
  have h2 : (Nat.size (n + 2) : ℝ) ≤ Real.logb 2 ((n : ℝ) + 2) + 1 := by
    have hs : 0 < Nat.size (n + 2) := Nat.size_pos.2 (by omega)
    have hp : 2 ^ (Nat.size (n + 2) - 1) ≤ n + 2 := Nat.lt_size.1 (by omega)
    have : ((Nat.size (n + 2) - 1 : ℕ) : ℝ) ≤ Real.logb 2 ((n : ℝ) + 2) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast]
      have : ((2 ^ (Nat.size (n + 2) - 1) : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast hp
      push_cast at this
      linarith
    rw [Nat.cast_sub (by omega)] at this
    push_cast at this
    linarith
  have h3 : Real.logb 2 ((n : ℝ) + 2) ≤ (2 : ℝ) ^ η / (η * Real.log 2) * (n : ℝ) ^ η := by
    unfold Real.logb
    have h4 : Real.log ((n : ℝ) + 2) ≤ ((n : ℝ) + 2) ^ η / η :=
      Real.log_le_rpow_div (by positivity) hη
    have h5 : ((n : ℝ) + 2) ^ η ≤ (2 : ℝ) ^ η * (n : ℝ) ^ η := by
      rw [← Real.mul_rpow (by norm_num) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (by linarith) hη.le
    rw [div_le_iff₀ hl]
    have e : (2 : ℝ) ^ η / (η * Real.log 2) * (n : ℝ) ^ η * Real.log 2
        = (2 : ℝ) ^ η * (n : ℝ) ^ η / η := by
      field_simp
    rw [e]
    exact le_trans h4 (div_le_div_of_nonneg_right h5 hη.le)
  nlinarith

set_option maxHeartbeats 2000000 in
/-- The arithmetic of the total cost. -/
lemma total_cost (q : Par) (W c2 : ℕ) (hn : 2 ≤ q.n) (hm : q.n ≤ q.m + 1) {K2 C : ℕ}
    (hC : q.C = C) (hK2 : 1 ≤ K2) (hT2 : q.T2 = K2 * (q.m * Nat.size (q.n + 2) ^ c2 + 1))
    {β : ℝ} (hβ : 1 ≤ β) {Kε : ℝ} (hKε : 0 ≤ Kε) (hB1 : (q.B1 : ℝ) ≤ Kε * q.m * β + Kε) :
    ((6 * (2 + 2 * q.m) + 300 + mainCost q W c2 + (6 * (2 * (q.n - 1)) + 120) : ℕ) : ℝ) ≤
      (100000 * (C + 3) * (700 + (4 * q.P1.length + 48) * (2 * Kε + 2) +
        (4 * q.P2.length + 48) * (4 * K2 + 1) + W + c2)) *
        ((Nat.sqrt q.n + 1 : ℕ) : ℝ) * q.m * (Nat.size (q.n + 2) : ℝ) ^ (c2 + 2) * β := by
  obtain ⟨L, hL⟩ : ∃ L, L = Nat.size (q.n + 2) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = Nat.sqrt q.n + 1 := ⟨_, rfl⟩
  rw [← hL, ← hS]
  rw [← hL] at hT2
  have hL1 : 1 ≤ L := by rw [hL]; exact Nat.size_pos.2 (by omega)
  have hS1 : 1 ≤ S := by omega
  have hm1 : 1 ≤ q.m := by omega
  have hnm : q.n ≤ 2 * q.m := by omega
  have hsize : Nat.size q.n ≤ L := by rw [hL]; exact Nat.size_le_size (by omega)
  -- real versions
  have rL : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have rS : (1 : ℝ) ≤ S := by exact_mod_cast hS1
  have rm : (1 : ℝ) ≤ q.m := by exact_mod_cast hm1
  have rn : (q.n : ℝ) ≤ 2 * q.m := by exact_mod_cast hnm
  have rn0 : (0 : ℝ) ≤ q.n := by positivity
  have rsz : (Nat.size q.n : ℝ) ≤ L := by exact_mod_cast hsize
  have rK2 : (1 : ℝ) ≤ K2 := by exact_mod_cast hK2
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = (q.m : ℝ) * (L : ℝ) ^ (c2 + 1) * β := ⟨_, rfl⟩
  have rLc : (1 : ℝ) ≤ (L : ℝ) ^ c2 := one_le_pow₀ rL
  have rLc1 : (L : ℝ) ≤ (L : ℝ) ^ (c2 + 1) := le_self_pow₀ rL (by omega)
  have ZmL : (q.m : ℝ) * L ≤ Z := by
    rw [hZ]
    calc (q.m : ℝ) * L ≤ q.m * (L : ℝ) ^ (c2 + 1) := by
          exact mul_le_mul_of_nonneg_left rLc1 (by positivity)
      _ ≤ q.m * (L : ℝ) ^ (c2 + 1) * β := le_mul_of_one_le_right (by positivity) hβ
  have Zm : (q.m : ℝ) ≤ Z := le_trans (le_mul_of_one_le_right (by positivity) rL) ZmL
  have ZL : (L : ℝ) ≤ Z := le_trans (le_mul_of_one_le_left (by positivity) rm) ZmL
  have Z1 : (1 : ℝ) ≤ Z := le_trans rm Zm
  have Zmβ : (q.m : ℝ) * β ≤ Z := by
    rw [hZ]
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ rL)
  -- the cost of one iteration
  have h1 : (q.m : ℝ) + q.n * ((Nat.size q.n : ℝ) + 2) ≤ 7 * Z := by
    have a : (q.n : ℝ) * ((Nat.size q.n : ℝ) + 2) ≤ (2 * q.m) * (3 * L) :=
      mul_le_mul rn (by linarith) (by positivity) (by positivity)
    nlinarith
  have h2 : (q.B1 : ℝ) + 1 ≤ (2 * Kε + 2) * Z := by
    have a : Kε * q.m * β ≤ Kε * Z := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left Zmβ hKε
    have b : Kε ≤ Kε * Z := le_mul_of_one_le_right hKε Z1
    nlinarith
  have h3 : (q.T2 : ℝ) + 1 ≤ (4 * K2 + 1) * Z := by
    have a : (q.m : ℝ) * (L : ℝ) ^ c2 ≤ Z := by
      rw [hZ]
      refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ rL (by omega : c2 ≤ c2 + 1))
        (by positivity)) (le_mul_of_one_le_right (by positivity) hβ)
    have b : (q.T2 : ℝ) = K2 * (q.m * (L : ℝ) ^ c2 + 1) := by rw [hT2]; push_cast; ring
    rw [b]
    have c : (K2 : ℝ) * (q.m * (L : ℝ) ^ c2 + 1) ≤ K2 * (2 * Z) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have d : (0 : ℝ) ≤ K2 * Z := by positivity
    nlinarith
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 700 + (4 * q.P1.length + 48) * (2 * Kε + 2) +
      (4 * q.P2.length + 48) * (4 * K2 + 1) + W + c2 := ⟨_, rfl⟩
  have hp1 : (0 : ℝ) ≤ (4 * q.P1.length + 48) * (2 * Kε + 2) := by positivity
  have hp2 : (0 : ℝ) ≤ (4 * q.P2.length + 48) * (4 * K2 + 1) := by positivity
  have hA700 : (700 : ℝ) ≤ A := by
    have : (0 : ℝ) ≤ (W : ℝ) + c2 := by positivity
    rw [hA]; linarith
  have hCit : (q.Cit : ℝ) + 2 ≤ 2 * A * Z := by
    have e : (q.Cit : ℝ) = 100 * ((q.m : ℝ) + q.n * ((Nat.size q.n : ℝ) + 2)) +
        (4 * q.P1.length + 48) * ((q.B1 : ℝ) + 1) +
        (4 * q.P2.length + 48) * ((q.T2 : ℝ) + 1) + 300 := by
      unfold Par.Cit; push_cast; ring
    have a := mul_le_mul_of_nonneg_left h2
      (show (0 : ℝ) ≤ 4 * q.P1.length + 48 by positivity)
    have b := mul_le_mul_of_nonneg_left h3
      (show (0 : ℝ) ≤ 4 * q.P2.length + 48 by positivity)
    have c : (700 + (4 * q.P1.length + 48) * (2 * Kε + 2) +
        (4 * q.P2.length + 48) * (4 * K2 + 1)) * Z ≤ A * Z := by
      refine mul_le_mul_of_nonneg_right ?_ (by linarith)
      have : (0 : ℝ) ≤ (W : ℝ) + c2 := by positivity
      rw [hA]; linarith
    rw [e]
    nlinarith
  have hAZ : 700 * Z ≤ A * Z := mul_le_mul_of_nonneg_right hA700 (by linarith)
  have hJ1 : (q.J1 : ℝ) = (C + 1) * S := by
    have : q.J1 = (C + 1) * S := by unfold Par.J1; rw [hC, hS]
    rw [this]; push_cast; ring
  have rC : (0 : ℝ) ≤ C := by positivity
  have hCtrial : (q.Ctrial : ℝ) ≤ 5 * A * (C + 3) * S * Z := by
    have e : (q.Ctrial : ℝ) = ((q.J1 : ℝ) + 1) * ((q.Cit : ℝ) + 2) + 10 := by
      unfold Par.Ctrial; push_cast; ring
    have a : (q.J1 : ℝ) + 1 ≤ (C + 2) * S := by rw [hJ1]; nlinarith
    have b : ((q.J1 : ℝ) + 1) * ((q.Cit : ℝ) + 2) ≤ ((C + 2) * S) * (2 * A * Z) :=
      mul_le_mul a hCit (by positivity) (by positivity)
    have c : (10 : ℝ) ≤ A * Z * S := by
      have : (700 : ℝ) * 1 ≤ A * Z * S :=
        mul_le_mul (by linarith) rS (by norm_num) (by nlinarith)
      linarith
    have d : (0 : ℝ) ≤ A * Z * S * C := by
      have : (0 : ℝ) ≤ A * Z * S := by linarith
      positivity
    rw [e]
    nlinarith
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = A * (C + 3) * S * Z := ⟨_, rfl⟩
  have hCt : (q.Ctrial : ℝ) ≤ 5 * Y := by rw [hY]; nlinarith
  have hAS : A * Z ≤ Y := by
    have a : (1 : ℝ) ≤ (C + 3) * S := by nlinarith
    have : A * Z * 1 ≤ A * Z * ((C + 3) * S) :=
      mul_le_mul_of_nonneg_left a (by nlinarith)
    rw [hY]; nlinarith
  have hZY : 700 * Z ≤ Y := le_trans hAZ hAS
  have hsetup : (setupCost q.n q.m W c2 : ℝ) ≤ 2 * Y := by
    have e : (setupCost q.n q.m W c2 : ℝ) = 20 * q.m + 4 * L + W + c2 + 60 := by
      unfold setupCost; rw [← hL]; push_cast; ring
    have a : ((W : ℝ) + c2) * 1 ≤ A * Z := by
      refine mul_le_mul ?_ Z1 (by norm_num) (by linarith)
      rw [hA]; linarith
    rw [e]
    linarith
  have hsearch : (Csearch q : ℝ) ≤ 20 * L * Y := by
    have e : (Csearch q : ℝ) = ((Nat.size q.n : ℝ) + 2) *
        ((q.Ctrial : ℝ) + 20 * q.n + 40) + 60 := by
      unfold Csearch; push_cast; ring
    have a : (q.Ctrial : ℝ) + 20 * q.n + 40 ≤ 6 * Y := by linarith
    have b : ((Nat.size q.n : ℝ) + 2) * ((q.Ctrial : ℝ) + 20 * q.n + 40) ≤ (3 * L) * (6 * Y) :=
      mul_le_mul (by linarith) a (by positivity) (by positivity)
    have c : Y ≤ L * Y := le_mul_of_one_le_left (by linarith) rL
    rw [e]
    linarith
  have hrest : ((6 * (2 + 2 * q.m) + 300 + (6 * (2 * (q.n - 1)) + 120) : ℕ) : ℝ) + 20 ≤ 2 * Y := by
    have a : 6 * (2 + 2 * q.m) + 300 + (6 * (2 * (q.n - 1)) + 120) + 20 ≤ 36 * q.m + 452 := by omega
    have b : ((6 * (2 + 2 * q.m) + 300 + (6 * (2 * (q.n - 1)) + 120) : ℕ) : ℝ) + 20
        ≤ 36 * (q.m : ℝ) + 452 := by exact_mod_cast a
    linarith
  have total : ((6 * (2 + 2 * q.m) + 300 + mainCost q W c2 + (6 * (2 * (q.n - 1)) + 120) : ℕ) : ℝ)
      ≤ 30 * (L * Y) := by
    have e : 6 * (2 + 2 * q.m) + 300 + mainCost q W c2 + (6 * (2 * (q.n - 1)) + 120)
        = (6 * (2 + 2 * q.m) + 300 + (6 * (2 * (q.n - 1)) + 120)) + 20 +
          setupCost q.n q.m W c2 + Csearch q := by
      unfold mainCost; omega
    rw [e]
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_ofNat (n := 20)]
    have c : Y ≤ L * Y := le_mul_of_one_le_left (by linarith) rL
    linarith
  refine le_trans total ?_
  rw [← hA]
  have e : 100000 * ((C : ℝ) + 3) * A * (S : ℝ) * q.m * (L : ℝ) ^ (c2 + 2) * β
      = 100000 * (L * Y) := by
    rw [hY, hZ, pow_succ (L : ℝ) (c2 + 1)]; ring
  rw [e]
  have : (0 : ℝ) ≤ L * Y := mul_nonneg (by positivity) (by linarith)
  linarith

end MinDegST.Driver

namespace MinDegST.AddOne

open SimpleGraph CongruencyTU MinDegST.Sim MinDegST.Driver Function

set_option maxHeartbeats 2000000 in
/-- Theorem 1.1, from `theorem_13_1_total` and `lemma_13_2`. -/
theorem chk_theorem_1_1 :
    ∃ (P : CongruencyTU.Program) (width : ℕ), Deterministic P ∧
      (∀ (n : ℕ) (G : SimpleGraph (Fin n)) (es : List (Fin n × Fin n)),
        G.Connected → IsEdgeListOf G es →
          WordBounded P (encGraph n es) width (n + es.length)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (es : List (Fin n × Fin n)),
          G.Connected → IsEdgeListOf G es →
            HaltsWithin P (encGraph n es)
              (K * (es.length : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2 + ε) + K)
              (fun out => ∃ T : SimpleGraph (Fin n), EncodesEdges out T ∧
                IsSpanningTree G T ∧ ∀ v, deg T v ≤ optDeg G + 1) := by
  obtain ⟨P1, w1, c, hdet1, hc, hwb1, htime1⟩ := theorem_13_1_total
  obtain ⟨P2, w2, K2r, c2, hdet2, hK2r, h2⟩ := lemma_13_2
  obtain ⟨K1r, hK1r, h1⟩ := htime1 1 one_pos
  obtain ⟨W, hW⟩ : ∃ W, W = w1 + w2 + 1 := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = progSize P1 + progSize P2 + 1 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = ⌈1 / c⌉₊ + 1 := ⟨_, rfl⟩
  obtain ⟨K1, hK1⟩ : ∃ K1, K1 = ⌈K1r⌉₊ + 1 := ⟨_, rfl⟩
  obtain ⟨K2, hK2⟩ : ∃ K2, K2 = ⌈K2r⌉₊ + 1 := ⟨_, rfl⟩
  obtain ⟨prog, hprog⟩ : ∃ prog, prog = driver W Z C K1 K2 c2 (P1.map toOp) (P2.map toOp) :=
    ⟨_, rfl⟩
  refine ⟨RAM.program prog, Nat.size (10 * coef W Z C K1 K2) + deg0 W c2,
    RAM.deterministic_program _, ?_⟩
  -- one run of the program on an instance
  have onerun : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (es : List (Fin n × Fin n)),
      G.Connected → IsEdgeListOf G es → ∀ (B1 : ℕ),
      (2 ≤ n → ∀ k F, k < n → Good n (valPairs es) k F → F.length + 2 ≤ n →
        ∃ t, t ≤ K1 * (es.length * n + 1) ∧ t ≤ B1 ∧
          Halts (P1.map toOp) ((2 * (n + es.length + 2)) ^ W + Z)
            ⟨0, memOf (inp n (valPairs es) k F)⟩ t ∧
          (HasSpanningTreeLE G k → ∃ F', Good n (valPairs es) k F' ∧ F.length + 1 ≤ F'.length ∧
            F'.length + 1 ≤ n ∧ (n - F.length) * (n - F.length) ≤ C * n * (F'.length - F.length) ∧
            Shows ((stepOp (P1.map toOp))^[t] ⟨0, memOf (inp n (valPairs es) k F)⟩).mem F')) →
      ∃ (Vo k : ℕ) (σ' : RAM.Regs),
        Vo ≤ (10 * coef W Z C K1 K2) * (n + es.length + 2) ^ deg0 W c2 ∧
        RAM.Bounded Vo (initState (encGraph n es)).reg ∧
        RAM.Exec Vo prog (initState (encGraph n es)).reg k σ' ∧
        (∃ T : SimpleGraph (Fin n), EncodesEdges (RAM.outputRegs σ') T ∧ IsSpanningTree G T ∧
          ∀ v, deg T v ≤ optDeg G + 1) ∧
        (2 ≤ n → k ≤ 6 * (2 + 2 * es.length) + 300 +
          mainCost (parOf n (valPairs es) (160 * es.length + 160) W Z C K1 K2 c2 B1 (P1.map toOp)
            (P2.map toOp)) W c2 + (6 * (2 * (n - 1)) + 120)) ∧
        (n ≤ 1 → es.length = 0 → k ≤ 1000) := by
    intro n G es hG hes B1 hsub1
    obtain ⟨E, hE⟩ : ∃ E, E = valPairs es := ⟨_, rfl⟩
    have hEm : E.length = es.length := by rw [hE, valPairs_length]
    rw [← hE]
    rw [← hE] at hsub1
    have hn1 : 1 ≤ n := by
      obtain ⟨v⟩ := hG.nonempty
      exact Nat.one_le_iff_ne_zero.2 (fun h => by subst h; exact v.elim0)
    have hnm : n ≤ E.length + 1 := hEm ▸ vertices_le_edges hG hes
    have hEn : ∀ e ∈ E, e.1 < n ∧ e.2 < n := hE ▸ valPairs_lt es
    obtain ⟨I, hI⟩ : ∃ I, I = [n, E.length] ++ pairs E := ⟨_, rfl⟩
    have henc : encGraph n es = I.map fun a : ℕ => (a : ℤ) := by
      rw [hI, hE]
      unfold encGraph
      rw [pairs_cast es]
      simp [valPairs_length]
    have hIlen : I.length = 2 + 2 * E.length := by
      rw [hI, List.length_append, pairs_length]; simp
    obtain ⟨q, hq⟩ : ∃ q, q = parOf n E (160 * E.length + 160) W Z C K1 K2 c2 B1 (P1.map toOp)
        (P2.map toOp) := ⟨_, rfl⟩
    have qn : q.n = n := by rw [hq]; rfl
    have qE : q.E = E := by rw [hq]; rfl
    have qm : q.m = E.length := by rw [Par.m, qE]
    have qB : q.B = 160 * E.length + 160 := by rw [hq]; rfl
    have qC : q.C = C := by rw [hq]; rfl
    have qV : q.V = (2 * (n + E.length + 2)) ^ W + Z := by rw [hq]; rfl
    obtain ⟨Vo, hVo⟩ : ∃ Vo, Vo = VoOf q := ⟨_, rfl⟩
    have hVole : Vo ≤ (10 * coef W Z C K1 K2) * (n + E.length + 2) ^ deg0 W c2 := by
      rw [hVo, hq]; exact VoOf_le hnm
    have L := lay q
    rw [qn, qm, qB] at L
    have hVo1 : q.B + 2 * q.m + 200 ≤ Vo ∧ 32 * (q.m + 2 * (2 + 2 * q.m)) + 100 ≤ Vo ∧
        q.BL + 100 ≤ Vo ∧ q.V ≤ Vo := by
      have h1 : q.V ≤ q.V * q.V + 2 * q.V + 2 := by omega
      unfold VoOf at hVo
      omega
    obtain ⟨V1, V2, V3, V4⟩ := hVo1
    rw [qm, qB] at V1
    rw [qm] at V2
    have hXV : 2 * (n + E.length + 2) ≤ q.V := by
      rw [qV]
      exact le_trans (Nat.le_self_pow (by omega) _) (Nat.le_add_right _ _)
    obtain ⟨σ0, hσ0⟩ : ∃ σ0 : RAM.Regs, σ0 = (initState (encGraph n es)).reg := ⟨_, rfl⟩
    rw [← hσ0]
    have hσm : σ0 = memOf I := by rw [hσ0, henc, init_memOf]
    have hbd : RAM.Bounded Vo σ0 := by
      intro j
      rw [hσm]
      refine memOf_bound (by rw [hIlen]; omega) (fun a ha => ?_) j
      rw [hI] at ha
      rcases List.mem_append.1 ha with ha | ha
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;> omega
      · simp only [pairs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ha
        obtain ⟨e, he, ha⟩ := ha
        have := hEn e he
        rcases ha with rfl | rfl <;> omega
    have s0 : σ0 0 = ((2 + 2 * E.length : ℕ) : ℤ) := by
      rw [hσm]; simp [memOf, hIlen]
    have s2 : σ0 2 = (E.length : ℤ) := by
      rw [hσm]; simp [memOf, hI]
    have szero : ∀ a, 2 + 2 * E.length < a → σ0 a = 0 := by
      intro a ha
      rw [hσm]
      unfold memOf
      rw [if_neg (by omega), getD_out _ _ (by rw [hIlen]; omega), Nat.cast_zero]
    -- relocate, main part, output
    have key : RAM.Runs Vo prog σ0 (fun k σ' =>
        (∃ T : SimpleGraph (Fin n), EncodesEdges (RAM.outputRegs σ') T ∧ IsSpanningTree G T ∧
          ∀ v, deg T v ≤ optDeg G + 1) ∧
        (2 ≤ n → k ≤ 6 * (2 + 2 * es.length) + 300 + mainCost q W c2 +
          (6 * (2 * (n - 1)) + 120)) ∧
        (n ≤ 1 → es.length = 0 → k ≤ 1000)) := by
      rw [hprog]
      unfold driver
      refine RAM.r_seq (RAM.relocate_spec σ0 (2 + 2 * E.length) E.length (by omega) s0 s2 hbd
        (by omega) _ (fun k1 σ1 B hk1 hB r0 r1 rcopy rzero rbd => ?_))
      have hB' : B = 160 * E.length + 160 := by omega
      subst hB'
      have hIcells : ∀ p < 3 + 2 * E.length, 1 ≤ p →
          σ1 (160 * E.length + 160 + p) = ((([n, E.length] ++ pairs E).getD (p - 1) 0 : ℕ) : ℤ) := by
        intro p hp hp1
        rw [rcopy p (Or.inl (by omega)), hσm, ← hI]
        unfold memOf
        rw [if_neg (by omega)]
      have hzero : ∀ a, 160 * E.length + 160 + (2 + 2 * E.length) + 32 ≤ a → σ1 a = 0 :=
        fun a ha => rzero a ha (szero a (by omega))
      -- the output phase
      have out : ∀ (O : ℕ) (F : List (ℕ × ℕ)) (t : ℕ) (σ2 : RAM.Regs), RAM.Bounded Vo σ2 →
          σ2 1 = (O : ℤ) → σ2 O = ((2 * F.length : ℕ) : ℤ) → EMem σ2 (O + 1) F → 64 ≤ O →
          2 * F.length + 32 < O → O + 2 * F.length + 40 ≤ Vo →
          (∃ T : SimpleGraph (Fin n), EncodesEdges ((pairs F).map fun a : ℕ => (a : ℤ)) T ∧
            IsSpanningTree G T ∧ ∀ v, deg T v ≤ optDeg G + 1) →
          (2 ≤ n → k1 + t + (6 * (2 * F.length) + 120) ≤ 6 * (2 + 2 * es.length) + 300 +
            mainCost q W c2 + (6 * (2 * (n - 1)) + 120)) →
          (n ≤ 1 → es.length = 0 → k1 + t + (6 * (2 * F.length) + 120) ≤ 1000) →
          RAM.Runs Vo RAM.writeOut σ2 (fun k2 σ' =>
            (∃ T : SimpleGraph (Fin n), EncodesEdges (RAM.outputRegs σ') T ∧ IsSpanningTree G T ∧
              ∀ v, deg T v ≤ optDeg G + 1) ∧
            (2 ≤ n → k1 + (t + k2) ≤ 6 * (2 + 2 * es.length) + 300 + mainCost q W c2 +
              (6 * (2 * (n - 1)) + 120)) ∧
            (n ≤ 1 → es.length = 0 → k1 + (t + k2) ≤ 1000)) := by
        intro O F t σ2 hb2 o1 oO om o64 oc oV htree hk1' hk2'
        refine RAM.writeOut_spec σ2 O (2 * F.length) o1 oO o64 oc hb2 oV _
          (fun k2 σ' hk2 w0 wj => ?_)
        have hout : RAM.outputRegs σ' = (pairs F).map fun a : ℕ => (a : ℤ) := by
          refine RAM.outputRegs_eq (by rw [w0, List.length_map, pairs_length])
            (fun i hi => ?_)
          rw [List.length_map, pairs_length] at hi
          rw [wj (i + 1) (by omega) (by omega), List.getElem_map,
            show O + (i + 1) = O + 1 + i by omega, om i hi, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by rw [pairs_length]; exact hi), Option.getD_some]
        refine ⟨hout ▸ htree, fun h => ?_, fun h h' => ?_⟩
        · have := hk1' h; omega
        · have := hk2' h h'; omega
      -- a good forest with `n - 1` edges is a spanning tree
      have tree : ∀ (F : List (ℕ × ℕ)) (k : ℕ), Good n E k F → F.length + 1 = n →
          (∀ h, HasSpanningTreeLE G h → k ≤ h) →
          ∃ T : SimpleGraph (Fin n), EncodesEdges ((pairs F).map fun a : ℕ => (a : ℤ)) T ∧
            IsSpanningTree G T ∧ ∀ v, deg T v ≤ optDeg G + 1 := by
        intro F k hF hlen hlow
        rw [hE] at hF
        obtain ⟨T, l, hl, hel, hfor, hfe, hcomp⟩ := graph_of_good hes hF
        refine ⟨T, ⟨l, hel, by rw [pairs_cast, hl]⟩, ⟨hfor.1, ?_⟩, fun v => ?_⟩
        · have hone : numComponents T = 1 := by omega
          unfold numComponents at hone
          obtain ⟨hsub, ⟨x⟩⟩ := Nat.card_eq_one_iff_unique.1 hone
          have : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
          exact ⟨⟨fun u v => ConnectedComponent.exact (Subsingleton.elim _ _)⟩, hfor.2⟩
        · have hopt : HasSpanningTreeLE G (optDeg G) :=
            Nat.sInf_mem (s := {k | HasSpanningTreeLE G k}) ⟨_, has_top hG⟩
          have := hlow _ hopt
          have := hfe v
          omega
      by_cases hn : 2 ≤ n
      · have H : Hyp q Vo (HasSpanningTreeLE G) := by
          refine
            { n2 := qn ▸ hn
              mn := by rw [qn, qm]; exact hnm
              Elt := by rw [qE, qn]; exact hEn
              Bge := by rw [qB, qm]; omega
              C1 := by rw [qC, hC]; omega
              Vin := by rw [qm, qn]; omega
              big := by rw [hVo]; unfold VoOf; omega
              bigC := by rw [hVo]; unfold VoOf; omega
              T1le := by rw [hVo]; unfold VoOf; omega
              T2le := by rw [hVo]; unfold VoOf; omega
              fit1 := ?_
              fit2 := ?_
              sub1 := ?_
              sub2 := ?_ }
          · have e : q.P1 = P1.map toOp := by rw [hq]; rfl
            rw [e]
            exact fits_prog (by omega)
          · have e : q.P2 = P2.map toOp := by rw [hq]; rfl
            rw [e]
            exact fits_prog (by omega)
          · have e : q.P1 = P1.map toOp := by rw [hq]; rfl
            have eT : q.T1 = K1 * (es.length * n + 1) := by rw [← hEm, hq]; rfl
            have eB : q.B1 = B1 := by rw [hq]; rfl
            intro k F hk hF hF2
            rw [qn] at hk hF2
            rw [qn, qE] at hF
            have := hsub1 hn k F hk hF hF2
            rw [e, eT, eB, qn, qE, qV, qC, hEm]
            exact this
          · have e : q.P2 = P2.map toOp := by rw [hq]; rfl
            have eT : q.T2 = K2 * (es.length * Nat.size (n + 2) ^ c2 + 1) := by rw [← hEm, hq]; rfl
            intro k F hk hF hF2 hh
            rw [qn] at hk hF2
            rw [qn, qE, hE] at hF
            rw [e, eT, qn, qE, hE]
            obtain ⟨H0, fs, hfs, hel, hfor, hfe, hcomp⟩ := graph_of_good hes hF
            have h2c : 2 ≤ numComponents H0 := by omega
            obtain ⟨hwb, hh2⟩ := h2 n G es k H0 fs hG hes hh hk hfor hfe hel h2c
            rw [← hfs, inp_cast] at *
            obtain ⟨t, ht, hhalt, F', hF'enc, hF'for, hF'fe, hF'comp⟩ := halting_step hdet2 hh2
            have hbdd : ∀ u j, ((runD P2 ((inp n (valPairs es) k (valPairs fs)).map
                fun a : ℕ => (a : ℤ)) u).reg j).natAbs ≤ q.V := by
              intro u j
              refine le_trans (word_lt (hwb u j)) ?_
              rw [qV, hEm]
              exact le_trans (Nat.pow_le_pow_right (by omega) (by omega : w2 ≤ W))
                (Nat.le_add_right _ _)
            obtain ⟨hH, hmem⟩ := halts_of hdet2 hbdd hhalt
            obtain ⟨l', hl', hout⟩ := hF'enc
            have hcomp' := numComponents_list hl' hF'for.2
            have hlen' : l'.length = fs.length + 1 := by
              have := valPairs_length fs
              rw [← hfs] at hcomp
              omega
            refine ⟨t, ?_, ?_, valPairs l', good_of_graph hes hl' hF'for hF'fe, ?_, ?_, ?_⟩
            · have hlog : Real.logb 2 ((n : ℝ) + 2) ≤ (Nat.size (n + 2) : ℝ) := by
                rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_natCast]
                have := (Nat.lt_size_self (n + 2)).le
                exact_mod_cast this
              have hlog0 : (0 : ℝ) ≤ Real.logb 2 ((n : ℝ) + 2) :=
                Real.logb_nonneg (by norm_num) (by
                  have : (0 : ℝ) ≤ n := by positivity
                  linarith)
              have hK : K2r ≤ (K2 : ℝ) := by
                rw [hK2]; push_cast
                have := Nat.le_ceil K2r; linarith
              have : (t : ℝ) ≤ ((K2 * (es.length * Nat.size (n + 2) ^ c2 + 1) : ℕ) : ℝ) := by
                refine le_trans ht ?_
                rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one]
                have a : K2r * (es.length : ℝ) * (Real.logb 2 ((n : ℝ) + 2)) ^ c2
                    ≤ (K2 : ℝ) * es.length * (Nat.size (n + 2) : ℝ) ^ c2 :=
                  mul_le_mul (mul_le_mul_of_nonneg_right hK (by positivity))
                    (pow_le_pow_left₀ hlog0 hlog _) (pow_nonneg hlog0 _) (by positivity)
                rw [mul_add, mul_one, ← mul_assoc]
                exact add_le_add a hK
              exact Nat.cast_le.1 this
            · rw [hfs] at hH
              rw [hfs]
              exact hH
            · rw [valPairs_length, ← hfs, valPairs_length]; omega
            · have := forest_length (valPairs_lt l') (forestL_of_acyclic hl' hF'for.2)
                (by omega : 0 < n)
              exact this
            · rw [hmem]
              refine shows_of (l := valPairs l') ?_ (by
                rw [valPairs_length, hlen']; exact Nat.succ_le_succ (Nat.zero_le _))
              rw [← pairs_cast, ← hout]
        have mono : ∀ a b, HasSpanningTreeLE G a → a ≤ b → HasSpanningTreeLE G b := has_mono
        have hmain := mainStmt_spec (Vo := Vo) (n := n) (B := 160 * E.length + 160) (W := W) (Z := Z)
          (C := C) (K1 := K1) (K2 := K2) (c2 := c2) (B1 := B1) (E := E) (P1 := P1.map toOp)
          (P2 := P2.map toOp) (Has := HasSpanningTreeLE G) (σ := σ1)
          (Q := fun t σ2 => ∃ F : List (ℕ × ℕ), t ≤ mainCost q W c2 ∧
            Found q (HasSpanningTreeLE G) F ∧ σ2 1 = (q.BS : ℤ) ∧
            σ2 q.BS = ((2 * (n - 1) : ℕ) : ℤ) ∧ EMem σ2 (q.BS + 1) F)
          (hq ▸ H) mono (has_top hG) (by omega) (by omega) (by omega) r0 r1 hIcells hzero
          (fun t σ2 F ht hF e1 eB hm => by
            rw [← hq] at ht hF e1 eB hm
            exact ⟨F, ht, hF, e1, eB, hm⟩)
        have hmain' := RAM.r_bounded rbd hmain
        refine RAM.r_seq (RAM.r_mono hmain' (fun t σ2 h => ?_))
        obtain ⟨⟨F, ht, ⟨k, hFg, hFlen, hlow⟩, e1, eB, hm⟩, hb2⟩ := h
        rw [qn] at hFlen
        rw [qn, qE] at hFg
        have h2F : 2 * (n - 1) = 2 * F.length := by omega
        have hBS : q.BS + 2 * n + 8 = q.BL := by omega
        refine out q.BS F t σ2 hb2 e1 (h2F ▸ eB) hm (by omega) (by omega) (by omega)
          (tree F k hFg hFlen hlow) (fun _ => by omega) (fun h _ => by omega)
      · have hn' : n = 1 := by omega
        have hmain := main_trivial_spec (Vo := Vo) (n := n) (B := 160 * E.length + 160) (W := W)
          (Z := Z) (C := C) (K1 := K1) (K2 := K2) (c2 := c2) (E := E) (P1 := P1.map toOp)
          (P2 := P2.map toOp) (σ := σ1)
          (Q := fun t σ2 => t ≤ 20 ∧
            σ2 1 = ((160 * E.length + 160 + (2 + 2 * E.length) + 100 : ℕ) : ℤ) ∧
            σ2 (160 * E.length + 160 + (2 + 2 * E.length) + 100) = 0)
          (by omega) r0 r1 hIcells hzero (by omega) (by omega)
          (fun t σ2 ht e1 e2 => ⟨ht, e1, e2⟩)
        have hmain' := RAM.r_bounded rbd hmain
        refine RAM.r_seq (RAM.r_mono hmain' (fun t σ2 h => ?_))
        obtain ⟨⟨ht, e1, e2⟩, hb2⟩ := h
        refine out (160 * E.length + 160 + (2 + 2 * E.length) + 100) [] t σ2 hb2 e1
          (by simpa using e2) (emem_nil _ _) (by omega) (by simp)
          (by simp only [List.length_nil]; omega)
          (tree [] 0 (good_nil _ _ _) (by simp [hn']) (fun _ _ => Nat.zero_le _))
          (fun h => absurd h hn) (fun _ h0 => by simp only [List.length_nil]; omega)
    obtain ⟨k, σ', hex, htree, hk1, hk2⟩ := key
    exact ⟨Vo, k, σ', hEm ▸ hVole, hσ0 ▸ hbd, hex, htree, fun h => by have := hk1 h; rwa [hq] at this, hk2⟩
  -- the two subroutine facts that do not depend on `ε`
  have hC1 : (1 : ℝ) / c ≤ C := by
    rw [hC]; push_cast
    have := Nat.le_ceil (1 / c); linarith
  have sub1 : ∀ ε : ℝ, 0 < ε → ∀ Kε : ℝ,
      (∀ (n : ℕ) (G : SimpleGraph (Fin n)) (es : List (Fin n × Fin n)) (k : ℕ)
        (F : SimpleGraph (Fin n)) (fs : List (Fin n × Fin n)),
        G.Connected → IsEdgeListOf G es → k < n →
        IsForestOf G F → Feasible k F → IsEdgeListOf F fs → 2 ≤ numComponents F →
          HaltsWithin P1 (encForestInput n es k fs)
            (Kε * (es.length : ℝ) * (n : ℝ) ^ ε + Kε)
            (fun out => HasSpanningTreeLE G k → ∃ F' : SimpleGraph (Fin n), EncodesEdges out F' ∧
              IsForestOf G F' ∧ Feasible k F' ∧
              c * (numComponents F : ℝ) ^ 2 / n ≤
                (numComponents F : ℝ) - (numComponents F' : ℝ))) →
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (es : List (Fin n × Fin n)),
        G.Connected → IsEdgeListOf G es →
        2 ≤ n → ∀ k F, k < n → Good n (valPairs es) k F → F.length + 2 ≤ n →
        ∃ t, t ≤ K1 * (es.length * n + 1) ∧ t ≤ ⌊Kε * (es.length : ℝ) * (n : ℝ) ^ ε + Kε⌋₊ ∧
          Halts (P1.map toOp) ((2 * (n + es.length + 2)) ^ W + Z)
            ⟨0, memOf (inp n (valPairs es) k F)⟩ t ∧
          (HasSpanningTreeLE G k → ∃ F', Good n (valPairs es) k F' ∧ F.length + 1 ≤ F'.length ∧
            F'.length + 1 ≤ n ∧ (n - F.length) * (n - F.length) ≤ C * n * (F'.length - F.length) ∧
            Shows ((stepOp (P1.map toOp))^[t] ⟨0, memOf (inp n (valPairs es) k F)⟩).mem F') := by
    intro ε _ Kε hε n G es hG hes hn k F hk hF hF2
    obtain ⟨H0, fs, hfs, hel, hfor, hfe, hcomp⟩ := graph_of_good hes hF
    have h2c : 2 ≤ numComponents H0 := by omega
    have hwb := hwb1 n G es k H0 fs hG hes hk hfor hfe hel h2c
    have hA := h1 n G es k H0 fs hG hes hk hfor hfe hel h2c
    have hB := hε n G es k H0 fs hG hes hk hfor hfe hel h2c
    rw [← hfs]
    rw [inp_cast] at hwb hA hB
    obtain ⟨ta, hta, hha, _⟩ := halting_step hdet1 hA
    obtain ⟨tb, htb, hhb, hgood⟩ := halting_step hdet1 hB
    have hbdd : ∀ u j, ((runD P1 ((inp n (valPairs es) k (valPairs fs)).map
        fun a : ℕ => (a : ℤ)) u).reg j).natAbs ≤ (2 * (n + es.length + 2)) ^ W + Z := by
      intro u j
      refine le_trans (word_lt (hwb u j)) ?_
      exact le_trans (Nat.pow_le_pow_right (by omega) (by omega : w1 ≤ W)) (Nat.le_add_right _ _)
    obtain ⟨t, ht⟩ : ∃ t, t = min ta tb := ⟨_, rfl⟩
    have hht : isHalted P1 (runD P1 ((inp n (valPairs es) k (valPairs fs)).map
        fun a : ℕ => (a : ℤ)) t) = true := by
      rcases le_total ta tb with h | h
      · rw [ht, min_eq_left h]; exact hha
      · rw [ht, min_eq_right h]; exact hhb
    have estate : runD P1 ((inp n (valPairs es) k (valPairs fs)).map fun a : ℕ => (a : ℤ)) tb
        = runD P1 ((inp n (valPairs es) k (valPairs fs)).map fun a : ℕ => (a : ℤ)) t :=
      run_stable hht (ht ▸ min_le_right _ _)
    obtain ⟨hH, hmem⟩ := halts_of hdet1 hbdd hht
    refine ⟨t, ?_, ?_, hH, fun hh => ?_⟩
    · have hK : K1r ≤ (K1 : ℝ) := by
        rw [hK1]; push_cast
        have := Nat.le_ceil K1r; linarith
      have : (ta : ℝ) ≤ ((K1 * (es.length * n + 1) : ℕ) : ℝ) := by
        refine le_trans hta ?_
        rw [Real.rpow_one]
        push_cast
        have a : K1r * (es.length : ℝ) * n ≤ (K1 : ℝ) * es.length * n :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK (by positivity))
            (by positivity)
        nlinarith
      have : ta ≤ K1 * (es.length * n + 1) := by exact_mod_cast this
      omega
    · refine le_trans (ht ▸ min_le_right _ _) (Nat.le_floor htb)
    · obtain ⟨F', hF'enc, hF'for, hF'fe, hprog'⟩ := hgood hh
      rw [estate] at hF'enc
      obtain ⟨l', hl', hout⟩ := hF'enc
      have hcomp' := numComponents_list hl' hF'for.2
      have hlen' := forest_length (valPairs_lt l') (forestL_of_acyclic hl' hF'for.2)
        (by omega : 0 < n)
      rw [← hfs] at hcomp hF2
      rw [valPairs_length] at hcomp hF2
      rw [valPairs_length] at hlen'
      have ef : (numComponents H0 : ℝ) = ((n - fs.length : ℕ) : ℝ) := by
        congr 1; omega
      have ef' : (numComponents F' : ℝ) = (n : ℝ) - l'.length := by
        have : numComponents F' = n - l'.length := by omega
        rw [this, Nat.cast_sub (by omega)]
      have ef2 : ((n - fs.length : ℕ) : ℝ) = (n : ℝ) - fs.length := Nat.cast_sub (by omega)
      rw [ef, ef', ef2] at hprog'
      have hnr : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hfr : (2 : ℝ) ≤ (n : ℝ) - fs.length := by
        have : ((2 + fs.length : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 + fs.length ≤ n)
        push_cast at this
        linarith
      have hpos : 0 < c * ((n : ℝ) - fs.length) ^ 2 / n := by
        have : (0 : ℝ) < (n : ℝ) - fs.length := by linarith
        positivity
      have hlt : fs.length < l'.length := by
        have : (fs.length : ℝ) < l'.length := by linarith
        exact_mod_cast this
      have hkey : ((n : ℝ) - fs.length) ^ 2 ≤ C * n * ((l'.length : ℝ) - fs.length) := by
        rw [div_le_iff₀ hnr] at hprog'
        have hd : (0 : ℝ) ≤ (l'.length : ℝ) - fs.length := by
          have : (fs.length : ℝ) ≤ l'.length := by exact_mod_cast hlt.le
          linarith
        have h1c : 1 ≤ (C : ℝ) * c := by
          rw [div_le_iff₀ hc] at hC1; exact hC1
        have a : c * ((n : ℝ) - fs.length) ^ 2 ≤ ((l'.length : ℝ) - fs.length) * n := by
          linarith
        have b := mul_le_mul_of_nonneg_left a (show (0 : ℝ) ≤ C by positivity)
        have d : 1 * ((n : ℝ) - fs.length) ^ 2 ≤ (C * c) * ((n : ℝ) - fs.length) ^ 2 :=
          mul_le_mul_of_nonneg_right h1c (sq_nonneg _)
        nlinarith
      refine ⟨valPairs l', good_of_graph hes hl' hF'for hF'fe, ?_, ?_, ?_, ?_⟩
      · rw [valPairs_length, valPairs_length]; omega
      · rw [valPairs_length]; exact hlen'
      · rw [valPairs_length, valPairs_length]
        have : (((n - fs.length) * (n - fs.length) : ℕ) : ℝ)
            ≤ ((C * n * (l'.length - fs.length) : ℕ) : ℝ) := by
          rw [Nat.cast_mul, ef2, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hlt.le, ← pow_two]
          exact hkey
        exact_mod_cast this
      · rw [hmem]
        refine shows_of ?_ (by rw [valPairs_length]; omega)
        rw [← pairs_cast, ← hout]
  refine ⟨?_, ?_⟩
  · -- word bound
    intro n G es hG hes
    obtain ⟨Kε, _, hε⟩ := htime1 1 one_pos
    obtain ⟨Vo, k, σ', hVo, hbd, hex, _⟩ := onerun n G es hG hes
      ⌊Kε * (es.length : ℝ) * (n : ℝ) ^ (1 : ℝ) + Kε⌋₊
      (fun hn => sub1 1 one_pos Kε hε n G es hG hes hn)
    obtain ⟨_, _, _, hall⟩ := RAM.program_correct hbd hex
    exact fun t j => size_word (le_trans (hall t j) hVo)
  · -- running time
    intro ε hε
    obtain ⟨Kε, hKε, htime⟩ := htime1 (ε / 2) (by linarith)
    obtain ⟨Mη, hMη, hsz⟩ := size_le_rpow (ε / 2 / ((c2 : ℝ) + 2)) (by positivity)
    obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 100000 * ((C : ℝ) + 3) *
        (700 + (4 * ((P1.map toOp).length : ℝ) + 48) * (2 * Kε + 2) +
          (4 * ((P2.map toOp).length : ℝ) + 48) * (4 * (K2 : ℝ) + 1) + W + c2) := ⟨_, rfl⟩
    have hA0 : 0 ≤ A := by rw [hA]; positivity
    obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 * A * Mη ^ (c2 + 2) + 1000 := ⟨_, rfl⟩
    have hKpos : 0 < K := by
      have : 0 ≤ 2 * A * Mη ^ (c2 + 2) := by positivity
      rw [hK]; linarith
    refine ⟨K, hKpos, fun n G es hG hes => ?_⟩
    obtain ⟨Vo, k, σ', _, hbd, hex, htree, hk1, hk2⟩ := onerun n G es hG hes
      ⌊Kε * (es.length : ℝ) * (n : ℝ) ^ (ε / 2) + Kε⌋₊
      (fun hn => sub1 (ε / 2) (by linarith) Kε htime n G es hG hes hn)
    obtain ⟨hh, hcost, hreg, _⟩ := RAM.program_correct hbd hex
    refine ⟨k, hh, ?_, ?_⟩
    swap
    · have : outputOf (run (RAM.program prog) noOracle noCoins (encGraph n es) k)
          = RAM.outputRegs σ' := by
        unfold outputOf RAM.outputRegs; rw [hreg]
      rw [this]; exact htree
    rw [hcost]
    have hmain0 : 0 ≤ K * (es.length : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
      have : (0 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := Real.rpow_nonneg (by positivity) _
      have := hKpos.le
      positivity
    by_cases hn : 2 ≤ n
    swap
    · have hn1 : n ≤ 1 := by omega
      have hes0 : es.length = 0 := by
        cases es with
        | nil => rfl
        | cons e _ =>
          have := hes.1 e List.mem_cons_self
          exact absurd (Fin.ext (by have := e.1.isLt; have := e.2.isLt; omega)) this.ne
      have := hk2 hn1 hes0
      have h1 : (k : ℝ) ≤ 1000 := by exact_mod_cast this
      have h2 : (1000 : ℝ) ≤ K := by
        have : 0 ≤ 2 * A * Mη ^ (c2 + 2) := by positivity
        rw [hK]; linarith
      linarith
    obtain ⟨q, hq⟩ : ∃ q, q = parOf n (valPairs es) (160 * es.length + 160) W Z C K1 K2 c2
        ⌊Kε * (es.length : ℝ) * (n : ℝ) ^ (ε / 2) + Kε⌋₊ (P1.map toOp) (P2.map toOp) := ⟨_, rfl⟩
    have hk := hk1 hn
    rw [← hq] at hk
    have qn : q.n = n := by rw [hq]; rfl
    have qm : q.m = es.length := by rw [Par.m, hq]; exact valPairs_length es
    have qC : q.C = C := by rw [hq]; rfl
    have qT2 : q.T2 = K2 * (q.m * Nat.size (q.n + 2) ^ c2 + 1) := by
      rw [qm, qn, ← valPairs_length es, hq]; rfl
    have qB1 : q.B1 = ⌊Kε * (es.length : ℝ) * (n : ℝ) ^ (ε / 2) + Kε⌋₊ := by rw [hq]; rfl
    have qP1 : q.P1 = P1.map toOp := by rw [hq]; rfl
    have qP2 : q.P2 = P2.map toOp := by rw [hq]; rfl
    have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    have hβ : (1 : ℝ) ≤ (n : ℝ) ^ (ε / 2) := Real.one_le_rpow (by linarith) (by linarith)
    have hB1 : (q.B1 : ℝ) ≤ Kε * q.m * (n : ℝ) ^ (ε / 2) + Kε := by
      rw [qB1, qm]
      refine Nat.floor_le ?_
      have := hKε.le
      positivity
    have hm' : q.n ≤ q.m + 1 := by rw [qn, qm]; exact vertices_le_edges hG hes
    have tc := total_cost q W c2 (qn ▸ hn) hm' (K2 := K2) (C := C) qC (by omega) qT2 hβ hKε.le hB1
    rw [qP1, qP2, ← hA] at tc
    rw [qn, qm] at tc
    refine le_trans (le_trans (by exact_mod_cast hk) tc) ?_
    -- the powers of `n`
    have hS : ((Nat.sqrt n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 2) := by
      have h1 : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := Real.nat_sqrt_le_real_sqrt
      have h2 : (1 : ℝ) ≤ Real.sqrt n := by
        rw [Real.one_le_sqrt]; linarith
      rw [← Real.sqrt_eq_rpow]
      push_cast
      linarith
    have hL : (Nat.size (n + 2) : ℝ) ^ (c2 + 2) ≤ Mη ^ (c2 + 2) * (n : ℝ) ^ (ε / 2) := by
      refine le_trans (pow_le_pow_left₀ (by positivity) (hsz n hn) _) (le_of_eq ?_)
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn0.le]
      congr 2
      push_cast
      field_simp
    have hpow : (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)
        = (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
      rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]
      congr 1; ring
    have p1 : (0 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_nonneg hn0.le _
    have p2 : (0 : ℝ) ≤ (n : ℝ) ^ (ε / 2) := Real.rpow_nonneg hn0.le _
    have s1 : A * ((Nat.sqrt n + 1 : ℕ) : ℝ) * es.length * (Nat.size (n + 2) : ℝ) ^ (c2 + 2)
          * (n : ℝ) ^ (ε / 2)
        ≤ A * (2 * (n : ℝ) ^ ((1 : ℝ) / 2)) * es.length * (Mη ^ (c2 + 2) * (n : ℝ) ^ (ε / 2))
          * (n : ℝ) ^ (ε / 2) := by
      refine mul_le_mul_of_nonneg_right ?_ p2
      refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS hA0)
        (by positivity)) hL (by positivity) ?_
      exact mul_nonneg (mul_nonneg hA0 (mul_nonneg (by norm_num) p1)) (by positivity)
    refine le_trans s1 ?_
    have e : A * (2 * (n : ℝ) ^ ((1 : ℝ) / 2)) * es.length * (Mη ^ (c2 + 2) * (n : ℝ) ^ (ε / 2))
          * (n : ℝ) ^ (ε / 2)
        = (2 * A * Mη ^ (c2 + 2)) * es.length * (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
      rw [← hpow]; ring
    rw [e]
    have : (2 * A * Mη ^ (c2 + 2)) * (es.length : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2 + ε)
        ≤ K * es.length * (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
        (Real.rpow_nonneg hn0.le _)
      rw [hK]; linarith
    linarith

end MinDegST.AddOne
end

theorem solution : type_of% @MinDegST.AddOne.chk_theorem_1_1 := @MinDegST.AddOne.chk_theorem_1_1
