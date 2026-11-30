-- Prove2me | solution 1 for FoundationsML.ModelSelection.zero_empirical_error_probability
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:57:32.537718+00:00
-- url     : https://prove2.me/submissions/627bed6c-f37b-4c4e-9aa2-5069de40f749

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

open FoundationsML.ModelSelection in
theorem solution {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c h : X → Y) (hA : MeasurableSet {x | h x ≠ c x}) (m : ℕ) :
    (Measure.pi (fun _ : Fin m => D) {S | EmpiricalError S c h = 0}).toReal =
        (1 - GeneralizationError D c h) ^ m ∧
      (Measure.pi (fun _ : Fin m => D) {S | EmpiricalError S c h = 0}).toReal ≤
        Real.exp (-(m * GeneralizationError D c h)) := by
  classical
  set A := {x | h x ≠ c x} with hAdef
  have hset : {S : Fin m → X | EmpiricalError S c h = 0} =
      Set.pi Set.univ (fun _ : Fin m => Aᶜ) := by
    ext S
    simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_compl_iff,
      hAdef, not_not]
    unfold EmpiricalError
    rw [div_eq_zero_iff]
    constructor
    · rintro (h0 | h0) i
      · have : (Finset.univ.filter (fun i : Fin m => h (S i) ≠ c (S i))).card = 0 := by
          exact_mod_cast h0
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at this
        simpa using this (Finset.mem_univ i)
      · have : m = 0 := by exact_mod_cast h0
        subst this; exact i.elim0
    · intro H; left
      have : Finset.univ.filter (fun i : Fin m => h (S i) ≠ c (S i)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro i _; simpa using H i
      rw [this]; simp
  have hR : GeneralizationError D c h = (D A).toReal := rfl
  have hR1 : (D A).toReal ≤ 1 := by
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have hR0 : 0 ≤ (D A).toReal := ENNReal.toReal_nonneg
  have heq : (Measure.pi (fun _ : Fin m => D) {S | EmpiricalError S c h = 0}).toReal =
      (1 - GeneralizationError D c h) ^ m := by
    rw [hset, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.toReal_pow, prob_compl_eq_one_sub hA,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one, hR]
  refine ⟨heq, ?_⟩
  rw [heq, hR]
  have h1 : 1 - (D A).toReal ≤ Real.exp (-(D A).toReal) := by
    linarith [Real.add_one_le_exp (-(D A).toReal)]
  calc (1 - (D A).toReal) ^ m ≤ Real.exp (-(D A).toReal) ^ m :=
        pow_le_pow_left₀ (by linarith) h1 m
    _ = Real.exp (-(m * (D A).toReal)) := by
        rw [← Real.exp_nat_mul]; ring_nf
