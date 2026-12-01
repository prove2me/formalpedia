-- Prove2me | solution 1 for Kyprianou.Ch02.markedIntegralLeftJumpIdentityV1
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-12-01T01:14:13.443176+00:00
-- url     : https://prove2.me/submissions/4685b81e-4b2d-4494-b9cd-a768501c7853

import Mathlib
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    (μ : Measure (ℝ × ℝ)) (A : Set ℝ) (hA : MeasurableSet A)
    (hsmall : ∀ x ∈ A, |x| < 1) (t : ℝ≥0) (ht : 0 < t)
    (hfin : μ (Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ A) < ⊤) :
    (∫ z in Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ A, z.2 ∂μ) -
      (∫ z in Set.Ioo (0 : ℝ) (t : ℝ) ×ˢ A, z.2 ∂μ) =
      ∫ z in {(t : ℝ)} ×ˢ A, z.2 ∂μ := by
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht
  have hunion : Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ A = (Set.Ioo (0 : ℝ) (t : ℝ) ×ˢ A) ∪ ({(t : ℝ)} ×ˢ A) := by
    rw [← Set.union_prod, Set.Ioo_union_right htpos]
  have hdisj : Disjoint (Set.Ioo (0 : ℝ) (t : ℝ) ×ˢ A) ({(t : ℝ)} ×ˢ A) := by
    apply Set.disjoint_prod.mpr; left
    rw [Set.disjoint_singleton_right]; simp
  have hint : IntegrableOn (fun z : ℝ × ℝ => z.2) (Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ A) μ := by
    refine Measure.integrableOn_of_bounded (M := 1) hfin.ne measurable_snd.aestronglyMeasurable ?_
    rw [ae_restrict_iff' (measurableSet_Ioc.prod hA)]
    exact Filter.Eventually.of_forall fun z hz => by
      rw [Real.norm_eq_abs]; exact (hsmall _ hz.2).le
  rw [hunion] at hint ⊢
  rw [setIntegral_union hdisj ((measurableSet_singleton _).prod hA)
    (hint.mono_set Set.subset_union_left) (hint.mono_set Set.subset_union_right)]
  ring
