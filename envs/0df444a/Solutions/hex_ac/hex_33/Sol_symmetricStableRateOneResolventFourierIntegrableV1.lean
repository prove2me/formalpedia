-- Prove2me | solution 1 for symmetricStableRateOneResolventFourierIntegrableV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T19:50:52.197183+00:00
-- url     : https://prove2.me/submissions/94b789c0-fe82-4922-8c79-ca23a58f0338

import Mathlib
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    (α c : ℝ) (hα : 1 < α) (hc : 0 < c) :
    Integrable (fun θ : ℝ => ((1:ℂ)/(1+((c*|θ|^α:ℝ):ℂ))).re) volume := by

  let f (θ : ℝ) := (1+c*|θ|^α)⁻¹
  have he (θ : ℝ) : ((1:ℂ)/(1+((c*|θ|^α:ℝ):ℂ))).re = f θ := by
    dsimp [f]
    rw [one_div,← Complex.ofReal_one,← Complex.ofReal_add,← Complex.ofReal_inv,Complex.ofReal_re]
  simp_rw [he]
  have hpos (θ : ℝ) : 0 < 1+c*|θ|^α :=
    lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (mul_nonneg hc.le (Real.rpow_nonneg (abs_nonneg _) _)))
  have hcont : Continuous f := by
    apply Continuous.inv₀
    · have hh : Continuous (fun θ : ℝ => |θ|^α) :=
        continuous_abs.rpow_const (fun θ => Or.inr (by linarith))
      exact continuous_const.add (continuous_const.mul hh)
    · exact fun θ => (hpos θ).ne'
  have htail : IntegrableOn f (Ioi (1:ℝ)) volume := by
    have hb : IntegrableOn (fun θ : ℝ => c⁻¹ * θ ^ (-α)) (Ioi (1:ℝ)) volume :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -α < -1) zero_lt_one).const_mul _
    refine Integrable.mono' hb hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with θ hθ
    change 1 < θ at hθ
    have ht : 0 < θ := lt_trans zero_lt_one hθ
    have hp : 0 < c*θ^α := mul_pos hc (Real.rpow_pos_of_pos ht _)
    rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (hpos θ).le)]
    change (1+c*|θ|^α)⁻¹ ≤ c⁻¹ * θ^(-α)
    rw [abs_of_pos ht,Real.rpow_neg ht.le,← mul_inv]
    exact inv_anti₀ hp (le_add_of_nonneg_left zero_le_one)
  have hneg' : IntegrableOn (f ∘ Neg.neg) ((Neg.neg : ℝ → ℝ) ⁻¹' Ioi (1:ℝ)) volume :=
    (MeasurePreserving.integrableOn_comp_preimage (Measure.measurePreserving_neg _)
      (Homeomorph.neg ℝ).measurableEmbedding).2 htail
  have hneg : IntegrableOn f (Iio (-1:ℝ)) volume := by
    have hset : (Neg.neg : ℝ → ℝ) ⁻¹' Ioi (1:ℝ) = Iio (-1:ℝ) := by
      apply Set.ext; intro θ
      change 1 < -θ ↔ θ < -1
      constructor <;> intro h <;> linarith
    have hfeq : (f ∘ Neg.neg) = f := by funext θ; simp [f]
    simpa only [hset,hfeq] using hneg'
  have hi : IntegrableOn f (Icc (-1:ℝ) 1) volume :=
    hcont.continuousOn.integrableOn_compact isCompact_Icc
  have hu : Iio (-1:ℝ) ∪ Icc (-1) 1 ∪ Ioi 1 = univ := by
    apply eq_univ_of_forall
    intro θ
    rcases lt_trichotomy θ (-1) with h|h|h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (by simp [h]))
    · by_cases ht : θ ≤ 1
      · exact Or.inl (Or.inr ⟨h.le,ht⟩)
      · exact Or.inr (lt_of_not_ge ht)
  rw [← integrableOn_univ,← hu]
  exact (hneg.union hi).union htail
