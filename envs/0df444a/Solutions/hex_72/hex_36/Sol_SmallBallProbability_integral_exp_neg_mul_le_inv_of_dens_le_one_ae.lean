-- Prove2me | solution 1 for SmallBallProbability.integral_exp_neg_mul_le_inv_of_dens_le_one_ae
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:05:32.99614+00:00
-- url     : https://prove2.me/submissions/6a31b066-9eaa-4277-a376-4424c45727ef

import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Density
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.ExpDecay
import Definitions.hex_7d.hex_dc.Def_SLT_SmallBallProb
import Theorems.hex_2a.hex_36.Thm_SmallBallProbability_integral_exp_neg_mul_Ioi_zero

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
open SmallBallProbability
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
namespace SmallBallProbability
theorem _root_.solution
    {f : ℝ → ℝ≥0∞} (hf_meas : Measurable f)
    (hf_le : ∀ᵐ x ∂volume, f x ≤ 1)
    (hf_supp : ∀ᵐ x ∂volume, x < 0 → f x = 0)
    (t : ℝ) (ht : 0 < t) :
    ∫ x : ℝ, (f x).toReal * exp (-t * x) ≤ 1 / t := by
  -- The integrand is bounded a.e. by exp(-tx) on [0, ∞) and is 0 a.e. on (-∞, 0)
  have h_nonneg : ∀ x, 0 ≤ (f x).toReal * exp (-t * x) := fun x =>
    mul_nonneg ENNReal.toReal_nonneg (exp_pos _).le
  have h_bound_ae : ∀ᵐ x ∂volume, (f x).toReal * exp (-t * x) ≤ exp (-t * x) := by
    filter_upwards [hf_le] with x hfx
    calc (f x).toReal * exp (-t * x)
        ≤ 1 * exp (-t * x) := by
          apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
          have h1 : (f x).toReal ≤ (1 : ℝ≥0∞).toReal :=
            ENNReal.toReal_mono (by norm_num : (1 : ℝ≥0∞) ≠ ⊤) hfx
          simp at h1
          exact h1
      _ = exp (-t * x) := one_mul _
  have h_zero_ae : ∀ᵐ x ∂(volume.restrict (Iio 0)), (f x).toReal * exp (-t * x) = 0 := by
    rw [ae_restrict_iff' measurableSet_Iio]
    filter_upwards [hf_supp] with x hfx hx_mem
    simp [hfx (mem_Iio.mp hx_mem)]
  -- Integrability
  have h_int : Integrable (fun x => (f x).toReal * exp (-t * x)) volume := by
    rw [← integrableOn_univ, ← Iio_union_Ici (a := (0 : ℝ)), integrableOn_union]
    constructor
    · -- On Iio 0: the function is 0 a.e.
      exact integrableOn_zero.congr (Filter.EventuallyEq.symm h_zero_ae)
    · -- On Ici 0: bounded by exp(-tx)
      have hf_aesm : AEStronglyMeasurable (fun x => (f x).toReal * exp (-t * x))
          (volume.restrict (Ici 0)) :=
        (hf_meas.ennreal_toReal.mul
          (measurable_exp.comp (measurable_const.mul measurable_id))).aestronglyMeasurable
      have h_exp_int_Ici : IntegrableOn (fun x => exp (-t * x)) (Ici 0) volume := by
        rw [show Ici (0 : ℝ) = Ioi 0 ∪ {0} by ext; simp [le_iff_lt_or_eq, eq_comm]]
        exact (exp_neg_integrableOn_Ioi 0 ht).union (integrableOn_singleton (hx := by simp))
      refine Integrable.mono' h_exp_int_Ici hf_aesm ?_
      filter_upwards [ae_restrict_of_ae h_bound_ae] with x hx
      simp only [norm_of_nonneg (h_nonneg x)]
      exact hx
  -- The integral on Iio 0 is 0
  have h_iio_zero : ∫ x in Iio 0, (f x).toReal * exp (-t * x) = 0 := by
    have h_ae' : ∀ᵐ x ∂volume, x ∈ Iio 0 → (f x).toReal * exp (-t * x) = 0 := by
      rw [← ae_restrict_iff' measurableSet_Iio]
      exact h_zero_ae
    exact setIntegral_eq_zero_of_ae_eq_zero h_ae'
  -- The full integral equals the integral on Ici 0
  have h_split : ∫ x, (f x).toReal * exp (-t * x) ∂volume =
      ∫ x in Iio 0, (f x).toReal * exp (-t * x) ∂volume +
      ∫ x in Ici 0, (f x).toReal * exp (-t * x) ∂volume := by
    have h_univ : (Set.univ : Set ℝ) = Iio 0 ∪ Ici 0 := by ext; simp
    conv_lhs => rw [← setIntegral_univ (μ := volume), h_univ]
    exact setIntegral_union (Iio_disjoint_Ici (le_refl (0 : ℝ))) measurableSet_Ici
      h_int.integrableOn h_int.integrableOn
  have h_eq_Ici : ∫ x, (f x).toReal * exp (-t * x) = ∫ x in Ici 0, (f x).toReal * exp (-t * x) := by
    simp_rw [show ∀ x, -t * x = -(t * x) by intro; ring] at h_split h_iio_zero ⊢
    linarith [h_split, h_iio_zero]
  calc ∫ x, (f x).toReal * exp (-t * x)
      = ∫ x in Ici 0, (f x).toReal * exp (-t * x) := h_eq_Ici
    _ ≤ ∫ x in Ici 0, exp (-t * x) := by
        have h_exp_int_Ici : IntegrableOn (fun x => exp (-t * x)) (Ici 0) volume := by
          rw [show Ici (0 : ℝ) = Ioi 0 ∪ {0} by ext; simp [le_iff_lt_or_eq, eq_comm]]
          exact (exp_neg_integrableOn_Ioi 0 ht).union (integrableOn_singleton (hx := by simp))
        exact setIntegral_mono_ae h_int.integrableOn h_exp_int_Ici h_bound_ae
    _ = ∫ x in Ioi 0, exp (-t * x) := by
        have h_eq : Ici (0 : ℝ) = Ioi 0 ∪ {0} := by ext; simp [le_iff_lt_or_eq, eq_comm]
        rw [h_eq]
        have h_sing : IntegrableOn (fun x => exp (-t * x)) {0} volume :=
          integrableOn_singleton (hx := by simp)
        rw [setIntegral_union (disjoint_singleton_right.mpr Set.self_notMem_Ioi)
          (measurableSet_singleton 0) (exp_neg_integrableOn_Ioi 0 ht) h_sing]
        simp
    _ = 1 / t := integral_exp_neg_mul_Ioi_zero t ht
end SmallBallProbability
