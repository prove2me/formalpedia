-- Prove2me | solution 1 for Kyprianou.Ch05.dynkinLampertiDensityTestIntegralV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:55:26.882644+00:00
-- url     : https://prove2.me/submissions/c4886177-f1eb-43d0-9c67-a304791cd7c5

import Theorems.hex_4f.hex_69.Thm_Kyprianou_Ch05_dynkinLampertiDensityProbabilityV1
import Mathlib
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory Filter ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

/-- The Dynkin-Lamperti test integral equals integration under its probability measure. -/
theorem solution (alpha : Real) (ha : 0 < alpha) (hb : alpha < 1)
    (f : Real × Real → Real) (hf : IsBoundedContinuousTest f) :
    (∫ p, f p ∂(((volume.restrict (Ioi (0 : Real))).prod
      (volume.restrict (Ioc (0 : Real) 1))).withDensity
      (fun p : Real × Real => ENNReal.ofReal (dynkinLampertiDensity alpha p.1 p.2)))) = dynkinLampertiTestIntegral alpha f := by
  let nu := (volume.restrict (Ioi (0 : Real))).prod (volume.restrict (Ioc (0 : Real) 1))
  let k : Real × Real → Real := fun p => dynkinLampertiDensity alpha p.1 p.2
  let D := nu.withDensity (fun p => ENNReal.ofReal (k p))
  haveI : IsProbabilityMeasure D := dynkinLampertiDensityProbabilityV1 alpha ha hb
  have hk : Measurable k := by unfold k dynkinLampertiDensity; fun_prop
  have hnn : ∀ᵐ p ∂nu, 0 ≤ k p := by
    have hs : ∀ᵐ p ∂nu, p ∈ Ioi (0 : Real) ×ˢ Ioc (0 : Real) 1 := by
      dsimp [nu]
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioc)
    filter_upwards [hs] with p hp
    have hs : 0 ≤ Real.sin (Real.pi * alpha) :=
      (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ha)
        (by nlinarith [Real.pi_pos])).le
    exact mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg ha.le hs) Real.pi_pos.le)
      (Real.rpow_nonneg (sub_nonneg.mpr hp.2.2) _))
      (Real.rpow_nonneg (add_nonneg hp.2.1.le hp.1.le) _)
  have hm : Measurable (fun p => ENNReal.ofReal (k p)) := ENNReal.measurable_ofReal.comp hk
  have hlt : ∀ᵐ p ∂nu, ENNReal.ofReal (k p) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  obtain ⟨M,hM,hbound⟩ := hf.2
  have hi : Integrable f D := Integrable.of_bound hf.1.aestronglyMeasurable M
    (Eventually.of_forall fun p => by simpa only [Real.norm_eq_abs] using hbound p)
  have hi2 := (integrable_withDensity_iff_integrable_smul' hm hlt).mp hi
  have he : (fun p => (ENNReal.ofReal (k p)).toReal • f p) =ᵐ[nu] fun p => k p * f p := by
    filter_upwards [hnn] with p hp
    rw [ENNReal.toReal_ofReal hp,smul_eq_mul]
  have hi3 : Integrable (fun p => k p * f p) nu := hi2.congr he
  change (∫ p, f p ∂D) = _
  unfold D
  rw [integral_withDensity_eq_integral_toReal_smul hm hlt,
    integral_congr_ae he]
  dsimp [nu] at hi3 ⊢
  rw [integral_prod _ hi3]
  unfold dynkinLampertiTestIntegral
  simp only [k,restrict_Ico_eq_restrict_Ioc]
