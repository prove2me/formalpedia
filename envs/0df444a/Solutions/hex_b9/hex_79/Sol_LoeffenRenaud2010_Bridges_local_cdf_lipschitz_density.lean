-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.local_cdf_lipschitz_density
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T15:47:30.070553+00:00
-- url     : https://prove2.me/submissions/278554d8-716b-44a0-a53e-f326b2d53874

import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution (ν : Measure ℝ) (G : ℝ → ℝ) (a b : ℝ) (hab : a < b)
    (hfin : ν (Ico a b) < ⊤)
    (hM : MonotoneOn G (Icc a b))
    (hAC : AbsolutelyContinuousOnInterval G a b)
    (hMass : ∀ u v, a ≤ u → v ≤ b → u < v →
      ν (Ico u v)=ENNReal.ofReal (G v-G u)) :
    ν.restrict (Ico a b) ≪ (volume : Measure ℝ) := by
  let μ := ν.restrict (Ico a b)
  let d := fun t => ENNReal.ofReal (deriv G t)
  let ρ := ((volume : Measure ℝ).restrict (Ico a b)).withDensity d
  have E : μ = ρ := by
    refine Measure.ext_of_Ico' _ _ (fun u v huv => ?_) (fun u v huv => ?_)
    · exact ((measure_mono (subset_univ (Ico u v))).trans_lt
        (by simpa only [μ,Measure.restrict_apply_univ] using hfin)).ne
    · let c := max u a
      let e := min v b
      have hset : Ico u v ∩ Ico a b = Ico c e := by
        ext t
        simp only [c,e,mem_inter_iff,mem_Ico,max_le_iff,lt_min_iff]
        tauto
      have hμ : μ (Ico u v) = ν (Ico c e) := by
        change (ν.restrict (Ico a b)) (Ico u v)=_
        rw [Measure.restrict_apply measurableSet_Ico,hset]
      have hρ : ρ (Ico u v) = ∫⁻ y in Ico c e, d y := by
        change ((volume.restrict (Ico a b)).withDensity d) (Ico u v)=_
        rw [withDensity_apply _ measurableSet_Ico,
          Measure.restrict_restrict measurableSet_Ico,hset]
      rw [hμ,hρ]
      by_cases hce : c < e
      · have hc : a ≤ c := le_max_right _ _
        have he : e ≤ b := min_le_right _ _
        have hceAC := hAC.mono (by
          rw [uIcc_of_le hce.le,uIcc_of_le hab.le]
          exact Icc_subset_Icc hc he)
        have hi : IntegrableOn (deriv G) (Ico c e) := by
          change Integrable (deriv G) (volume.restrict (Ico c e))
          rw [Measure.restrict_congr_set (μ := (volume : Measure ℝ)) Ico_ae_eq_Ioc]
          exact hceAC.intervalIntegrable_deriv.1
        have hNN : ∀ᵐ y ∂((volume : Measure ℝ).restrict (Ico c e)), 0 ≤ deriv G y := by
          rw [Measure.restrict_congr_set (μ := (volume : Measure ℝ)) Ico_ae_eq_Ioc,
            Measure.restrict_congr_set (μ := (volume : Measure ℝ)) Ioo_ae_eq_Ioc.symm]
          filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with y hy
          have ha : a < y := hc.trans_lt hy.1
          have hb : y < b := hy.2.trans_le he
          rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ha hb)]
          exact hM.derivWithin_nonneg
        rw [hMass c e hc he hce,← ofReal_integral_eq_lintegral_ofReal hi hNN,
          integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le hce.le,hceAC.integral_deriv_eq_sub]
      · rw [Ico_eq_empty_of_le (le_of_not_gt hce),measure_empty,setLIntegral_empty]
  change μ ≪ (volume : Measure ℝ)
  rw [E]
  exact (withDensity_absolutelyContinuous _ _).trans (Measure.restrict_le_self.absolutelyContinuous)
