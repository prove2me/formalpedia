-- Prove2me | solution 1 for Kyprianou.Ch05.laplaceReverseZeroFiniteMeasureRatio
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T12:18:42.801075+00:00
-- url     : https://prove2.me/submissions/36d2c240-6fcf-47be-bf0d-3010d20a37fc

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.NormNum
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Theorems.hex_c8.hex_04.Thm_Kyprianou_Ch05_cumulativeMonotoneReal
import Theorems.hex_52.hex_b1.Thm_Kyprianou_Ch05_boundedCumulativeGlobalDoubling
import Theorems.hex_0f.hex_10.Thm_Kyprianou_Ch05_globalCumulativeRatioEnvelope
import Theorems.hex_59.hex_d0.Thm_Kyprianou_Ch05_laplacePolynomialEnvelopeIntegrable
import Theorems.hex_06.hex_56.Thm_Kyprianou_Ch05_laplaceCumulativeRatioLimit
import Theorems.hex_b6.hex_4a.Thm_Kyprianou_Ch05_laplaceScaledCumulativeRatio
open MeasureTheory Filter Set Kyprianou.Ch05
open scoped NNReal ENNReal
set_option autoImplicit false

/-- For a finite measure with a regularly varying cumulative function at zero, its scaled Laplace to cumulative ratio converges to Gamma(1+rho). -/
theorem solution (U : Measure Real) (rho : Real) (hrho : 0 ≤ rho)
    (hs : U (Iio 0) = 0) (hfin : U univ < ⊤)
    (hpos : ∀ᶠ x in nhdsWithin (0:Real) (Ioi 0), 0 < (U (Icc 0 x)).toReal)
    (hRatio : ∀ y : Real, 0 < y →
      Tendsto (fun x => (U (Icc 0 (x*y))).toReal/(U (Icc 0 x)).toReal)
        (nhdsWithin (0:Real) (Ioi 0)) (nhds (y^rho))) :
    Tendsto (fun x : Real => (positiveLaplace U (1/x)).toReal/(U (Icc 0 x)).toReal)
      (nhdsWithin (0:Real) (Ioi 0)) (nhds (Real.Gamma (1+rho))) := by
  let l := nhdsWithin (0:Real) (Ioi 0)
  let F : Real → Real := fun x => (U (Icc 0 x)).toReal
  have hf (a : Real) : U (Icc 0 a) < ⊤ :=
    lt_of_le_of_lt (measure_mono (subset_univ _)) hfin
  have hm : Monotone F := cumulativeMonotoneReal U hf
  have hd : Tendsto (fun x => F (2*x)/F x) l (nhds ((2:Real)^rho)) := by
    simpa only [mul_comm] using hRatio 2 (by norm_num)
  have hbound : ∃ M : Real, ∀ x : Real, F x ≤ M :=
    ⟨(U univ).toReal,fun x => ENNReal.toReal_mono hfin.ne (measure_mono (subset_univ _))⟩
  obtain ⟨p,hp,hpD⟩ := boundedCumulativeGlobalDoubling F rho hrho hm
    (fun _ => ENNReal.toReal_nonneg) hbound hpos hd
  let B : Real → Real := fun y => Real.exp (-y)*(1+(2*y)^p)
  have hB : IntegrableOn B (Ioi 0) := laplacePolynomialEnvelopeIntegrable p hp
  have he : ∀ᶠ x : Real in l, 0 < x := self_mem_nhdsWithin
  have hae : ∀ᶠ x : Real in l, ∀ᵐ y ∂volume.restrict (Ioi 0),
      ‖Real.exp (-y)*(F (x*y)/F x)‖ ≤ B y := by
    filter_upwards [he,hpos] with x hx hfx
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact globalCumulativeRatioEnvelope F p x y hp hx hy hfx hm
      (fun _ => ENNReal.toReal_nonneg) hpD
  have h := laplaceCumulativeRatioLimit F rho l hm.measurable hrho hRatio B hB hae
  apply h.congr'
  filter_upwards [hae,hpos,he] with x hxb hxp hx
  have hmeas : AEStronglyMeasurable (fun y => Real.exp (-y)*(F (x*y)/F x))
      (volume.restrict (Ioi 0)) :=
    ((Real.continuous_exp.measurable.comp measurable_neg).mul
      ((hm.measurable.comp (measurable_const.mul measurable_id)).div_const (F x))).aestronglyMeasurable
  have hi := (show Integrable B (volume.restrict (Ioi 0)) from hB).mono hmeas (hxb.mono fun y hy => hy.trans (le_abs_self (B y)))
  exact (laplaceScaledCumulativeRatio U hs hf x hx hxp hi).2.symm
