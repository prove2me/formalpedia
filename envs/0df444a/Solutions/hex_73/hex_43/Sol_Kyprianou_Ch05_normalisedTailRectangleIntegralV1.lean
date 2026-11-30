-- Prove2me | solution 1 for Kyprianou.Ch05.normalisedTailRectangleIntegralV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T18:01:50.916165+00:00
-- url     : https://prove2.me/submissions/3425a56b-a198-4a75-976b-1e69a10234f1

import Theorems.hex_01.hex_a5.Thm_Kyprianou_Ch05_scaledTailRectangleKernelV1
import Theorems.hex_d3.hex_78.Thm_Kyprianou_Ch05_positiveTailFiniteFromLevyIntegrabilityV1
import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05
/-- Normalised tail and scaled potential integral reproduces the rectangle kernel. -/
theorem solution (U Pi : Measure Real) (x a b c k : Real)
    (hx : 0 < x) (ha : 0 < a) (hb : 0 < b) (hbc : b < c) (hc : c < 1)
    (hk : 0 < k)
    (hPi : (∫⁻ z in Ioi (0 : Real), ENNReal.ofReal (min 1 z) ∂Pi) < ⊤) :
    (jumpPotentialKernel U Pi x (Ioi (a*x)) (Ico (b*x) (c*x))).toReal =
      ∫ z in Ioc (1-c) (1-b), (Pi (Ioi ((1+a-z)*x))).toReal/k
        ∂(ENNReal.ofReal k • Measure.map (fun v : Real => v/x) U) := by
  let V := Ioc ((1-c)*x) ((1-b)*x)
  let f : Real → ENNReal := fun v => Pi (Ioi ((1+a)*x-v))
  have hf : Measurable f := Monotone.measurable (fun v w hvw =>
    measure_mono (Ioi_subset_Ioi (by linarith)))
  have hft : ∀ᵐ v ∂U.restrict V, f v ≠ ⊤ := by
    filter_upwards [ae_restrict_mem (μ := U) (show MeasurableSet V from measurableSet_Ioc)] with v hv
    apply ne_of_lt (positiveTailFiniteFromLevyIntegrabilityV1 Pi hPi _ ?_)
    dsimp [V] at hv
    nlinarith [hv.2,mul_pos ha hx,mul_pos hb hx]
  have he : (fun v : Real => v/x) ⁻¹' Ioc (1-c) (1-b) = V := by
    ext v
    change 1-c < v/x ∧ v/x ≤ 1-b ↔ (1-c)*x < v ∧ v ≤ (1-b)*x
    rw [lt_div_iff₀ hx,div_le_iff₀ hx]
  rw [scaledTailRectangleKernelV1 U Pi x a b c hx ha hb hbc hc]
  change (∫⁻ v in V, f v ∂U).toReal = _
  have hL : (∫⁻ v in V, f v ∂U).toReal = ∫ v in V, (f v).toReal ∂U := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
      hf.ennreal_toReal.aestronglyMeasurable]
    congr 1
    apply lintegral_congr_ae
    filter_upwards [hft] with v hv
    exact (ENNReal.ofReal_toReal hv).symm
  rw [hL,Measure.restrict_smul,integral_smul_measure,ENNReal.toReal_ofReal hk.le,smul_eq_mul]
  have hm : Measurable (fun z : Real => (Pi (Ioi ((1+a-z)*x))).toReal/k) := by
    apply Measurable.div _ measurable_const
    apply Measurable.ennreal_toReal
    exact Monotone.measurable fun u v huv =>
      measure_mono (Ioi_subset_Ioi (by nlinarith))
  rw [setIntegral_map measurableSet_Ioc hm.aestronglyMeasurable (by fun_prop),he]
  simp_rw [show ∀ v : Real, (1+a-v/x)*x = (1+a)*x-v by
    intro v; field_simp [hx.ne'] <;> ring]
  rw [integral_div]
  change _ = k * ((∫ v in V, (f v).toReal ∂U) / k)
  field_simp [hk.ne']
