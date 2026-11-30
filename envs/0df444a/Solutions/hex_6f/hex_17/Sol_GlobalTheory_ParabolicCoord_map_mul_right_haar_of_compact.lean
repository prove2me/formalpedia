-- Prove2me | solution 1 for GlobalTheory.ParabolicCoord.map_mul_right_haar_of_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:49:31.007353+00:00
-- url     : https://prove2.me/submissions/99034961-3309-4d54-890a-fc515b65c9de

import Mathlib
import Definitions.hex_cb.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordMeasure
import Definitions.hex_be.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactTorusQuotientUnfolding

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.ParabolicCoord
namespace GlobalTheory.ParabolicCoord
theorem _root_.solution {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [SecondCountableTopology K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
    (μK : Measure K) [μK.IsHaarMeasure] (k : K) :
    μK.map (fun x => x * k) = μK := by
  haveI : (μK.map (· * k)).IsHaarMeasure := Measure.isHaarMeasure_map_mul_right μK k
  set C : ℝ≥0 := Measure.haarScalarFactor (μK.map (· * k)) μK
  have hC : μK.map (· * k) = C • μK := Measure.isMulLeftInvariant_eq_smul _ _
  have hmeas : Measurable (fun x : K => x * k) := measurable_mul_const k
  suffices h1 : C = 1 by rw [hC, h1, one_smul]
  have h2 : C * μK Set.univ = 1 * μK Set.univ := by
    rw [one_mul, ← smul_eq_mul, ← ENNReal.smul_def, ← Measure.smul_apply, ← hC,
      Measure.map_apply hmeas .univ, Set.preimage_univ]
  rwa [ENNReal.mul_left_inj (NeZero.ne _) (measure_ne_top _ _), ENNReal.coe_eq_one] at h2
end GlobalTheory.ParabolicCoord
