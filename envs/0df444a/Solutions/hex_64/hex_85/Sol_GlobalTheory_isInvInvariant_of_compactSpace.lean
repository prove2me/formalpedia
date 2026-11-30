-- Prove2me | solution 1 for GlobalTheory.isInvInvariant_of_compactSpace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T04:41:04.013306+00:00
-- url     : https://prove2.me/submissions/ee6fe401-0445-4f88-ac62-92fc5dffe1d5

import Mathlib
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Theorems.hex_17.hex_5e.Thm_GlobalTheory_eq_smul_haarProb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory MeasureTheory.Measure
open scoped InnerProductSpace ComplexConjugate
open GlobalTheory
variable (K : Type*) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
variable {K}
namespace GlobalTheory
theorem _root_.solution (μ : Measure K) [μ.IsHaarMeasure] :
    μ.IsInvInvariant := by
  refine ⟨?_⟩
  rw [eq_smul_haarProb μ, Measure.inv, Measure.map_smul, map_inv_eq_self]
end GlobalTheory
