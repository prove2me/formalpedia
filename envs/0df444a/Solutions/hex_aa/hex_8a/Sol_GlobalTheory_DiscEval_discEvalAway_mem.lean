-- Prove2me | solution 1 for GlobalTheory.DiscEval.discEvalAway_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T15:18:15.380863+00:00
-- url     : https://prove2.me/submissions/9b8a16cc-befa-435d-b6bc-f885193946f6

import Mathlib
import Definitions.hex_9c.hex_ff.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_Rationality_FinCorePf
import Definitions.hex_ee.hex_e2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_Rationality_BasisChangePf
import Definitions.hex_7b.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsUnitEvalOfMapResidueNeZero
import Definitions.hex_14.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ResidueNormValuationSubringEqZeroIff
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_69.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_SummableNormBoundedSeries
import Definitions.hex_05.hex_48.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_BoundedOnFramesIffIntegralOnFrames
import Theorems.hex_70.hex_c2.Thm_GlobalTheory_DiscEval_discEval_mem
import Theorems.hex_d3.hex_9e.Thm_GlobalTheory_DiscEval_exists_mul_eq
import Theorems.hex_0e.hex_1d.Thm_GlobalTheory_DiscEval_discEvalAway_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.DiscEval
open Filter Topology IsLocalRing
open scoped PowerSeries LaurentSeries
variable {K : Type*} {O : Type*} [CommRing O] (π : O)
  (A : Type*) [CommRing A] [Algebra O⟦X⟧ A]
  [IsLocalization.Away (PowerSeries.C π * PowerSeries.X : O⟦X⟧) A]
variable [NormedField K] [CompleteSpace K] (i : O →+* K) (hi : ∀ x, ‖i x‖ ≤ 1) (hπ : i π ≠ 0)
  {t : K} (ht0 : t ≠ 0) (ht : ‖t‖ < 1)
variable {π A}
namespace GlobalTheory.DiscEval
theorem _root_.solution {B : Subfield K} (hB : IsClosed (B : Set K)) (hiB : ∀ x, i x ∈ B)
    (htB : t ∈ B) (f : A) : discEvalAway π A i hi hπ ht0 ht f ∈ B := by
  obtain ⟨a, b, f₀, h⟩ := exists_mul_eq π A f
  rw [discEvalAway_eq i hi hπ ht0 ht h]
  exact B.mul_mem (B.mul_mem (B.pow_mem (B.inv_mem (hiB π)) a) (B.pow_mem (B.inv_mem htB) b))
    (discEval_mem i hi ht (B := B.toSubring) hB hiB htB f₀)
end GlobalTheory.DiscEval
