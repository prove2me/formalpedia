-- Prove2me | solution 1 for GlobalTheory.T.weight_gap_delta_eq_antisymmetric
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:32:13.960492+00:00
-- url     : https://prove2.me/submissions/686ca162-d2a6-4bb5-b87c-2c48f590a65a

import Mathlib
import Definitions.hex_e8.hex_07.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_WeightGapDeltaEqAntisymmetric
import Mathlib
import Definitions.hex_74.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsChainFirst
import Definitions.hex_a2.hex_69.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_WeightGapDeltaEqAntisymmetricStatement
import Theorems.hex_26.hex_8b.Thm_GlobalTheory_CompanionTheory_Ar_Top_FlDeg_toWt_gapDelta_eq_antisymDelta


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.FlDeg
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ), PB.toWt (gapDelta Ψ N) = GroundTheory.Heights₂.Heights.antisymDelta Ψ N := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Top.FlDeg.toWt_gapDelta_eq_antisymDelta | exact GlobalTheory.CompanionTheory.Ar.Top.FlDeg.toWt_gapDelta_eq_antisymDelta | (intros; apply GlobalTheory.CompanionTheory.Ar.Top.FlDeg.toWt_gapDelta_eq_antisymDelta <;> assumption)
end _root_.GlobalTheory.T
