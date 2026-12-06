-- Prove2me | solution 2 for GlobalTheory.T.flag_height_test_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T22:22:24.429857+00:00
-- url     : https://prove2.me/submissions/93fd47df-fc9e-44dc-b2a8-1a4f37a5bd3f

import Mathlib
import Definitions.hex_ea.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagHeightTestBound
import Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_a9.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagHeightTestBoundStatement
import Theorems.hex_5f.hex_41.Thm_GlobalTheory_CompanionTheory_Ar_Top_HhTestProof_hhTestBound_hhFl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GroundTheory.Heights₂.Heights.LowerBoundFree.GrassmannianHeightZTwo.Statement → PB.Inputs → ∀ II : IntersectionSystem, IsFullIntersectionSystem II → ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) [Nonempty Ψ] (j : ℕ), 1 ≤ j → j < N → HhTestBound j (hhFl Ψ N II) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Top.HhTestProof.hhTestBound_hhFl | exact GlobalTheory.CompanionTheory.Ar.Top.HhTestProof.hhTestBound_hhFl | (intros; apply GlobalTheory.CompanionTheory.Ar.Top.HhTestProof.hhTestBound_hhFl <;> assumption)
end _root_.GlobalTheory.T
