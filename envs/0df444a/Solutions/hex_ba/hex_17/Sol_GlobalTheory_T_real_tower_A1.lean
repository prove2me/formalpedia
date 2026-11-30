-- Prove2me | solution 1 for GlobalTheory.T.real_tower_A1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:31:11.473236+00:00
-- url     : https://prove2.me/submissions/b44c84f5-ecf3-4103-a97a-41ad44ef836c

import Mathlib
import Definitions.hex_19.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerA1
import Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_ce.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerA1Statement
import Theorems.hex_48.hex_5c.Thm_GlobalTheory_CompanionTheory_Ar_Top_tower_A1_of_real_tower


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
theorem _root_.solution : PB.Inputs → ∀ II : IntersectionSystem, IsFullIntersectionSystem II → ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) (T : RootTower Ψ N) (R : RealTower T), R.Smooth → R.Flat → R.Pos → T.A1 := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Top.tower_A1_of_real_tower | exact GlobalTheory.CompanionTheory.Ar.Top.tower_A1_of_real_tower | (intros; apply GlobalTheory.CompanionTheory.Ar.Top.tower_A1_of_real_tower <;> assumption)
end _root_.GlobalTheory.T
