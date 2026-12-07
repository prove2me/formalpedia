-- Prove2me | solution 1 for GlobalTheory.T.height_eq_of_full_intersection_system
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:48:47.696875+00:00
-- url     : https://prove2.me/submissions/c421b36c-003f-45cf-9bf6-3951f995f9e0

import Mathlib
import Definitions.hex_24.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightEqOfFullIntersectionSystem
import Definitions.hex_fa.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothHermCombLine
import Definitions.hex_c4.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightEqOfFullIntersectionSystemStatement
import Theorems.hex_53.hex_91.Thm_GlobalTheory_CompanionTheory_MixZ_heightEq_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.CompanionTheory.MixZ.PtDict → GlobalTheory.CompanionTheory.MixZ.CodimOne → GlobalTheory.CompanionTheory.MixZ.ExistsRat → GlobalTheory.CompanionTheory.MixZ.CycleOfRat → GlobalTheory.CompanionTheory.MixZ.ArchIntEq → GlobalTheory.CompanionTheory.MixZ.VertEq → GlobalTheory.CompanionTheory.MixZ.PtLen → GlobalTheory.CompanionTheory.MixZ.CurveInt → ReciprocityTheory.ChartRestriction.G.AI.I2.RatRStatement → ∀ II : ReciprocityTheory.ChartRestriction.G.Geo.IntersectionSystem, ReciprocityTheory.ChartRestriction.G.Geo.IsFullIntersectionSystem II → GlobalTheory.CompanionTheory.MixZ.HeightEq II := by
  first | exact @GlobalTheory.CompanionTheory.MixZ.heightEq_holds | exact GlobalTheory.CompanionTheory.MixZ.heightEq_holds | (intros; apply GlobalTheory.CompanionTheory.MixZ.heightEq_holds <;> assumption)
end _root_.GlobalTheory.T
