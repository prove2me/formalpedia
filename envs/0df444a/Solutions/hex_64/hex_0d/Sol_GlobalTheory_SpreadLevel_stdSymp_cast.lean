-- Prove2me | solution 1 for GlobalTheory.SpreadLevel.stdSymp_cast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:29:57.592504+00:00
-- url     : https://prove2.me/submissions/6838a7df-4544-4271-b6cb-aada5b665265

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_17.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_RigGen
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_cc.hex_68.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_OverPointsExtOfInjective
import Definitions.hex_4c.hex_44.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_WeilIsGrpPullbackIff
import Definitions.hex_bf.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsLevelStructureOfGenericOfFibrewiseIndep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.SpreadLevel
namespace GlobalTheory.SpreadLevel
theorem _root_.solution {g g' : ℕ} (h : g = g') (i j : Fin (2 * g)) (i' j' : Fin (2 * g')) (hi : (i' : ℕ) = i)
    (hj : (j' : ℕ) = j) : stdSymp g' i' j' = stdSymp g i j := by
  subst h
  rw [Fin.ext hi, Fin.ext hj]
end GlobalTheory.SpreadLevel
