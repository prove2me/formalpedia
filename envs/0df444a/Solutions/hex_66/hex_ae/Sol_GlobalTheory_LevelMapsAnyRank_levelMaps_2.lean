-- Prove2me | solution 2 for GlobalTheory.LevelMapsAnyRank.levelMaps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T05:44:49.840785+00:00
-- url     : https://prove2.me/submissions/a213f7e8-0d90-4fb2-b98e-8317c5000536

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_bc.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabMapOfBaseEq
import Definitions.hex_b1.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsQProjOverOfIsIso
import Definitions.hex_be.hex_57.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModuliSchemeLevelMapsHeckePoints
import Definitions.hex_6b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelMapsRankZero
import Theorems.hex_29.hex_48.Thm_GlobalTheory_LevelMapsAnyRank_levelMaps_rank_zero
import Theorems.hex_e2.hex_ca.Thm_GlobalTheory_moduliScheme_levelMaps_heckePoints


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Models.RankZero
open GlobalTheory GlobalTheory.LevelMapsAnyRank
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
namespace GlobalTheory.LevelMapsAnyRank
theorem _root_.solution (D : Datum H) : ToroidalLevelCompatibility (H := H) (D := D) := by
  rcases Nat.eq_zero_or_pos (D.p + D.q) with h | h
  · exact levelMaps_rank_zero h
  · exact (GlobalTheory.moduliScheme_levelMaps_heckePoints.2 E H D h).1
end GlobalTheory.LevelMapsAnyRank
