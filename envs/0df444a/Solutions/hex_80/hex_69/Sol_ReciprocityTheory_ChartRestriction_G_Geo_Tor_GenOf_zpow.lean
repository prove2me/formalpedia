-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.GenOf.zpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:50:52.127338+00:00
-- url     : https://prove2.me/submissions/8983ad83-ff55-49d9-a1bc-43022d5bbbd0

import Definitions.hex_d9.hex_fa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_MixCore
import Definitions.hex_a8.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubicalLawRight
import Definitions.hex_44.hex_98.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsPullSnd
import Theorems.hex_dd.hex_3d.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_GenOf_congr
import Theorems.hex_98.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_GenOf_inv
import Theorems.hex_41.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_GenOf_pow
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {X Y Y' : Scheme.{0}} (M : LB X)
variable {M} {F F' : ∀ (U : Type) [CommGroup U], ((Y ⟶ X) → U) → U}
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GenOf
theorem _root_.solution (a : GenOf M F) (n : ℤ) : GenOf M fun U _ h => F U h ^ n := by
  cases n with
  | ofNat n => exact (a.pow n).congr fun U _ h => by simp
  | negSucc n => exact (a.pow (n + 1)).inv.congr fun U _ h => by simp [zpow_negSucc]
end GenOf
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
