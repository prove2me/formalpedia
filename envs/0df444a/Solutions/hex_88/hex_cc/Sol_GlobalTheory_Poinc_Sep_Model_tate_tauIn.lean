-- Prove2me | solution 1 for GlobalTheory.Poinc.Sep.Model.tate_tauIn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:07:49.570666+00:00
-- url     : https://prove2.me/submissions/f26b6c10-3d4f-48c9-b4dd-2b158379f204

import Mathlib
import Definitions.hex_48.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FromBase
import Definitions.hex_ef.hex_94.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMonomialTauOfTauIn
import Theorems.hex_00.hex_cb.Thm_GlobalTheory_Poinc_Sep_Model_exists_tauIn
import Theorems.hex_03.hex_76.Thm_GlobalTheory_PolDeg_Wit_tate_isMonomialTau


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Sep GlobalTheory.Poinc.Sep.Model
variable {V : Type} [CommRing V] [IsDomain V]
namespace GlobalTheory.Poinc.Sep.Model
theorem _root_.solution (k : ℤ) :
    ∃ τ₀ : Gens (Wit.tate k), TauIn (Wit.tate k) τ₀ ![PowerSeries.X] ![k • mulForm] :=
  exists_tauIn (Wit.tate_isMonomialTau k)
end GlobalTheory.Poinc.Sep.Model
