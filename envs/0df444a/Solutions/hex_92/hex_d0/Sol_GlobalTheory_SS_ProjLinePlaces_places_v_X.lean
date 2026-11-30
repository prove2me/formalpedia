-- Prove2me | solution 1 for GlobalTheory.SS.ProjLinePlaces.places_v_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:38:55.797339+00:00
-- url     : https://prove2.me/submissions/46ec178f-1a17-4380-addf-5637d6264cd5

import Mathlib
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_16.hex_36.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NotFrobGUnitRat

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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.SS GlobalTheory.SS.ProjLinePlaces
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.AbLaw IsDedekindDomain Polynomial WithZero
open scoped Classical
variable (k : Type) [Field k]
namespace GlobalTheory.SS.ProjLinePlaces
theorem _root_.solution : (places k).v none (Units.mk0 RatFunc.X RatFunc.X_ne_zero) = -1 := by
  have := ord_none k (X_ne_zero (R := k))
  simpa [places] using this
end GlobalTheory.SS.ProjLinePlaces
