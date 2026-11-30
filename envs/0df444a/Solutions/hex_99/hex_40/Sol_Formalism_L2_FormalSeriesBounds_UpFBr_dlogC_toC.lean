-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.UpFBr.dlogC_toC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:01:23.474845+00:00
-- url     : https://prove2.me/submissions/f1fd562d-e48b-41f1-b62b-91940696d266

import Definitions.hex_77.hex_73.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpF
import Definitions.hex_a7.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePFBMapSt
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_dc.hex_18.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpFBr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.UpFBr
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ CharacteristicFromRanks ValuationFitting
open ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF (IsCh dl res HasAF)
variable {C : Type} [Field C] [CharZero C] {V : VF C} {OE : Type} [CommRing OE] [StarRing OE] {dd : ℕ}
variable {R : Type} [CommRing R] [Algebra R C]
namespace Formalism.L2.FormalSeriesBounds.UpFBr
theorem _root_.solution (u : PS R 1 dd) (i : Fin dd) : dlogC (toC u) i = algebraMap R C (dl u i) := by
  unfold dlogC dl
  rw [MvPowerSeries.coeff_map]
end Formalism.L2.FormalSeriesBounds.UpFBr
