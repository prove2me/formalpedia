-- Prove2me | solution 2 for Formalism.L2.FormalSeriesBounds.map_self
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:59:20.56778+00:00
-- url     : https://prove2.me/submissions/b8cb4c8c-cb6f-4664-9e12-07a583cd7b4d

import Definitions.hex_15.hex_95.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieCartFB
import Definitions.hex_0a.hex_64.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePHStab
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C]
variable [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
theorem solution {σ : Type} (F : MvPowerSeries σ C) : MvPowerSeries.map (algebraMap C C) F = F := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | (ext; simp) | simp | ring | omega
