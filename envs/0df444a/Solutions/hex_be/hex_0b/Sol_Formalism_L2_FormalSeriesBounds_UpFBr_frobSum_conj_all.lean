-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.UpFBr.frobSum_conj_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T05:35:54.822877+00:00
-- url     : https://prove2.me/submissions/d3cc6151-beb8-4a88-bb6c-2481d6141db4

import Definitions.hex_77.hex_73.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpF
import Definitions.hex_a7.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePFBMapSt
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_dc.hex_18.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpFBr
import Theorems.hex_da.hex_fe.Thm_Formalism_L2_FormalSeriesBounds_S4_frobSum_const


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
namespace Formalism.L2.FormalSeriesBounds.UpFBr
theorem _root_.solution {d : ℕ} {l : ℕ} (hl : 1 < l) (n j j' : ℕ) (q : ZMod d → ℕ) (hq : ∀ b, q b = j')
    (a : ZMod d) : S4.frobSum l q a = upB l (n + j) j' 0 := by
  rw [S4.frobSum_const hl j' q hq a]
  unfold upB
  ring
end Formalism.L2.FormalSeriesBounds.UpFBr
