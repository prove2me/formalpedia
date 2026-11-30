-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.StartSelf.le_pow_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:58:38.214147+00:00
-- url     : https://prove2.me/submissions/759f0792-0ab8-4cf7-9b63-8fc892cce70a

import Definitions.hex_5b.hex_31.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTSelfEx
import Definitions.hex_11.hex_12.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePProjFB
import Definitions.hex_31.hex_f9.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLSmallMain
import Definitions.hex_2e.hex_82.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOActLog
import Definitions.hex_f6.hex_73.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePCartSelfSt
import Definitions.hex_c2.hex_d8.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePAllStart
import Definitions.hex_3b.hex_94.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePStartSelf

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
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ RowTiePE0 RowTiePProj
open Formalism.L2.FormalSeriesBounds.StartSelf
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd d : ℕ}
namespace Formalism.L2.FormalSeriesBounds.StartSelf
theorem _root_.solution {l : ℕ} (hl : 2 ≤ l) : ∀ n : ℕ, n + 1 ≤ l ^ (n + 1)
  | 0 => by simpa using (by omega : 1 ≤ l)
  | n + 1 => by
    have ih := solution hl n
    rw [pow_succ]
    nlinarith
end Formalism.L2.FormalSeriesBounds.StartSelf
