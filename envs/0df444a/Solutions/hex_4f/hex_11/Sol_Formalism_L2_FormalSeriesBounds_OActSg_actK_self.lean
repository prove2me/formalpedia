-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.OActSg.actK_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:05:53.80697+00:00
-- url     : https://prove2.me/submissions/c3a166d7-57fe-4d19-95f3-741632dbd718

import Definitions.hex_2e.hex_82.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOActLog
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_77.hex_9c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOActSg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.OActSg
open PartialDerivEval LogEx OActLog
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
namespace Formalism.L2.FormalSeriesBounds.OActSg
theorem _root_.solution (B : FB C dd O) (a : O) : B.actK C a = B.A.act a := by
  funext i
  simp [FB.actK, Algebra.algebraMap_self]
end Formalism.L2.FormalSeriesBounds.OActSg
