-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.OAct.em_flip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:21:08.688315+00:00
-- url     : https://prove2.me/submissions/c2036cf5-c7fd-4cd6-8fbd-bd78210096b5

import Definitions.hex_77.hex_9c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOActSg
import Definitions.hex_99.hex_5b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTAvg
import Definitions.hex_05.hex_aa.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOAct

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
open Formalism.L2.FormalSeriesBounds.OAct
open PartialDerivEval LogEx OActLog OActSg
variable {C : Type} [Field C]
variable {dd : ℕ}
variable [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O]
namespace Formalism.L2.FormalSeriesBounds.OAct
theorem _root_.solution {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {Y : FBChart C V O dd} (p : PairData Y d I)
    (g : Fin 2) (a : ZMod d) (α : O) : p.em (1 - g) a (star α) = p.em g a α := by
  fin_cases g
  · simp [p.em_conj]
  · simp [p.em_conj]
end Formalism.L2.FormalSeriesBounds.OAct
