-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.PartialDerivEval.ev_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T08:28:32.199608+00:00
-- url     : https://prove2.me/submissions/670f3b96-09fe-45b8-8aa7-71577356d9d4

import Definitions.hex_42.hex_8b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieFB
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Theorems.hex_4f.hex_65.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_eq_alg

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
open Formalism.L2.FormalSeriesBounds.PartialDerivEval
variable {R : Type} [CommRing R] {d : ℕ}
variable {m n : ℕ} {a : Fin m → Pt R n d}
namespace Formalism.L2.FormalSeriesBounds.PartialDerivEval
theorem _root_.solution (ha : Z0 a) : ev a (0 : PS R m d) = 0 := by
  simp only [ev_eq_alg ha, map_zero]
end Formalism.L2.FormalSeriesBounds.PartialDerivEval
