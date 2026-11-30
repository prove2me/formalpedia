-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.PartialDerivEval.intS_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T08:03:48.757355+00:00
-- url     : https://prove2.me/submissions/9ca80604-3dfb-43f1-8c66-f7c5bfcc02f3

import Definitions.hex_42.hex_8b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieFB
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Theorems.hex_06.hex_48.Thm_Formalism_BaseCaseIdentities_OrdGE_zero
import Theorems.hex_56.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_zero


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
variable {C : Type} [Field C] {V : VF C} {τ : Type}
namespace Formalism.L2.FormalSeriesBounds.PartialDerivEval
theorem _root_.solution : IntS V (0 : MvPowerSeries τ C) := fun μ => by rw [map_zero]; exact VF.Ge.zero 0
end Formalism.L2.FormalSeriesBounds.PartialDerivEval
