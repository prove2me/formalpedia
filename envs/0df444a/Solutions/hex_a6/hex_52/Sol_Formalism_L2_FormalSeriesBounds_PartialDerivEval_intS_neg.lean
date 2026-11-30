-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.PartialDerivEval.intS_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T08:13:54.937139+00:00
-- url     : https://prove2.me/submissions/5b0a95e6-51ab-4066-8ba3-eafad7805064

import Definitions.hex_42.hex_8b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieFB
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Theorems.hex_ca.hex_49.Thm_Formalism_BaseCaseIdentities_OrdGE_neg
import Theorems.hex_ba.hex_0e.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_neg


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
theorem _root_.solution {f : MvPowerSeries τ C} (hf : IntS V f) : IntS V (-f) := fun μ => by
  rw [map_neg]; exact (hf μ).neg
end Formalism.L2.FormalSeriesBounds.PartialDerivEval
