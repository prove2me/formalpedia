-- Prove2me | solution 1 for Formalism.L2.SG.WuDecayPf.normInf_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:01:41.527786+00:00
-- url     : https://prove2.me/submissions/7c886a53-4358-4a7a-a283-0606929d3ce0

import Mathlib
import Definitions.hex_a1.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_WuDecay
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
import Theorems.hex_65.hex_6c.Thm_Formalism_L2_SG_WuDecayPf_opn_continuous

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.WuDecay
open scoped InnerProductSpace ENNReal NNReal
open Matrix
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.WuDecayPf
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.WuDecayPf
theorem _root_.solution : Continuous (normInf X) := by
  unfold normInf
  exact continuous_finsetProd _ fun v _ =>
    opn_continuous.comp ((Units.continuous_val.comp continuous_subtype_val).comp (continuous_apply v))
end Formalism.L2.SG.WuDecayPf
