-- Prove2me | solution 1 for CompanionTheory.Zuck.zuckDualT_thrS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T14:05:30.022136+00:00
-- url     : https://prove2.me/submissions/7aa4ffc0-c2da-47b0-bb57-97dfbea47572

import Definitions.hex_41.hex_c9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_TensorProductsG2_FormalDegreeConstantDiscrete
import Definitions.hex_0a.hex_93.Def_CompanionTheory_AutomorphicTheory_SchurLimitBounds_ZuckermanDuality_ZuckDualTOfZuckDual
import Definitions.hex_c6.hex_c1.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_ZuckDualTThrS
import Theorems.hex_ae.hex_53.Thm_ReciprocityTheory_ChartRestriction_DS_G2_zuckerman_dual_tensor_exists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.Zuck
namespace CompanionTheory.Zuck
theorem _root_.solution : CompanionTheory.LimBd.Main.ZuckDualT fun _ ε => ReciprocityTheory.ChartRestriction.DS.G2.thrS ε := by
  intro n ε μ H _ _ _ σ hμ hσ h hg hlt
  obtain ⟨X, -⟩ := ReciprocityTheory.ChartRestriction.DS.G2.zuckerman_dual_tensor_exists n ε μ H σ hμ hσ h hg hlt
  exact ⟨X⟩
end CompanionTheory.Zuck
