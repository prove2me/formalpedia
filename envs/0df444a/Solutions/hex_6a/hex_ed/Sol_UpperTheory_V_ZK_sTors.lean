-- Prove2me | solution 1 for UpperTheory.V.ZK.sTors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:56:51.995137+00:00
-- url     : https://prove2.me/submissions/f95499c1-fae2-4d97-8966-82f77db250bf

import Definitions.hex_e1.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LemmaKOfSteps
import Definitions.hex_71.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Assembly
import Definitions.hex_d6.hex_26.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_ExponentLe
import Theorems.hex_2b.hex_23.Thm_UpperTheory_V_ZK_torsAll

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField UpperTheory.V
open NumberField UpperTheory.V
namespace UpperTheory.V.ZK
theorem _root_.solution :
    UpperTheory.V.ZK.STors := by
  obtain ⟨C, h⟩ := UpperTheory.V.ZK.torsAll
  exact ⟨C, fun L _ _ hL E hE m hm => (h L hL E (4 * E + 6) m hE (by omega) le_rfl hm).2⟩
end UpperTheory.V.ZK
