-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Hz.LeafStage_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:51:50.018157+00:00
-- url     : https://prove2.me/submissions/ee0324a2-26c5-4971-807e-de1810adc241

import Definitions.hex_32.hex_49.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHensCutDef
import Definitions.hex_fa.hex_4c.Def_Development_EtaleCohomology_CohomologicalPurity_LeafStagePf
import Theorems.hex_b3.hex_0c.Thm_LateralTheory_CohomologicalPurity_Hz_stage_fin
import Theorems.hex_58.hex_78.Thm_LateralTheory_CohomologicalPurity_Hz_stage_ideal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Hz
namespace LateralTheory.CohomologicalPurity.Hz
theorem _root_.solution : LeafStage := fun _ _ _ Δ c hc η hη =>
  ⟨stage_fin Δ c hc, stage_ideal Δ c hc η hη⟩
end LateralTheory.CohomologicalPurity.Hz
