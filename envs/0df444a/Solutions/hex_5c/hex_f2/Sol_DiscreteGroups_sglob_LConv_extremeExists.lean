-- Prove2me | solution 1 for DiscreteGroups.sglob.LConv.extremeExists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:24:34.326374+00:00
-- url     : https://prove2.me/submissions/16c94111-b3cc-41a3-b01f-709daaea745a

import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_ac.hex_5e.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvKMCore
import Definitions.hex_d5.hex_e0.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvKM
import Theorems.hex_3e.hex_59.Thm_DiscreteGroups_sglob_LConvKM_extreme_exists_core
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConv
namespace DiscreteGroups.sglob.LConv
theorem _root_.solution : ExtremeExists := by
  intro G M _ _ _ ρ hspan B₀ hB₀ f hf
  obtain ⟨B, ⟨hB, hext⟩, hBf⟩ := DiscreteGroups.sglob.LConvKM.extreme_exists_core ρ hspan B₀ hB₀ f hf
  exact ⟨B, ⟨hB, hext⟩, hBf⟩
end DiscreteGroups.sglob.LConv
