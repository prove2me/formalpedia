-- Prove2me | solution 1 for ArcKayles192.PSPACE.posCNF_pspaceHard
-- status  : ACCEPTED   (prove)
-- author  : @Mr Robbins
-- created : 2026-11-23T02:40:14.53081+00:00
-- url     : https://prove2.me/submissions/34af3de6-061a-44fc-999b-d5c11d950840

import Mathlib
import Definitions.hex_8a.hex_67.Def_ArcKayles192_PSPACE_PosCNF
import Definitions.hex_3c.hex_01.Def_OptimalQueuingComplexity_Restless_PSPACEComplete
import Theorems.hex_5b.hex_3f.Thm_Turing_TM2ComputableInPolyTime_comp_of_polytime
import Theorems.hex_20.hex_fa.Thm_ArcKayles192_PSPACE_qbf_pspaceHard
import Theorems.hex_a1.hex_18.Thm_ArcKayles192_PSPACE_schaefer_qbf_to_posCNF

open ArcKayles192.PSPACE OptimalQueuingComplexity.Restless

/-- Schaefer's reduction, composed with PSPACE-hardness of QBF. -/
theorem solution : PSPACEHard PosCNF.enc posCNF := by
  intro L hL
  obtain ⟨f, hf, hfs⟩ := qbf_pspaceHard L hL
  obtain ⟨g, hg, hgs⟩ := schaefer_qbf_to_posCNF
  refine ⟨g ∘ f, ?_, ?_⟩
  · rcases hf with ⟨hf⟩
    rcases hg with ⟨hg⟩
    exact Turing.TM2ComputableInPolyTime.comp_of_polytime hf hg
  · intro w
    exact (hfs w).trans (hgs (f w))
