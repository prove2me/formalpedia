-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.BR.rowRho
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:58:00.65668+00:00
-- url     : https://prove2.me/submissions/ef28ec52-b316-439a-bd3e-deb869d4f553

import Definitions.hex_59.hex_d7.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_SmulYGenEqZero
import Definitions.hex_ae.hex_97.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_LengthEqKerAddRange
import Definitions.hex_cd.hex_60.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_LengthMapQuotLe
import Theorems.hex_1b.hex_40.Thm_Formalism_RepresentationBoundsCohomology_BR_length_map_quot_le
import Theorems.hex_ac.hex_f2.Thm_Formalism_NG_IdempotentNormalFormsRhoFacts_annih_anti
import Theorems.hex_ae.hex_35.Thm_Formalism_NG_IdempotentNormalFormsRhoFacts_mem_annih
import Theorems.hex_7c.hex_77.Thm_Formalism_NG_annColength


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.BR
open Formalism.NG Formalism.NG.IdempotentNormalFormsRhoFacts
namespace Formalism.RepresentationBoundsCohomology.BR
theorem _root_.solution : StatRowRho := by
  intro O _ _ _ Dw _ M _ _ ρM ε T₁ T₂ _ _ _ _ ρ₁ π γ C₁ CP Hc Cs _ _ cls pr Fs Im X
    hTate hIm hle hX hcup
  refine ⟨(annih pr Im).map Hc.subtype, Submodule.map_mono (annih_anti pr hle),
    (length_map_quot_le Hc.subtype (annih pr Im) (annih pr Fs)).trans
      (annColength O Hc Cs pr Fs Im hle), fun b hb => ?_⟩
  refine ⟨⟨_, hX b hb⟩, ?_, rfl⟩
  refine (mem_annih pr Im _).2 fun x hx => ?_
  obtain ⟨a, ha, hC, rfl⟩ := hIm x hx
  exact hTate a b (hX b hb) ha hC (hcup b hb a ha hC)
end Formalism.RepresentationBoundsCohomology.BR
