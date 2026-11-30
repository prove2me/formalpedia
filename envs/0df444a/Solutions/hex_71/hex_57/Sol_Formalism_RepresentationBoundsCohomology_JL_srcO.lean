-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JL.srcO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:53:18.607905+00:00
-- url     : https://prove2.me/submissions/cc0e4906-4509-4f28-bbcc-9df216aa3754

import Definitions.hex_9f.hex_34.Def_Formalism_WachLatticeTwists_SplitLocalLifts_Statement
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_d4.hex_49.Def_Formalism_WachLatticeTwists_SplitLocalLifts_SplitLocalLiftProofs_NatCastPowSmul
import Theorems.hex_eb.hex_f1.Thm_Formalism_RepresentationBoundsCohomology_JL_scal
import Theorems.hex_d7.hex_33.Thm_Formalism_RepresentationBoundsCohomology_JL_mono
import Theorems.hex_ed.hex_81.Thm_Formalism_RepresentationBoundsCohomology_JL_src

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JL
open Formalism.CoboundaryTransfers Formalism.RepresentationBoundsCohomology.N2
namespace Formalism.RepresentationBoundsCohomology.JL
theorem _root_.solution : StatSrcO := by
  intro ℓ _ O _ _ H₁ H₂ _ _ _ _ _ _ _ _ Hf₁ Hf₂ g e' h
  obtain ⟨e, he, h⟩ := h
  exact mono O ℓ H₁ H₂ Hf₁ Hf₂ g e e' he
    ((scal ℓ O H₁ H₂ Hf₁ Hf₂ g e).1 (src ℓ H₁ H₂ _ _ _ e h))
end Formalism.RepresentationBoundsCohomology.JL
