-- Prove2me | solution 1 for Formalism.MainNotions.trF_sbF_of_linkDIV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:52:22.999652+00:00
-- url     : https://prove2.me/submissions/9799a03f-7ebe-4a88-923a-53ee50397b90

import Definitions.hex_58.hex_ea.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainIn
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_d0.hex_5f.Def_Formalism_SharpRestriction_GlobalSchurBounds_FirstClaimLemmaTwoFourOfLemmaTwoThree
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_86.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_TopDensityNGeSixteen
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Definitions.hex_d3.hex_d4.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainSup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open Formalism.BasicNotions
namespace Formalism.MainNotions
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (Cabs CH : ℝ) (h : LinkDIV Fm Cabs CH) : TRF Fm ∧ SBF Fm CH := by
  obtain ⟨C, x0, h⟩ := h
  refine ⟨⟨x0, fun x hx i => ?_⟩, ⟨x0, fun x hx i => ?_⟩⟩
  · obtain ⟨-, -, -, ⟨-, hTR⟩, -⟩ := h x hx i
    exact hTR
  · obtain ⟨-, hSB, -⟩ := h x hx i
    exact hSB
end Formalism.MainNotions
