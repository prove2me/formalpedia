-- Prove2me | solution 1 for Formalism.L2.DIV.LvlWire.proviso_of_working_class
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:11:21.660496+00:00
-- url     : https://prove2.me/submissions/bca83b15-156a-45c4-aef5-7b5e101b48c4

import Definitions.hex_5a.hex_bc.Def_Formalism_SharpRestriction_Divisibility_HookProducts_HhOfInputs
import Definitions.hex_0b.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalLinkOfBranchIdentitiesAndMultiplicity
import Definitions.hex_5b.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_LogXLowerFamilyOfTheorems
import Definitions.hex_f7.hex_02.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_HeckeRamifiedZeroAll
import Definitions.hex_97.hex_6f.Def_Formalism_LocalToGlobal_ClassOfRecordOfChoice
import Definitions.hex_87.hex_0d.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityRemainder_NoColumnCase_LvlWire
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.LvlWire
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Lnk Formalism.MainNotions.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory Formalism.MainNotions.RT
variable {eps : ℝ}
namespace Formalism.L2.DIV.LvlWire
theorem _root_.solution {𝒜 : FamClass} {C0 : ℝ} (Fm : FamP eps) (hc : Formalism.L2.Top3.D3 C0 𝒜 Fm) : ChosenProviso Fm C0 := by
  obtain ⟨CH, C5, c6, Cb, -, -, -, -, -, -, -, -, cPr, -⟩ := hc.2.1
  exact cPr
end Formalism.L2.DIV.LvlWire
