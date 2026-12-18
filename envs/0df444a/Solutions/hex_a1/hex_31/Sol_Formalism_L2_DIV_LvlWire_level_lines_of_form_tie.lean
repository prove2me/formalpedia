-- Prove2me | solution 1 for Formalism.L2.DIV.LvlWire.level_lines_of_form_tie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-17T21:48:52.111556+00:00
-- url     : https://prove2.me/submissions/f769e27f-3e35-4713-b68d-ac0501c03386

import Definitions.hex_5a.hex_bc.Def_Formalism_SharpRestriction_Divisibility_HookProducts_HhOfInputs
import Definitions.hex_0b.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalLinkOfBranchIdentitiesAndMultiplicity
import Definitions.hex_5b.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_LogXLowerFamilyOfTheorems
import Definitions.hex_f7.hex_02.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_HeckeRamifiedZeroAll
import Definitions.hex_97.hex_6f.Def_Formalism_LocalToGlobal_ClassOfRecordOfChoice
import Definitions.hex_87.hex_0d.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityRemainder_NoColumnCase_LvlWire
import Theorems.hex_3c.hex_f7.Thm_Formalism_L2_DIV_LvlWire_transposed_slope_of_form_tie
import Theorems.hex_b2.hex_15.Thm_Formalism_L2_DIV_LvlWire_slope_no_collision_of_form_tie
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_04.hex_73.Thm_Formalism_MainNotions_lvlF_of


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
theorem _root_.solution (Fm : FamP eps) (tT : FamU Fm ConcreteFormsLevelZero) (hTu : TuSize Fm) : J.LvlF Fm :=
  lvlF_of Fm (Formalism.L2.GlobalTheoryTheory.Places.settingF_of Fm hTu) (transposed_slope_of_form_tie Fm tT) (slope_no_collision_of_form_tie Fm tT)
end Formalism.L2.DIV.LvlWire
