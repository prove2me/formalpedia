-- Prove2me | solution 1 for Formalism.MainNotions.Wire.mass_count_uniform_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T08:14:15.601913+00:00
-- url     : https://prove2.me/submissions/cce47ad8-fd73-4d15-8523-be6c250660e2

import Definitions.hex_7a.hex_57.Def_Formalism_SharpRestriction_SmoothDesignExistence_DesignExistsDes
import Definitions.hex_51.hex_77.Def_Formalism_SharpRestriction_SmoothDesignExistence_LinkGLOBALPk
import Definitions.hex_f8.hex_7d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkMin
import Definitions.hex_d3.hex_d4.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainSup
import Definitions.hex_84.hex_c9.Def_Formalism_SharpRestriction_GlobalSchurBounds_PropositionTwoFiveFamilyOfAdmitted
import Definitions.hex_6f.hex_fd.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_Imports
import Definitions.hex_09.hex_67.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_FamilyPartFiveOfExplicitConstants
import Definitions.hex_01.hex_12.Def_Formalism_SharpRestriction_SmoothDesignExistence_AtMostOneExceptionalRealCharacter
import Definitions.hex_fa.hex_7f.Def_Formalism_LocalToGlobal_GlobalTheory_LossRequirementsOfSmallShares
import Definitions.hex_00.hex_ff.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLd
import Definitions.hex_d7.hex_32.Def_Formalism_LocalToGlobal_Divisibility_BrJoint
import Definitions.hex_5b.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_LogXLowerFamilyOfTheorems
import Theorems.hex_e3.hex_87.Thm_Formalism_MainNotions_Wire_mass_count_uniform_constant
import Theorems.hex_7d.hex_e4.Thm_Formalism_MainNotions_flipTwoThree_msCount_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Wire
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
namespace Formalism.MainNotions.Wire
theorem _root_.solution : ∃ C : ℝ, ∀ (Cn : ℝ) (D : D7) (x : ℝ), flipTwoThree.Conclusion1 D Cn C x :=
  let ⟨C, hC⟩ := mass_count_uniform_constant 90 (by norm_num)
  ⟨C, fun Cn D x => hC Cn D x (flipTwoThree.msCount_holds D)⟩
end Formalism.MainNotions.Wire
