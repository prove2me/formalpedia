-- Prove2me | solution 1 for P2M_Formalism_MainNotions_Wire_VolumeRatio__b6f5a3f63b54
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T09:18:24.845537+00:00
-- url     : https://prove2.me/submissions/d1d36ab8-754a-491e-aa89-73ec8ff00eb6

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
import Theorems.hex_4e.hex_ae.Thm_Formalism_MainNotions_Wire_mass_count_uniform_holds
import Theorems.hex_15.hex_c5.Thm_Formalism_MainNotions_flipTwoThree_opNorm_estimate_of_theta_mass
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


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
theorem _root_.solution (Cn Cd : ℝ) : ∃ C : ℝ, ∀ (D : D7) (x Cth : ℝ), flipTwoThree.adm2 D Cn Cth x → flipTwoThree.Conclusion2 D Cn Cd C x :=
  let ⟨C1, h1⟩ := mass_count_uniform_holds
  let ⟨C, hC⟩ := flipTwoThree.opNorm_estimate_of_theta_mass Cn Cd C1
  ⟨C, fun D x Cth h2 => hC D x Cth h2 (h1 Cn D x)⟩
end Formalism.MainNotions.Wire
