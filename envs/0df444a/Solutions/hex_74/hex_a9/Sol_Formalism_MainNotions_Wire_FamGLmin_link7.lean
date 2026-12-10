-- Prove2me | solution 1 for Formalism.MainNotions.Wire.FamGLmin.link7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T04:46:21.115884+00:00
-- url     : https://prove2.me/submissions/64eca9a6-66cb-4824-8f13-024cccd19020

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
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_3a.hex_6b.Thm_Formalism_MainNotions_FamU_and
import Theorems.hex_1c.hex_c8.Thm_Formalism_MainNotions_Pk_EvD_and
import Theorems.hex_3d.hex_af.Thm_Formalism_MainNotions_Pk_closed_CH
import Theorems.hex_ea.hex_6e.Thm_Formalism_MainNotions_S_LargeEv_and
import Theorems.hex_bb.hex_24.Thm_Formalism_MainNotions_S_OwnEv_and
import Theorems.hex_8c.hex_b7.Thm_Formalism_MainNotions_linkGLOBAL7_min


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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Pk Formalism.MainNotions.GlobalTheoryTheory Formalism.MainNotions.Lnk Formalism.L2.GlobalTheoryTheory
namespace Formalism.MainNotions.Wire
namespace FamGLmin
theorem _root_.solution {𝒞 : FamClass} {C5 : ℝ} (h : FamGLmin 𝒞 C5) (Cabs C0 : ℝ) (hCabs : 0 ≤ Cabs) (hC0 : 3 ≤ C0) :
    Closed 𝒞 fun Fm CH => TuSize Fm → LinkGLOBAL7 Fm Cabs CH C0 Cabs 0 :=
  ((closed_CH 𝒞).and (h.h2b.and (h.h2v.and (h.h3.and (h.hZa.and (h.hZb.and (h.tCV.and (h.hW.and (h.hμ.and
    (h.hI.and (h.hR.and h.hB))))))))))).imp
    fun Fm CH _ ⟨hCH, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ =>
      linkGLOBAL7_min Fm Cabs CH C0 C5 hCabs hCH hC0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
end FamGLmin
end Formalism.MainNotions.Wire
