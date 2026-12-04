-- Prove2me | solution 1 for Formalism.L2.LayerTwoFamilyClass.c2s
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T21:10:05.121355+00:00
-- url     : https://prove2.me/submissions/8b6e1e1c-d64a-43f3-8746-d7a789354fcb

import Definitions.hex_a2.hex_86.Def_Formalism_LocalToGlobal_ClassS
import Definitions.hex_61.hex_14.Def_Formalism_LocalToGlobal_ClassSK
import Definitions.hex_57.hex_9e.Def_Formalism_LocalToGlobal_ClassSLinks
import Definitions.hex_6e.hex_cf.Def_Formalism_LocalToGlobal_ClassSR
import Definitions.hex_1a.hex_16.Def_Formalism_LocalToGlobal_HilbertRowConditions_RowPinMin
import Definitions.hex_23.hex_27.Def_Formalism_LocalToGlobal_RatioJoints_CharacterProductEqOne
import Definitions.hex_32.hex_8d.Def_Formalism_LocalToGlobal_UnitaryNorms_DatumS
import Definitions.hex_5d.hex_33.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeilEq
import Definitions.hex_b9.hex_ef.Def_Formalism_LocalToGlobal_ClassRec
import Theorems.hex_fd.hex_cd.Thm_Formalism_L2_LayerTwoFamilyClass_c2sk
import Theorems.hex_bf.hex_85.Thm_Formalism_L2_CMDatumFamilyClass_c2s
import Theorems.hex_33.hex_48.Thm_Formalism_L2_EventuallyCompatibleFamilyClass_c2s
import Theorems.hex_77.hex_2a.Thm_Formalism_L2_LinkedFamiliesAligned_c2s
import Theorems.hex_63.hex_6d.Thm_Formalism_L2_LinkedFamiliesFixedSide_c2s
import Theorems.hex_ea.hex_ee.Thm_Formalism_L2_LinkedFamiliesFixedSide_c2sk
import Theorems.hex_83.hex_ef.Thm_Formalism_L2_LinkedFamiliesKernelFrame_c2s
import Theorems.hex_42.hex_54.Thm_Formalism_L2_LinkedFamiliesOneLevel_c2s


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions
open Formalism Formalism.L2
namespace Formalism.L2
namespace LayerTwoFamilyClass
theorem _root_.solution {eps : ℝ} {Fm : FamP eps} (h : LayerTwoFamilyClass Fm) : LinkedFamiliesLevelClass Fm := h.c2sk.c2s
end LayerTwoFamilyClass
end Formalism.L2
