-- Prove2me | solution 1 for Formalism.L2.gTiedF_of_C2Rec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:31:29.470158+00:00
-- url     : https://prove2.me/submissions/57d88169-94db-46d1-aa3c-3493babf7731

import Definitions.hex_a2.hex_86.Def_Formalism_LocalToGlobal_ClassS
import Definitions.hex_61.hex_14.Def_Formalism_LocalToGlobal_ClassSK
import Definitions.hex_57.hex_9e.Def_Formalism_LocalToGlobal_ClassSLinks
import Definitions.hex_6e.hex_cf.Def_Formalism_LocalToGlobal_ClassSR
import Definitions.hex_1a.hex_16.Def_Formalism_LocalToGlobal_HilbertRowConditions_RowPinMin
import Definitions.hex_23.hex_27.Def_Formalism_LocalToGlobal_RatioJoints_CharacterProductEqOne
import Definitions.hex_32.hex_8d.Def_Formalism_LocalToGlobal_UnitaryNorms_DatumS
import Definitions.hex_5d.hex_33.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeilEq
import Definitions.hex_b9.hex_ef.Def_Formalism_LocalToGlobal_ClassRec
import Theorems.hex_73.hex_65.Thm_Formalism_L2_LayerTwoFamilyClass_c2s
import Theorems.hex_bf.hex_85.Thm_Formalism_L2_CMDatumFamilyClass_c2s
import Theorems.hex_33.hex_48.Thm_Formalism_L2_EventuallyCompatibleFamilyClass_c2s
import Theorems.hex_77.hex_2a.Thm_Formalism_L2_LinkedFamiliesAligned_c2s
import Theorems.hex_63.hex_6d.Thm_Formalism_L2_LinkedFamiliesFixedSide_c2s
import Theorems.hex_83.hex_ef.Thm_Formalism_L2_LinkedFamiliesKernelFrame_c2s
import Theorems.hex_42.hex_54.Thm_Formalism_L2_LinkedFamiliesOneLevel_c2s
import Theorems.hex_95.hex_62.Thm_Formalism_L2_gTiedF_of_C2S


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
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (h : LayerTwoFamilyClass Fm) : G.GroupCompatibilityFamily Fm := gTiedF_of_C2S Fm h.c2s
end Formalism.L2
