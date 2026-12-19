-- Prove2me | solution 2 for GlobalTheory.T.herrCocycle_poles_frobeniusQ_crystalline
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T06:58:31.947258+00:00
-- url     : https://prove2.me/submissions/ec4b2098-72e2-4497-b4ff-8ad02e757dea

import Mathlib
import Definitions.hex_76.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HerrCocyclePolesFrobeniusQCrystalline
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_54.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HerrCocyclePolesFrobeniusQCrystallineStatement
import Theorems.hex_9f.hex_0b.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_main
import Theorems.hex_6c.hex_75.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_main
import Theorems.hex_62.hex_d7.Thm_GlobalTheory_ArtinSchreierWitt_main
import Theorems.hex_6e.hex_9c.Thm_GlobalTheory_Cyc_Cont_Bd_apply
import Theorems.hex_c2.hex_80.Thm_GlobalTheory_Cyc_IoMap_main
import Theorems.hex_11.hex_1a.Thm_GlobalTheory_DiscEval_main
import Theorems.hex_bf.hex_f5.Thm_GlobalTheory_HWL_Cmp_PerMap_main
import Theorems.hex_8f.hex_c3.Thm_GlobalTheory_HWL_IoComm_main
import Theorems.hex_6f.hex_90.Thm_GlobalTheory_HWL_IoLayer_main
import Theorems.hex_33.hex_c0.Thm_GlobalTheory_HWL_TensorWitt_main
import Theorems.hex_90.hex_51.Thm_GlobalTheory_HlCoc_main
import Theorems.hex_59.hex_25.Thm_GlobalTheory_NL_FrobDenom_main
import Theorems.hex_b7.hex_40.Thm_GlobalTheory_NL_IoXQ_main
import Theorems.hex_37.hex_e3.Thm_GlobalTheory_NL_PoleCrys_main
import Theorems.hex_b7.hex_88.Thm_GlobalTheory_PadicComplexHost_main
import Theorems.hex_d4.hex_d2.Thm_GlobalTheory_Per_AinfComplete_main
import Theorems.hex_e6.hex_ac.Thm_GlobalTheory_WeakClosed_SmallW_main
import Theorems.hex_d9.hex_56.Thm_GlobalTheory_WeakClosed_TiltUnif_main
import Theorems.hex_6a.hex_22.Thm_GlobalTheory_WittTensorFixed_main
import Theorems.hex_50.hex_8c.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_main
import Theorems.hex_67.hex_26.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW), P7 D HW F := by
  first | exact @GlobalTheory.NL.PoleCrys.main | exact GlobalTheory.NL.PoleCrys.main | (intros; apply GlobalTheory.NL.PoleCrys.main <;> assumption)
end _root_.GlobalTheory.T
