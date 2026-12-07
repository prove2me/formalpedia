-- Prove2me | solution 3 for GlobalTheory.T.tateDual_deRham_and_filZero_dim_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:20:18.318505+00:00
-- url     : https://prove2.me/submissions/7a9b925e-81de-4c4a-bd3a-93b515096c54

import Mathlib
import Definitions.hex_5b.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateDualDeRhamAndFilZeroDimAll
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_23.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateDualDeRhamAndFilZeroDimAllStatement
import Theorems.hex_9f.hex_0b.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_main
import Theorems.hex_6c.hex_75.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_main
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_DeRhamSplit_main
import Theorems.hex_11.hex_1a.Thm_GlobalTheory_DiscEval_main
import Theorems.hex_ff.hex_f6.Thm_GlobalTheory_IsolatedTheoremThree_main
import Theorems.hex_bf.hex_3d.Thm_GlobalTheory_NormPowSubOne_main
import Theorems.hex_75.hex_f6.Thm_GlobalTheory_SimpStatement_main
import Theorems.hex_77.hex_0a.Thm_GlobalTheory_TateDualFil_main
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
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ D : D7, Formalism.MainNotions.LocalSituation.adm8 D := by
  first | exact @GlobalTheory.TateDualFil.main | exact GlobalTheory.TateDualFil.main | (intros; apply GlobalTheory.TateDualFil.main <;> assumption)
end _root_.GlobalTheory.T
