-- Prove2me | solution 2 for GlobalTheory.T.localCountDualLifting_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:35:38.022772+00:00
-- url     : https://prove2.me/submissions/49e0b266-4135-41bc-b7fe-806bc129b5f2

import Mathlib
import Definitions.hex_bb.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalCountDualLiftingProof
import Definitions.hex_ce.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_StepJumpDirect
import Definitions.hex_1e.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalCountDualLiftingProofStatement
import Theorems.hex_9f.hex_0b.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_main
import Theorems.hex_6c.hex_75.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_main
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_DeRhamSplit_main
import Theorems.hex_ff.hex_f6.Thm_GlobalTheory_IsolatedTheoremThree_main
import Theorems.hex_03.hex_2c.Thm_GlobalTheory_MemLoc_SecUniq_main
import Theorems.hex_c5.hex_3c.Thm_GlobalTheory_NondegenerateFinrank_main
import Theorems.hex_bf.hex_3d.Thm_GlobalTheory_NormPowSubOne_main
import Theorems.hex_11.hex_d6.Thm_GlobalTheory_Pass_FinDesc_main
import Theorems.hex_71.hex_15.Thm_GlobalTheory_Pass_LocDualU_main
import Theorems.hex_f0.hex_2e.Thm_GlobalTheory_Pass_LocDual_OneX_PushEq_main
import Theorems.hex_40.hex_61.Thm_GlobalTheory_Pass_LocDual_OneX_main
import Theorems.hex_08.hex_3d.Thm_GlobalTheory_Pass_LocDual_main
import Theorems.hex_3e.hex_4b.Thm_GlobalTheory_PcRes_main
import Theorems.hex_16.hex_27.Thm_GlobalTheory_SummandDualDR_main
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
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : StepLocDual := by
  first | exact @GlobalTheory.Pass.LocDual.main | exact GlobalTheory.Pass.LocDual.main | (intros; apply GlobalTheory.Pass.LocDual.main <;> assumption)
end _root_.GlobalTheory.T
