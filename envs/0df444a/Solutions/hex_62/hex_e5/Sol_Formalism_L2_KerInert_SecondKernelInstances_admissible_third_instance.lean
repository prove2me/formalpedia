-- Prove2me | solution 1 for Formalism.L2.KerInert.SecondKernelInstances.admissible_third_instance
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T05:14:38.205039+00:00
-- url     : https://prove2.me/submissions/ba054bb4-f2ae-41b8-8a66-acd4b84f011b

import Definitions.hex_e7.hex_34.Def_Formalism_LocalToGlobal_InertKernelTheory_SecondKernelEntrywiseLastLevel
import Definitions.hex_6d.hex_47.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SecondKernelNonzeroUnit
import Definitions.hex_ea.hex_f9.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SecondKernelInstances
import Theorems.hex_18.hex_8f.Thm_Formalism_L2_KerInert_SecondKernelInstances_admissible_third_chain
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.SecondKernelInstances
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.KerInert.K2
namespace Formalism.L2.KerInert.SecondKernelInstances
theorem _root_.solution : Adm3bInst := by
  intro D L hT Gi Gl Kc0 Dx cX ex u μ w h _ Fl Lv Ch KA std vp unif eO eO_spec dG dG_spec om j hj F hF
  have hjm : j < D.R.m := lt_of_lt_of_eq hj KA.fl_m
  exact admissible_third_chain (X := sysAt Ch std vp unif eO eO_spec dG dG_spec om) KA.cmp j (KA.cmp_int j hjm.le)
    (KA.cmp_int (j + 1) hjm) (KA.rat j hjm) (fun x y hy => (KA.cmp_K j hjm x y hy).symm) F hF
end Formalism.L2.KerInert.SecondKernelInstances
