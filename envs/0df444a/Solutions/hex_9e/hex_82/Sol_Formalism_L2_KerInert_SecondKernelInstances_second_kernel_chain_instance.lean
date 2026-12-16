-- Prove2me | solution 1 for Formalism.L2.KerInert.SecondKernelInstances.second_kernel_chain_instance
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T05:32:37.528588+00:00
-- url     : https://prove2.me/submissions/3fba2f89-71e2-4ad6-9a0e-48089f0148af

import Definitions.hex_e7.hex_34.Def_Formalism_LocalToGlobal_InertKernelTheory_SecondKernelEntrywiseLastLevel
import Definitions.hex_6d.hex_47.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SecondKernelNonzeroUnit
import Definitions.hex_ea.hex_f9.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SecondKernelInstances
import Theorems.hex_ef.hex_ba.Thm_Formalism_L2_KerInert_SecondKernelInstances_fq_le_span
import Theorems.hex_ef.hex_63.Thm_Formalism_L2_KerInert_SecondKernelInstances_second_kernel_at_place
import Theorems.hex_e7.hex_bd.Thm_Formalism_L2_KerInert_SecondKernelInstances_class_bijection_instance
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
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
theorem _root_.solution : SecondKernelSingleLevel := by
  intro D L hT Gi Gl Kc0 Dx cX ex t u μ w h _ Fl Lv Ch KA std vp unif eO eO_spec dG dG_spec om Y ι Rd Sr j hj hTs
  have hsp := fq_le_span (X := sysAt Ch std vp unif eO eO_spec dG dG_spec om) KA.cmp j (KA.cmp_int j hj.le)
  have hch : ∀ (x : ((ex.tw.fm u μ).lat j).V) (y : ((ex.tw.fm u μ).lat (j + 1)).V),
      (ex.tw.fm u μ).emb (j + 1) y = (D.chTw u μ).K j ((ex.tw.fm u μ).emb j x) →
      (sysAt Ch std vp unif eO eO_spec dG dG_spec om).Kz j (KA.cmp j x) = KA.cmp (j + 1) y :=
    fun x y hy => (KA.cmp_K j hj x y hy).symm
  have hb : ClsBij (X := sysAt Ch std vp unif eO eO_spec dG dG_spec om) (Y := Y) u μ KA.cls j :=
    class_bijection_instance D L hT Gi Gl Kc0 Dx cX ex u μ w h Fl Lv Ch KA std vp unif eO eO_spec dG dG_spec om Y j hj.le
  exact second_kernel_at_place (X := sysAt Ch std vp unif eO eO_spec dG dG_spec om) (Y := Y) (σ := ex.cmp.embW u w h) t KA.cls KA.cmp ι Rd Sr
    j hj hsp (KA.rat j hj) hch hb hTs
end Formalism.L2.KerInert.SecondKernelInstances
