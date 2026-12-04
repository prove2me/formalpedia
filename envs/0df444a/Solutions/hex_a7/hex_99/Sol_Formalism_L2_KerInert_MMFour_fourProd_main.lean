-- Prove2me | solution 1 for Formalism.L2.KerInert.MMFour.fourProd_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:58:57.93717+00:00
-- url     : https://prove2.me/submissions/67ae2bce-5577-43f4-9315-1b34b46adf2f

import Definitions.hex_a3.hex_41.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMM
import Definitions.hex_9b.hex_cb.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntTens
import Definitions.hex_89.hex_b8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MMFour
import Theorems.hex_71.hex_b5.Thm_Formalism_L2_KerInert_MMFour_atLogV_prod
import Theorems.hex_0f.hex_13.Thm_Formalism_L2_KerInert_MMFour_atLogV_rename
import Theorems.hex_c6.hex_30.Thm_Formalism_L2_KerInert_MMFour_four_block_vector_entry
import Theorems.hex_8c.hex_a7.Thm_Formalism_L2_KerInert_MMFour_isLocONB_blk
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_58.hex_c4.Thm_Formalism_L2_KerInert_IntTens_U_tensPow
import Theorems.hex_b7.hex_40.Thm_Formalism_L2_KerInert_IntTens_ePh_blk
import Theorems.hex_ea.hex_86.Thm_Formalism_L2_KerInert_IntTens_integralMv_prod
import Theorems.hex_a4.hex_50.Thm_Formalism_L2_KerInert_IntTens_integralMv_rename
import Theorems.hex_de.hex_ed.Thm_Formalism_L2_KerInert_IntTens_pSer_blk
import Theorems.hex_1d.hex_b0.Thm_Formalism_L2_KerInert_IntTens_torsB
import Theorems.hex_47.hex_f6.Thm_Formalism_L2_KerInert_taylor_product_over_blocks
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_fe.hex_c7.Thm_Formalism_TwoAdicCyclotomicDecomposition_v4


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.MMFour
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC Formalism.L2.KerInert.IntTens
namespace Formalism.L2.KerInert.MMFour
theorem _root_.solution : FourProd := by
  intro D cc δ B hcc hδ p _ hp5 hin lam σ r v hσ hv H
  have hp2 : p ≠ 2 := by omega
  obtain ⟨A, b, hvb, hv₄⟩ := isLocONB_blk D lam σ v hv
  refine ⟨2 * 2 * r, v4 (eOne 2) (eOne 2) lam A b, hv₄, ?_⟩
  intro s hs C wq hC hW
  have hfun : U D B.tor s (B.thZero 2 2) = fun z => ∏ I, ∏ J,
      U D B.tor (prjB (eOne 2) (eOne 2) I J s) (B.thZero 1 1) (blkPt D (eOne 2) (eOne 2) I J z) :=
    funext (U_tensPow (eOne 2) (eOne 2) B.tor B.thMM s)
  have hH := fun I J => H _ (torsB (eOne 2) (eOne 2) B.tor p I J s hs)
  rw [hfun, pSer_blk (eOne 2) (eOne 2) lam taylor_product_over_blocks _ (fun I J => (hH I J).1), atLogV_prod]
  simp_rw [atLogV_rename (eOne 2) (eOne 2) lam _ C wq v _ (four_block_vector_entry (eOne 2) (eOne 2) lam A b v hvb)]
  rw [ePh_blk lam _ C wq hp2 r]
  rw [← Finset.prod_mul_distrib]
  simp_rw [← Finset.prod_mul_distrib, ← map_mul]
  exact integralMv_prod _ _ fun I _ => integralMv_prod _ _ fun J _ =>
    integralMv_rename _ ((hH I J).2 C wq hC hW)
end Formalism.L2.KerInert.MMFour
