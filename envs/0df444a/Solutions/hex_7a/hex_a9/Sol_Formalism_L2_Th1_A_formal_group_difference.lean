-- Prove2me | solution 1 for Formalism.L2.Th1.A.formal_group_difference
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T17:15:46.443136+00:00
-- url     : https://prove2.me/submissions/1f50cc16-511a-4f5e-a07d-228dafe75c2c

import Definitions.hex_3c.hex_a5.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_StatementQ
import Definitions.hex_26.hex_85.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_FlowDouble
import Definitions.hex_f0.hex_fd.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_DifferenceLinearCoeff
import Theorems.hex_c4.hex_c2.Thm_Formalism_L2_Th1_A_Q1_cc_subst
import Theorems.hex_5c.hex_44.Thm_Formalism_L2_Th1_A_Q1_X_cc
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_16.hex_cf.Thm_Formalism_L2_Th1_A_Q1_second
import Theorems.hex_3c.hex_c7.Thm_Formalism_ELL_FormalGroupPointsHom_hasSubst2
import Theorems.hex_21.hex_28.Thm_Formalism_L2_Th1_A_CubeR_hasSubst2
import Theorems.hex_bc.hex_4b.Thm_Formalism_L2_Th1_A_CubeR_iSer_subst_cc
import Theorems.hex_d0.hex_4a.Thm_Formalism_L2_Th1_A_ZSer_cc_subst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
universe u v
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.A
open Q1 CubeR
namespace Formalism.L2.Th1.A
theorem _root_.solution : FglDiff.{u} := by
  intro R _ W
  obtain ⟨n₁, h0, h⟩ := first W
  refine ⟨n₁, _, h0, ?_, h, second W h⟩
  rw [cc_subst (hasSubst2 (X_cc 1) (iSer_subst_cc W (X_cc 0)))
    (Fin.forall_fin_two.2 ⟨X_cc 1, iSer_subst_cc W (X_cc 0)⟩), h0]
end Formalism.L2.Th1.A
