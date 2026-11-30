-- Prove2me | solution 1 for GlobalTheory.TorsionForm.OneVec.CurvPull.pull_dtb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:13:53.53316+00:00
-- url     : https://prove2.me/submissions/d4ff9018-24cb-4e10-b54a-093b299a700a

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_76.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionDifferentiable
import Definitions.hex_5a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeWedgeAnticomm
import Definitions.hex_f2.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SgnInsertOfNotMemNe
import Definitions.hex_77.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrPullOperatorEq
import Definitions.hex_8d.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvaturePullbackOneVector
import Theorems.hex_dc.hex_4a.Thm_P2M_GlobalTheory_TorsionForm_OneVec_CurvPull_wedge_smul__28c4aa4cdd92
import Theorems.hex_e9.hex_b4.Thm_GlobalTheory_TorsionForm_OneVec_CurvPull_pullFull_wedge_dtb
import Theorems.hex_33.hex_8a.Thm_GlobalTheory_TorsionForm_OneVec_CurvPull_epsS_mul_self
import Theorems.hex_3b.hex_38.Thm_GlobalTheory_TorsionForm_OneVec_CurvPull_lamL_wedge
import Theorems.hex_2e.hex_21.Thm_GlobalTheory_TorsionForm_OneVec_CurvPull_pullFullL_apply
import Theorems.hex_ae.hex_14.Thm_GlobalTheory_TorsionForm_contrL_apply
import Theorems.hex_7c.hex_7a.Thm_GlobalTheory_TorsionForm_wedgeL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.contrL_apply
attribute [local simp] GlobalTheory.TorsionForm.wedgeL_apply



set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
open scoped Real ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec GlobalTheory.TorsionForm.OneVec.CurvPull
variable {g : ℕ}
variable {n : ℕ} (a : Fin n → ℂ) (S : Finset (Fin (1 + 1))) (c : ℂ)
namespace GlobalTheory.TorsionForm.OneVec.CurvPull
theorem _root_.solution (i : Fin n) (x : Ext (n + n + g)) :
    star (a i) • wedge (dtb g (0 : Fin 1)) ((c • (lamL S).comp (pullFullL a)) x) =
      epsS S • (c • (lamL S).comp (pullFullL a)) (wedge (dtb g i) x) := by
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, pullFullL_apply,
    pullFull_wedge_dtb, map_smul, lamL_wedge, wedge_smul', smul_smul]
  congr 1
  linear_combination (-(star (a i) * c)) * epsS_mul_self S
end GlobalTheory.TorsionForm.OneVec.CurvPull
