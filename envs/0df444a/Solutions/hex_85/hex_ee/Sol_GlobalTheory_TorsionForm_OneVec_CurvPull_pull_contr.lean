-- Prove2me | solution 1 for GlobalTheory.TorsionForm.OneVec.CurvPull.pull_contr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:06:09.211297+00:00
-- url     : https://prove2.me/submissions/a37f1b68-87f9-4676-997e-3d37f71fdf6f

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_76.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionDifferentiable
import Definitions.hex_5a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeWedgeAnticomm
import Definitions.hex_f2.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SgnInsertOfNotMemNe
import Definitions.hex_77.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrPullOperatorEq
import Definitions.hex_8d.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvaturePullbackOneVector
import Theorems.hex_3a.hex_cb.Thm_P2M_GlobalTheory_TorsionForm_OneVec_CurvPull_contr_smul__92749262824f
import Theorems.hex_22.hex_f5.Thm_GlobalTheory_TorsionForm_OneVec_CurvPull_pullFull_contr_dzb
import Theorems.hex_33.hex_8a.Thm_GlobalTheory_TorsionForm_OneVec_CurvPull_epsS_mul_self
import Theorems.hex_1d.hex_81.Thm_GlobalTheory_TorsionForm_OneVec_CurvPull_lamL_contr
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
theorem _root_.solution (k : Fin g) (x : Ext (n + n + g)) :
    contr (dzb 1 k) ((c • (lamL S).comp (pullFullL a)) x) =
      epsS S • (c • (lamL S).comp (pullFullL a)) (contr (dzb n k) x) := by
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, pullFullL_apply,
    pullFull_contr_dzb, map_smul, lamL_contr, contr_smul', smul_smul]
  congr 1
  linear_combination (-c) * epsS_mul_self S
end GlobalTheory.TorsionForm.OneVec.CurvPull
