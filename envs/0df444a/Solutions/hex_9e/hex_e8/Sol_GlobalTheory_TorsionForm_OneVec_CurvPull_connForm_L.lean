-- Prove2me | solution 1 for GlobalTheory.TorsionForm.OneVec.CurvPull.connForm_L
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:36:00.014356+00:00
-- url     : https://prove2.me/submissions/f0588654-c7c4-4dd7-a500-254f3121c370

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_76.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionDifferentiable
import Definitions.hex_5a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeWedgeAnticomm
import Definitions.hex_f2.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SgnInsertOfNotMemNe
import Definitions.hex_77.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrPullOperatorEq
import Definitions.hex_8d.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvaturePullbackOneVector
import Theorems.hex_dc.hex_4a.Thm_P2M_GlobalTheory_TorsionForm_OneVec_CurvPull_wedge_smul__28c4aa4cdd92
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
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
namespace GlobalTheory.TorsionForm.OneVec.CurvPull
theorem _root_.solution {n : ℕ} (τ : E → Matrix (Fin g) (Fin g) ℂ) (b v : E)
    (L : Ext (n + n + g) →L[ℂ] Ext (1 + 1 + g)) (ε : ℂ) (hε : ε * ε = 1)
    (hzw : ∀ c x, wedge (dzb 1 c) (L x) = ε • L (wedge (dzb n c) x))
    (hzc : ∀ c x, contr (dzb 1 c) (L x) = ε • L (contr (dzb n c) x)) (x : Ext (n + n + g)) :
    connForm τ b v (L x) = L (connForm τ b v x) := by
  unfold connForm
  simp only [hzc, wedge_smul', hzw, smul_smul, hε, one_smul, map_sum, map_smul]
end GlobalTheory.TorsionForm.OneVec.CurvPull
