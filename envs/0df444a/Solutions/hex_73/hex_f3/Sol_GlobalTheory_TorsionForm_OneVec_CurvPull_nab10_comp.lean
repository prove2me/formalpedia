-- Prove2me | solution 1 for GlobalTheory.TorsionForm.OneVec.CurvPull.nab10_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:36:29.579698+00:00
-- url     : https://prove2.me/submissions/4562ccc4-0f07-4da7-b330-359128592741

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_76.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionDifferentiable
import Definitions.hex_5a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeWedgeAnticomm
import Definitions.hex_f2.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SgnInsertOfNotMemNe
import Definitions.hex_77.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrPullOperatorEq
import Definitions.hex_8d.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvaturePullbackOneVector
import Theorems.hex_4f.hex_0e.Thm_GlobalTheory_TorsionForm_OneVec_CurvPull_d10_comp_continuousLinearMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
open scoped Real ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec GlobalTheory.TorsionForm.OneVec.CurvPull
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
namespace GlobalTheory.TorsionForm.OneVec.CurvPull
theorem _root_.solution {m m' : ℕ} (h : Pt E g → ℝ) (L : Ext (m + m + g) →L[ℂ] Ext (m' + m' + g))
    (s : Pt E g → Ext (m + m + g)) (P v : Pt E g) (hs : DifferentiableAt ℝ s P) :
    pointDifference h (fun Q => L (s Q)) P v = L (pointDifference h s P v) := by
  unfold pointDifference; rw [d10_comp_continuousLinearMap L s P v hs, map_add, map_smul]
end GlobalTheory.TorsionForm.OneVec.CurvPull
