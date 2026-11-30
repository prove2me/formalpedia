-- Prove2me | solution 1 for GlobalTheory.TorsionForm.OneVec.CurvPull.pullFull_wedge_dt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:11:49.603019+00:00
-- url     : https://prove2.me/submissions/11bf1c91-fe77-416e-a64e-853046ce2e8b

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_76.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionDifferentiable
import Definitions.hex_5a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeWedgeAnticomm
import Definitions.hex_f2.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SgnInsertOfNotMemNe
import Definitions.hex_77.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrPullOperatorEq
import Definitions.hex_8d.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvaturePullbackOneVector
import Theorems.hex_ef.hex_7d.Thm_GlobalTheory_TorsionForm_OneVec_CurvPull_wedge_castAdd_join
import Theorems.hex_6d.hex_b4.Thm_GlobalTheory_TorsionForm_OneVec_CurvPull_pullBase_wedge_castAdd
import Theorems.hex_0e.hex_7f.Thm_GlobalTheory_TorsionForm_OneVec_StrPull_join_parts
import Theorems.hex_4c.hex_73.Thm_GlobalTheory_TorsionForm_OneVec_StrPull_pullFull_join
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
open GlobalTheory.TorsionForm.OneVec.StrPull
namespace GlobalTheory.TorsionForm.OneVec.CurvPull
theorem _root_.solution {n g : ℕ} (a : Fin n → ℂ) (i : Fin n) (x : Ext (n + n + g)) :
    pullFull a (wedge (dt g i) x) = a i • wedge (dt g (0 : Fin 1)) (pullFull a x) := by
  funext U
  obtain ⟨S, I, rfl⟩ : ∃ S I, U = join S I := ⟨_, _, (join_parts U).symm⟩
  rw [pullFull_join, Pi.smul_apply, show dt g (0 : Fin 1) = Fin.castAdd g (Fin.castAdd 1 (0 : Fin 1)) from rfl,
    wedge_castAdd_join, show dt g i = Fin.castAdd g (Fin.castAdd n i) from rfl]
  simp only [pullFull_join, wedge_castAdd_join]
  exact congrFun (pullBase_wedge_castAdd a i _) S
end GlobalTheory.TorsionForm.OneVec.CurvPull
