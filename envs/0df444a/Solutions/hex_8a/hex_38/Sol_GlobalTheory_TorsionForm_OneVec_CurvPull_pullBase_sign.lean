-- Prove2me | solution 1 for GlobalTheory.TorsionForm.OneVec.CurvPull.pullBase_sign
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:44:48.898614+00:00
-- url     : https://prove2.me/submissions/a01679b6-05b2-466e-b010-0a448d63df4c

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_76.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionDifferentiable
import Definitions.hex_5a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeWedgeAnticomm
import Definitions.hex_f2.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SgnInsertOfNotMemNe
import Definitions.hex_77.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrPullOperatorEq
import Definitions.hex_8d.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvaturePullbackOneVector
import Theorems.hex_28.hex_a3.Thm_GlobalTheory_TorsionForm_OneVec_CurvPull_finset_fin_two_eq_cases
import Theorems.hex_e8.hex_b7.Thm_GlobalTheory_TorsionForm_OneVec_CurvPull_fin_two_finset_facts
import Theorems.hex_40.hex_5d.Thm_GlobalTheory_TorsionForm_OneVec_CurvPull_castAdd_ne_addNat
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
theorem _root_.solution {n : ℕ} (a : Fin n → ℂ) (y : Ext (n + n)) (S : Finset (Fin (1 + 1))) :
    pullBase a (fun S' => (-1) ^ S'.card * y S') S = (-1) ^ S.card * pullBase a y S := by
  obtain ⟨f1, f2, -, -, -, -, -, -⟩ := fin_two_finset_facts
  rcases finset_fin_two_eq_cases S with rfl | rfl | rfl | rfl
  · simp [pullBase]
  · simp [pullBase, Finset.mul_sum]
  · simp [pullBase, Finset.mul_sum]
  · simp [pullBase, f1, f2, Finset.card_pair (castAdd_ne_addNat _ _)]
end GlobalTheory.TorsionForm.OneVec.CurvPull
