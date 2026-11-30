-- Prove2me | solution 1 for GlobalTheory.TorsionForm.OneVec.CurvPull.pullBase_wedge_castAdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:48:35.058692+00:00
-- url     : https://prove2.me/submissions/30926fad-6c27-4e60-a92b-67927f639a6b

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
import Theorems.hex_f0.hex_75.Thm_GlobalTheory_TorsionForm_OneVec_CurvPull_not_addNat_lt_castAdd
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
theorem _root_.solution {n : ℕ} (a : Fin n → ℂ) (i : Fin n) (y : Ext (n + n)) :
    pullBase a (wedge (Fin.castAdd n i) y) = a i • wedge (Fin.castAdd 1 (0 : Fin 1)) (pullBase a y) := by
  funext S
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := fin_two_finset_facts
  rcases finset_fin_two_eq_cases S with rfl | rfl | rfl | rfl
  · simp [pullBase, wedge]
  · simp [pullBase, wedge, sgn, Finset.filter_singleton]
  · simp [pullBase, wedge, sgn, Finset.filter_singleton, castAdd_ne_addNat]
  · simp [pullBase, wedge, sgn, Finset.filter_singleton, Finset.filter_insert, castAdd_ne_addNat,
      not_addNat_lt_castAdd, f1, f2, f3, f7, Finset.mul_sum, Finset.erase_insert_eq_erase,
      Finset.erase_singleton]
    rw [if_neg (by decide)]
    exact Finset.sum_congr rfl fun _ _ => by ring
end GlobalTheory.TorsionForm.OneVec.CurvPull
