-- Prove2me | solution 1 for GlobalTheory.TorsionForm.FibreSq.superconn_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:45:19.588131+00:00
-- url     : https://prove2.me/submissions/d4a5e971-558b-4000-9897-97a5411a6091

import Mathlib
import Definitions.hex_b3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnFormSmul
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_83.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionContDiffOn
import Definitions.hex_0e.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionSmul
import Definitions.hex_03.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionFibreGauge
import Theorems.hex_a8.hex_3c.Thm_GlobalTheory_TorsionForm_FibreSq_connFormL_apply
import Theorems.hex_8a.hex_d2.Thm_GlobalTheory_TorsionForm_FibreSq_dholo_half
import Theorems.hex_25.hex_43.Thm_GlobalTheory_TorsionForm_FibreSq_dbar_half
import Theorems.hex_1a.hex_40.Thm_GlobalTheory_TorsionForm_FlatAcyc_contrR_apply
import Theorems.hex_1e.hex_da.Thm_GlobalTheory_TorsionForm_FlatAcyc_wedgeR_apply
import Theorems.hex_14.hex_14.Thm_GlobalTheory_TorsionForm_Gauge_contr_add
import Theorems.hex_00.hex_cc.Thm_GlobalTheory_TorsionForm_Gauge_contr_smul
import Theorems.hex_6e.hex_1f.Thm_GlobalTheory_TorsionForm_Gauge_wedge_add
import Theorems.hex_c3.hex_b1.Thm_GlobalTheory_TorsionForm_Gauge_wedge_smul
import Theorems.hex_ba.hex_a4.Thm_GlobalTheory_TorsionForm_Pullback_contr_add
import Theorems.hex_f9.hex_34.Thm_GlobalTheory_TorsionForm_Pullback_wedge_add
import Theorems.hex_dc.hex_cd.Thm_GlobalTheory_TorsionForm_Pullback_wedge_smul
import Theorems.hex_ae.hex_14.Thm_GlobalTheory_TorsionForm_contrL_apply
import Theorems.hex_7c.hex_7a.Thm_GlobalTheory_TorsionForm_wedgeL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.contrR_apply
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.wedgeR_apply
attribute [local simp] GlobalTheory.TorsionForm.contrL_apply
attribute [local simp] GlobalTheory.TorsionForm.wedgeL_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FibreSq
open GlobalTheory.TorsionForm
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
namespace GlobalTheory.TorsionForm.FibreSq
theorem _root_.solution (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ) (β : Fin n → E) (u : ℝ)
    (t : Pt E g → Ext (n + n + g)) (P : Pt E g) :
    superconn τ h β u t P = foOp (scC n τ u) (scE n g) (scV τ β) (scZ τ h β u) t P := by
  have e1 : nablaE τ h β t P = ∑ i, (∑ d, ∑ r, scC n τ u (.inl (i, d, r)) P •
      scE n g (.inl (i, d, r)) (fderiv ℝ t P (scV τ β (.inl (i, d, r)) P))) +
      ∑ i, (d10 (fun Q => (Real.log (h Q) : ℂ)) P (hor τ P (β i)) • wedge (dt g i) (t P) +
        wedge (dtb g i) (connForm τ P.1 (β i) (t P))) := by
    rw [nablaE, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [pointDifference, dholo_half t, dbar_half t, Fintype.sum_bool, scC, scE, scV, wedgeL_apply,
      Bool.false_eq_true, if_true, if_false, wedge_add, wedge_smul]
    module
  have e2 : (Real.sqrt u : ℂ) • dbarV t P = ∑ a, ∑ r, scC n τ u (.inr (.inl (a, r))) P •
      scE n g (.inr (.inl (a, r))) (fderiv ℝ t P (scV τ β (.inr (.inl (a, r))) P)) := by
    rw [dbarV, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [dbar_half t, Fintype.sum_bool, scC, scE, scV, wedgeL_apply,
      Bool.false_eq_true, if_true, if_false, wedge_add, wedge_smul]
    module
  have e3 : (Real.sqrt u : ℂ) • dbarAdj τ h t P =
      ∑ a, ∑ c, ∑ r, scC n τ u (.inr (.inr (a, c, r))) P •
        scE n g (.inr (.inr (a, c, r))) (fderiv ℝ t P (scV τ β (.inr (.inr (a, c, r))) P)) -
      (Real.sqrt u : ℂ) • ∑ a, ∑ c, (2 * imPart τ P.1 a c *
        d10 (fun Q => (Real.log (h Q) : ℂ)) P (vert E a)) • contr (dzb n c) (t P) := by
    rw [dbarAdj, ← Finset.sum_neg_distrib, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [pointDifference, dholo_half t, Fintype.sum_bool, scC, scE, scV, contrL_apply,
      Bool.false_eq_true, if_true, if_false, contr_add, contr_smul]
    module
  rw [superconn, smul_add, e1, e2, e3]
  simp only [foOp, Fintype.sum_sum_type, Fintype.sum_prod_type, scZ, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, wedgeL_apply, contrL_apply, connFormL_apply]
  abel
end GlobalTheory.TorsionForm.FibreSq
