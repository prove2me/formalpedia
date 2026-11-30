-- Prove2me | solution 1 for GlobalTheory.CholFrame.curv_chol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:11:54.735585+00:00
-- url     : https://prove2.me/submissions/f9a14487-d8e2-4f0d-9034-c673eeed5eb3

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_88.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineGramCurvatureFormula
import Theorems.hex_60.hex_d3.Thm_GlobalTheory_CholFrame_conn_chol
import Theorems.hex_44.hex_77.Thm_GlobalTheory_HermFrame_MContDiffAt_conjTranspose
import Theorems.hex_72.hex_0a.Thm_GlobalTheory_HermFrame_mdbar_inv
import Theorems.hex_66.hex_48.Thm_GlobalTheory_HermFrame_mdbar_mdel
import Theorems.hex_7e.hex_fa.Thm_GlobalTheory_HermFrame_mdbar_mul
import Theorems.hex_64.hex_86.Thm_GlobalTheory_HermFrame_mdel_inv
import Theorems.hex_ee.hex_12.Thm_GlobalTheory_HermFrame_mdel_mdbar
import Theorems.hex_5a.hex_f7.Thm_GlobalTheory_HermFrame_mdel_mul
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
import Theorems.hex_ba.hex_5d.Thm_GlobalTheory_IsPshC2On_add
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero



set_option autoImplicit false
open Matrix Complex ComplexConjugate Filter Topology GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CholFrame
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {n : Type*} [Fintype n] [DecidableEq n]
namespace GlobalTheory.CholFrame
theorem _root_.solution {P : E → Matrix n n ℂ} {y : E} (h : MContDiffAt 2 P y)
    (hu : IsUnit (P y).det) (ξ η : E) :
    curv (fun x => (P x)ᵀ * (P x)ᴴᵀ) y ξ η = (P y)⁻¹ * cholX P y ξ η * P y := by
  have h1 : MContDiffAt 1 P y := h.of_le one_le_two
  have he : (fun x => conn (fun x => (P x)ᵀ * (P x)ᴴᵀ) x ξ) =ᶠ[𝓝 y]
      fun x => (P x)⁻¹ * ((cholC P x ξ + mdel P x ξ * (P x)⁻¹) * P x) := by
    filter_upwards [h.eventually_two, h.eventually_isUnit hu] with x h2 h3
    rw [conn_chol (h2.of_le one_le_two) h3 ξ, Matrix.mul_assoc]
  have hi : MContDiffAt 1 (fun x => (P x)⁻¹) y := h1.inv hu
  have hdb : ∀ v, MContDiffAt 1 (fun x => mdbar P x v) y := fun v => h.mdbar (by norm_num) v
  have hd : MContDiffAt 1 (fun x => mdel P x ξ) y := h.mdel (by norm_num) ξ
  have hC : MContDiffAt 1 (fun x => cholC P x ξ) y :=
    ((hdb ξ).mul hi).conjTranspose
  have hD : MContDiffAt 1 (fun x => mdel P x ξ * (P x)⁻¹) y := hd.mul hi
  have hB := mdel_mul (hdb η) hi ξ
  rw [mdel_mdbar h, mdel_inv h1 hu] at hB
  have hD' := mdbar_mul hd hi η
  rw [mdbar_mdel h, mdbar_inv h1 hu] at hD'
  rw [curv, mdbar_congr he, mdbar_mul hi ((hC.add hD).mul h1), mdbar_inv h1 hu,
    mdbar_mul (hC.add hD) h1, mdbar_add hC hD, hD', cholX, cholB,
    show mdel (fun x => cholB P x η) y ξ = _ from hB]
  simp only [cholB, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hu,
    nonsing_inv_mul _ hu, Matrix.mul_one]
  abel
end GlobalTheory.CholFrame
