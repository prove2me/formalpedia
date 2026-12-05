-- Prove2me | solution 1 for GlobalTheory.ThK.UnipDom.RatPt.eich_neg
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:04:06.921358+00:00
-- url     : https://prove2.me/submissions/b38f5ff3-c91b-4cca-8560-0474e59b731e

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_d5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalUnipotentCoordinateSurjective
import Theorems.hex_ef.hex_3b.Thm_GlobalTheory_ThK_UnipDom_RatPt_fm_add_left
import Theorems.hex_7d.hex_e1.Thm_GlobalTheory_ThK_UnipDom_RatPt_fm_add_right
import Theorems.hex_a5.hex_25.Thm_GlobalTheory_ThK_UnipDom_RatPt_fm_neg_left
import Theorems.hex_9e.hex_92.Thm_GlobalTheory_ThK_UnipDom_RatPt_fm_neg_right
import Theorems.hex_62.hex_26.Thm_GlobalTheory_ThK_UnipDom_RatPt_fm_skew
import Theorems.hex_ba.hex_06.Thm_GlobalTheory_ThK_UnipDom_RatPt_fm_smul_left
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.UnipDom
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.UnipDom GlobalTheory.ThK.UnipDom.RatPt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "fm" => GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.form
variable (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
variable {σ J}
theorem solution (hσ : ∀ e, σ (σ e) = e) (hJ : ∀ i j, σ (J j i) = -J i j) {x w : Fin n → E}
    (hxx : fm σ J x x = 0) (hxw : fm σ J x w = 0) (v : Fin n → E) :
    eich σ J x w (eich σ J x (-w) v) = v := by
  have hwx : fm σ J w x = 0 := by rw [fm_skew σ J hσ hJ, hxw, map_zero, neg_zero]
  have e1 : fm σ J (eich σ J x (-w) v) x = fm σ J v x := by
    simp only [eich, fm_add_left, fm_smul_left, fm_neg_left, hxx, hwx]; ring
  have e2 : fm σ J (eich σ J x (-w) v) w = fm σ J v w - fm σ J v x * fm σ J w w := by
    simp only [eich, fm_add_left, fm_smul_left, fm_neg_left, fm_neg_right, hxw, fm_add_right]; ring
  have e3 : fm σ J (-w) (-w) = fm σ J w w := by rw [fm_neg_left, fm_neg_right, neg_neg]
  rw [eich, e1, e2]
  simp only [eich, e3, fm_neg_right]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  ring
