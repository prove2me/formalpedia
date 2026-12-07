-- Prove2me | solution 1 for GlobalTheory.ThK.FrameGram.frame_gram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:23:26.322817+00:00
-- url     : https://prove2.me/submissions/12e6e655-5a21-402e-bebd-10bb1be829d2

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_07.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneZeroInsertionLinearApply
import Definitions.hex_2e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalDarbouxHermitianTensorAdeles
import Definitions.hex_20.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicBasisMatrixGram
import Theorems.hex_2a.hex_d9.Thm_GlobalTheory_ThK_FrameGram_gram_apply
import Theorems.hex_27.hex_c7.Thm_GlobalTheory_ThK_FrameGram_form_swap
import Theorems.hex_ea.hex_80.Thm_GlobalTheory_ThK_FrameGram_col_eq
import Theorems.hex_7c.hex_54.Thm_Formalism_L2_DIV_KerChain_col_eq
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_a1.hex_00.Thm_GlobalTheory_Grow_IsQuotIntL1_left
import Theorems.hex_83.hex_27.Thm_GlobalTheory_Grow_RapidDec_left
import Theorems.hex_a0.hex_00.Thm_GlobalTheory_IdemModTwo_SplitAt_orth
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_61.hex_5e.Thm_GlobalTheory_SiegelSet_gram_apply
import Theorems.hex_3c.hex_17.Thm_GlobalTheory_SplitUnitary_form_swap
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_35.hex_d3.Thm_P2M_GlobalTheory_Grow_ModGrowth__left_ad4ff7802fa8
import Theorems.hex_57.hex_6e.Thm_P2M_GlobalTheory_Grow_ModGrowth__right_4ead7db9ff11


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.PlaneEv
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.FrameGram
namespace GlobalTheory.ThK.FrameGram
theorem _root_.solution : ∀ {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) (d₁ : ℕ)
    (J : Matrix (Fin (d₁ + 2)) (Fin (d₁ + 2)) E) (J₁ : Matrix (Fin d₁) (Fin d₁) E) (x y : Fin (d₁ + 2) → E)
    (ι : Matrix (Fin (d₁ + 2)) (Fin d₁) E) (Q : Matrix (Fin (d₁ + 2)) (Fin (d₁ + 2)) E),
    (∀ a, σ (σ a) = a) → (∀ i j, σ (J j i) = -J i j) → form σ J x x = 0 → form σ J y y = 0 → form σ J x y = 1 →
    (∀ u, form σ J (ι *ᵥ u) x = 0 ∧ form σ J (ι *ᵥ u) y = 0) → ιᵀ * J * ι.map σ = J₁ →
    (∀ r a, Q r (Fin.castAdd 2 a) = ι r a) → (∀ r, Q r (Fin.natAdd d₁ 0) = x r) → (∀ r, Q r (Fin.natAdd d₁ 1) = y r) →
    (∀ a a', (Qᵀ * J * Q.map σ) (Fin.castAdd 2 a) (Fin.castAdd 2 a') = J₁ a a') ∧
      (∀ a t, (Qᵀ * J * Q.map σ) (Fin.castAdd 2 a) (Fin.natAdd d₁ t) = 0) ∧
      (∀ t a, (Qᵀ * J * Q.map σ) (Fin.natAdd d₁ t) (Fin.castAdd 2 a) = 0) ∧
      (Qᵀ * J * Q.map σ) (Fin.natAdd d₁ 0) (Fin.natAdd d₁ 0) = 0 ∧ (Qᵀ * J * Q.map σ) (Fin.natAdd d₁ 1) (Fin.natAdd d₁ 1) = 0 ∧
      (Qᵀ * J * Q.map σ) (Fin.natAdd d₁ 0) (Fin.natAdd d₁ 1) = 1 ∧ (Qᵀ * J * Q.map σ) (Fin.natAdd d₁ 1) (Fin.natAdd d₁ 0) = -1 := by
  intro F E _ _ _ σ d₁ J J₁ x y ι Q hσ hJ hxx hyy hxy hι hJ₁ hQι hQx hQy
  have cQ : ∀ a, (fun r => Q r (Fin.castAdd 2 a)) = ι *ᵥ Pi.single a 1 := by
    intro a; rw [← col_eq]; funext r; exact hQι r a
  have cx : (fun r => Q r (Fin.natAdd d₁ 0)) = x := funext hQx
  have cy : (fun r => Q r (Fin.natAdd d₁ 1)) = y := funext hQy
  have ht : ∀ t : Fin 2, (fun r => Q r (Fin.natAdd d₁ t)) = x ∨ (fun r => Q r (Fin.natAdd d₁ t)) = y := by
    intro t; fin_cases t
    · left; exact cx
    · right; exact cy
  have orth : ∀ a (t : Fin 2), form σ J (ι *ᵥ Pi.single a 1) (fun r => Q r (Fin.natAdd d₁ t)) = 0 := by
    intro a t
    rcases ht t with h | h <;> rw [h]
    · exact (hι _).1
    · exact (hι _).2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a a'
    rw [gram_apply, cQ, cQ, ← col_eq, ← col_eq, ← hJ₁, gram_apply]
  · intro a t
    rw [gram_apply, cQ, orth]
  · intro t a
    rw [gram_apply, cQ, form_swap σ J hσ hJ, orth, map_zero, neg_zero]
  · rw [gram_apply, cx, hxx]
  · rw [gram_apply, cy, hyy]
  · rw [gram_apply, cx, cy, hxy]
  · rw [gram_apply, cx, cy, form_swap σ J hσ hJ, hxy, map_one]
end GlobalTheory.ThK.FrameGram
