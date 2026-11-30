-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SuppBound.bounded_of_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:53:07.526241+00:00
-- url     : https://prove2.me/submissions/16414245-058c-4797-969f-d709a12fa4d2

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_8e.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceMulConjTranspose
import Theorems.hex_01.hex_98.Thm_GlobalTheory_CompanionTheory_SuppBound_fr_nonneg
import Theorems.hex_9d.hex_c9.Thm_GlobalTheory_CompanionTheory_SuppBound_fr_conjTranspose
import Theorems.hex_b0.hex_fe.Thm_GlobalTheory_CompanionTheory_SuppBound_norm_le_sqrt
import Theorems.hex_9e.hex_48.Thm_GlobalTheory_CompanionTheory_SuppBound_entry_le
import Theorems.hex_49.hex_b0.Thm_GlobalTheory_CompanionTheory_SuppBound_poly_conj
import Theorems.hex_d6.hex_1e.Thm_GlobalTheory_CompanionTheory_SuppBound_norm_poly_bound
import Theorems.hex_d2.hex_5f.Thm_GlobalTheory_CompanionTheory_SuppBound_entry_single
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


section
noncomputable section
open Matrix Finset
open scoped ComplexOrder
namespace GlobalTheory.CompanionTheory.SuppBound
variable {n : ℕ}
section Frobenius
attribute [local instance] Matrix.frobeniusNormedRing Matrix.frobeniusNormedAlgebra
private theorem cancel_lemma {a b : Matrix (Fin n) (Fin n) ℂ} (h : a * b = 1) (X : Matrix (Fin n) (Fin n) ℂ) :
    a * (b * X) = X := by
  rw [← mul_assoc, h, one_mul]
end Frobenius
end GlobalTheory.CompanionTheory.SuppBound
end
end

set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SuppBound
variable {n : ℕ}
attribute [local instance] Matrix.frobeniusNormedRing Matrix.frobeniusNormedAlgebra
namespace GlobalTheory.CompanionTheory.SuppBound
theorem _root_.solution (z : Fin n → ℂ) (hz : ∀ a, ‖z a‖ = 1) (hinj : Function.Injective fun a => z a ^ 2) (B : ℝ) :
    ∃ C : ℝ, ∀ y yi : Matrix (Fin n) (Fin n) ℂ, y * yi = 1 → yi * y = 1 →
      fr (yi * diagonal z * yiᴴ) ≤ B → fr (yᴴ * (diagonal z)ᴴ * y) ≤ B → fr y ≤ C ∧ fr yi ≤ C := by
  classical
  let w : Fin n → ℂ := fun b => z b ^ 2
  have hinjw : Set.InjOn w ((Finset.univ : Finset (Fin n)) : Set (Fin n)) := fun a _ b _ h => hinj h
  let L : Fin n → Polynomial ℂ := fun a => Lagrange.basis Finset.univ w a
  let K : Fin n → ℝ := fun a =>
    ∑ i ∈ range ((L a).natDegree + 1), ‖(L a).coeff i‖ * (‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ * B ^ i)
  refine ⟨n * ∑ a, K a * √B, ?_⟩
  intro y yi h1 h2 hA hN
  have hB : 0 ≤ B := (fr_nonneg _).trans hA
  have hy1' : yiᴴ * yᴴ = 1 := by rw [← conjTranspose_mul, h1, conjTranspose_one]
  have c7 := cancel_lemma hy1'
  have c3 := cancel_lemma h1
  have hnA : ‖yi * diagonal z * yiᴴ‖ ≤ √B := norm_le_sqrt hA
  have hnN : ‖yᴴ * diagonal z * y‖ ≤ √B := by
    refine norm_le_sqrt ?_
    have e : yᴴ * diagonal z * y = (yᴴ * (diagonal z)ᴴ * y)ᴴ := by
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc]
    rw [e, fr_conjTranspose]
    exact hN
  have hDD : diagonal z * diagonal z = diagonal w := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext b
    simp [w, sq]
  have hg : (yi * diagonal z * yiᴴ) * (yᴴ * diagonal z * y) = yi * diagonal w * y := by
    simp only [mul_assoc, c7]
    rw [← mul_assoc (diagonal z) (diagonal z) y, hDD]
  have hng : ‖yi * diagonal w * y‖ ≤ B := by
    rw [← hg]
    calc ‖(yi * diagonal z * yiᴴ) * (yᴴ * diagonal z * y)‖
        ≤ ‖yi * diagonal z * yiᴴ‖ * ‖yᴴ * diagonal z * y‖ := norm_mul_le _ _
      _ ≤ √B * √B := mul_le_mul hnA hnN (norm_nonneg _) (Real.sqrt_nonneg _)
      _ = B := Real.mul_self_sqrt hB
  have hP : ∀ a, ‖yi * diagonal (fun b => if b = a then (1 : ℂ) else 0) * y‖ ≤ K a := by
    intro a
    have e := poly_conj h1 h2 (L a) w
    have hev : (fun b => (L a).eval (w b)) = fun b => if b = a then (1 : ℂ) else 0 := by
      funext b
      by_cases hb : b = a
      · subst hb
        rw [if_pos rfl]
        exact Lagrange.eval_basis_self hinjw (Finset.mem_univ _)
      · rw [if_neg hb]
        exact Lagrange.eval_basis_of_ne (Ne.symm hb) (Finset.mem_univ _)
    rw [hev] at e
    rw [← e]
    exact norm_poly_bound (L a) hng
  have hf1 : ∀ a, (fun b => (if b = a then (1 : ℂ) else 0) * z b) = fun b => if b = a then z a else 0 := by
    intro a
    funext b
    by_cases hb : b = a
    · subst hb; simp
    · simp [hb]
  have hf2 : ∀ a, (fun b => z b * (if b = a then (1 : ℂ) else 0)) = fun b => if b = a then z a else 0 := by
    intro a
    funext b
    by_cases hb : b = a
    · subst hb; simp
    · simp [hb]
  have hyi : ∀ i a, ‖yi i a‖ ^ 2 ≤ K a * √B := by
    intro i a
    have e : (yi * diagonal (fun b => if b = a then (1 : ℂ) else 0) * y) * (yi * diagonal z * yiᴴ)
        = yi * diagonal (fun b => if b = a then z a else 0) * yiᴴ := by
      simp only [mul_assoc, c3]
      rw [← mul_assoc (diagonal _) (diagonal z) yiᴴ, diagonal_mul_diagonal, hf1 a]
    have h := entry_le (yi * diagonal (fun b => if b = a then z a else 0) * yiᴴ) i i
    rw [entry_single, norm_mul, hz a, one_mul, Complex.norm_of_nonneg (sq_nonneg _), ← e] at h
    exact h.trans ((norm_mul_le _ _).trans
      (mul_le_mul (hP a) hnA (norm_nonneg _) ((norm_nonneg _).trans (hP a))))
  have hyy : ∀ a i, ‖y a i‖ ^ 2 ≤ √B * K a := by
    intro a i
    have e : (yᴴ * diagonal z * y) * (yi * diagonal (fun b => if b = a then (1 : ℂ) else 0) * y)
        = yᴴ * diagonal (fun b => if b = a then z a else 0) * yᴴᴴ := by
      rw [conjTranspose_conjTranspose]
      simp only [mul_assoc, c3]
      rw [← mul_assoc (diagonal z) (diagonal _) y, diagonal_mul_diagonal, hf2 a]
    have h := entry_le (yᴴ * diagonal (fun b => if b = a then z a else 0) * yᴴᴴ) i i
    rw [entry_single, norm_mul, hz a, one_mul, Complex.norm_of_nonneg (sq_nonneg _), ← e,
      conjTranspose_apply, norm_star] at h
    exact h.trans ((norm_mul_le _ _).trans
      (mul_le_mul hnN (hP a) (norm_nonneg _) (Real.sqrt_nonneg _)))
  constructor
  · calc fr y = ∑ a, ∑ i, ‖y a i‖ ^ 2 := rfl
      _ ≤ ∑ a, ∑ i : Fin n, √B * K a :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun i _ => hyy a i
      _ = n * ∑ a, K a * √B := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by ring
  · calc fr yi = ∑ i, ∑ a, ‖yi i a‖ ^ 2 := rfl
      _ ≤ ∑ i : Fin n, ∑ a, K a * √B :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ => hyi i a
      _ = n * ∑ a, K a * √B := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
end GlobalTheory.CompanionTheory.SuppBound
