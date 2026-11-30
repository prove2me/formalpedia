-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.PolarJacobianDeterminant.pmat_shcAdCL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:25:44.232619+00:00
-- url     : https://prove2.me/submissions/e866d4ad-0460-4830-9d15-03d4b8120a85

import Definitions.hex_ab.hex_92.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HasDerivAtMexpCommAddBracket
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Definitions.hex_bd.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_DetPPos
import Theorems.hex_de.hex_9a.Thm_ReciprocityTheory_ChartRestriction_DS_PolarJacobianDeterminant_shc_neg
import Theorems.hex_34.hex_af.Thm_ReciprocityTheory_ChartRestriction_DS_PolarJacobianDeterminant_Uy_star_mul
import Theorems.hex_22.hex_53.Thm_ReciprocityTheory_ChartRestriction_DS_PolarJacobianDeterminant_Uy_mul_star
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



set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
open ReciprocityTheory.ChartRestriction.DS.PolarJacobianDeterminant
variable {n : ℕ}
variable {ε : Fin n → Bool}
namespace ReciprocityTheory.ChartRestriction.DS.PolarJacobianDeterminant
theorem _root_.solution (y w : PCoord ε → ℂ) : pmat (shcAdCL y w) = shcAd y (pmat w) := by
  have hs : ∀ r : ℝ, star (r : ℂ) = r := fun r => Complex.conj_ofReal r
  have hZ : (pmat w)ᴴ = pmat w := pmat_isHermitian w
  have hN : ((Uy y)ᴴ * pmat w * Uy y)ᴴ = (Uy y)ᴴ * pmat w * Uy y := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hZ,
      Matrix.mul_assoc]
  have hM : (Matrix.of fun i j => ((shc (pev y i - pev y j) : ℝ) : ℂ) * ((Uy y)ᴴ * pmat w * Uy y) i j)ᴴ =
      Matrix.of fun i j => ((shc (pev y i - pev y j) : ℝ) : ℂ) * ((Uy y)ᴴ * pmat w * Uy y) i j := by
    ext i j
    rw [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.of_apply, star_mul', hs,
      ← Matrix.conjTranspose_apply, hN, show pev y j - pev y i = -(pev y i - pev y j) by ring, shc_neg]
  have hH : (shcAd y (pmat w))ᴴ = shcAd y (pmat w) := by
    rw [shcAd_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hM]
    exact (Matrix.mul_assoc _ _ _).symm
  set s : Fin n → ℂ := fun a => if ε a then 1 else -1 with hsd
  set J : Matrix (Fin n) (Fin n) ℂ := diagonal s with hJd
  have hJJ : J * J = 1 := by
    rw [hJd, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext a
    simp only [hsd]
    split_ifs <;> norm_num
  have hJZ : ∀ z : PCoord ε → ℂ, J * pmat z * J = -pmat z := by
    intro z
    ext a b
    simp only [hJd, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.neg_apply]
    by_cases hab : ε a = ε b
    · have h0 : pmat z a b = 0 := by simp [pmat, hab]
      rw [h0]
      simp
    · have hss : s a * s b = -1 := by
        simp only [hsd]
        cases h1 : ε a <;> cases h2 : ε b <;> simp_all
      linear_combination (pmat z a b) * hss
  have hY : pmat y = Uy y * diagonal (fun i => ((pev y i : ℝ) : ℂ)) * (Uy y)ᴴ :=
    (pmat_isHermitian y).spectral_theorem
  set Λ : Fin n → ℂ := fun i => ((pev y i : ℝ) : ℂ) with hΛ
  set Q := (Uy y)ᴴ * J * Uy y with hQ
  have hUU := Uy_star_mul y
  have hUU' := Uy_mul_star y
  have hQQ : Q * Q = 1 := by
    rw [hQ]
    calc (Uy y)ᴴ * J * Uy y * ((Uy y)ᴴ * J * Uy y) = (Uy y)ᴴ * J * (Uy y * (Uy y)ᴴ) * J * Uy y := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUU', Matrix.mul_one, Matrix.mul_assoc ((Uy y)ᴴ) J J, hJJ, Matrix.mul_one, hUU]
  have hQD : Q * diagonal Λ * Q = -diagonal Λ := by
    have hJY : J * pmat y * J = -pmat y := hJZ y
    rw [hY] at hJY
    calc Q * diagonal Λ * Q = (Uy y)ᴴ * (J * (Uy y * diagonal Λ * (Uy y)ᴴ) * J) * Uy y := by
          rw [hQ]
          simp only [Matrix.mul_assoc]
      _ = (Uy y)ᴴ * (-(Uy y * diagonal Λ * (Uy y)ᴴ)) * Uy y := by rw [hJY]
      _ = -diagonal Λ := by
          rw [Matrix.mul_neg, Matrix.neg_mul]
          refine congrArg Neg.neg ?_
          simp only [← Matrix.mul_assoc]
          rw [hUU, Matrix.one_mul, Matrix.mul_assoc, hUU, Matrix.mul_one]
  have hQDc : Q * diagonal Λ = -(diagonal Λ * Q) := by
    calc Q * diagonal Λ = Q * diagonal Λ * (Q * Q) := by rw [hQQ, Matrix.mul_one]
      _ = (Q * diagonal Λ * Q) * Q := by simp only [Matrix.mul_assoc]
      _ = -(diagonal Λ * Q) := by rw [hQD, Matrix.neg_mul]
  have hQent : ∀ i k, Q i k ≠ 0 → pev y k = -pev y i := by
    intro i k hik
    have h := congrFun (congrFun hQDc i) k
    rw [Matrix.mul_diagonal, Matrix.neg_apply, Matrix.diagonal_mul] at h
    have h2 : Q i k * (Λ k + Λ i) = 0 := by linear_combination h
    have h3 : Λ k + Λ i = 0 := (mul_eq_zero.1 h2).resolve_left hik
    simp only [hΛ] at h3
    have h5 : pev y k + pev y i = 0 := by exact_mod_cast h3
    linarith
  have hshc : ∀ i j k l, Q i k ≠ 0 → Q l j ≠ 0 → shc (pev y k - pev y l) = shc (pev y i - pev y j) := by
    intro i j k l h1 h2
    have e1 := hQent i k h1
    have e2 := hQent l j h2
    rw [show pev y k - pev y l = -(pev y i - pev y j) by linarith, shc_neg]
  have hN' : Q * ((Uy y)ᴴ * pmat w * Uy y) * Q = -((Uy y)ᴴ * pmat w * Uy y) := by
    calc Q * ((Uy y)ᴴ * pmat w * Uy y) * Q
        = (Uy y)ᴴ * (J * ((Uy y * (Uy y)ᴴ) * pmat w * (Uy y * (Uy y)ᴴ)) * J) * Uy y := by
          rw [hQ]
          simp only [Matrix.mul_assoc]
      _ = (Uy y)ᴴ * (J * pmat w * J) * Uy y := by rw [hUU', Matrix.one_mul, Matrix.mul_one]
      _ = -((Uy y)ᴴ * pmat w * Uy y) := by rw [hJZ w, Matrix.mul_neg, Matrix.neg_mul]
  have hMQ : Q * (Matrix.of fun i j => ((shc (pev y i - pev y j) : ℝ) : ℂ) * ((Uy y)ᴴ * pmat w * Uy y) i j) * Q =
      -(Matrix.of fun i j => ((shc (pev y i - pev y j) : ℝ) : ℂ) * ((Uy y)ᴴ * pmat w * Uy y) i j) := by
    set N := (Uy y)ᴴ * pmat w * Uy y with hNd
    ext i j
    have hE := congrFun (congrFun hN' i) j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.neg_apply] at hE ⊢
    have key : ∀ l k, Q i k * (((shc (pev y k - pev y l) : ℝ) : ℂ) * N k l) * Q l j =
        ((shc (pev y i - pev y j) : ℝ) : ℂ) * (Q i k * N k l * Q l j) := by
      intro l k
      by_cases h1 : Q i k = 0
      · simp [h1]
      by_cases h2 : Q l j = 0
      · simp [h2]
      rw [hshc i j k l h1 h2]
      ring
    calc ∑ l, (∑ k, Q i k * (((shc (pev y k - pev y l) : ℝ) : ℂ) * N k l)) * Q l j
        = ∑ l, ∑ k, ((shc (pev y i - pev y j) : ℝ) : ℂ) * (Q i k * N k l * Q l j) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => key l k
      _ = ((shc (pev y i - pev y j) : ℝ) : ℂ) * ∑ l, (∑ k, Q i k * N k l) * Q l j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
      _ = -(((shc (pev y i - pev y j) : ℝ) : ℂ) * N i j) := by
          rw [hE]
          ring
  have hJW : J * shcAd y (pmat w) * J = -shcAd y (pmat w) := by
    rw [shcAd_eq]
    calc J * (Uy y * (Matrix.of fun i j => ((shc (pev y i - pev y j) : ℝ) : ℂ) *
            ((Uy y)ᴴ * pmat w * Uy y) i j) * (Uy y)ᴴ) * J
        = Uy y * (Q * (Matrix.of fun i j => ((shc (pev y i - pev y j) : ℝ) : ℂ) *
            ((Uy y)ᴴ * pmat w * Uy y) i j) * Q) * (Uy y)ᴴ := by
          rw [hQ]
          simp only [← Matrix.mul_assoc]
          rw [hUU', Matrix.one_mul]
          simp only [Matrix.mul_assoc]
          rw [hUU', Matrix.mul_one]
      _ = -(Uy y * (Matrix.of fun i j => ((shc (pev y i - pev y j) : ℝ) : ℂ) *
            ((Uy y)ᴴ * pmat w * Uy y) i j) * (Uy y)ᴴ) := by
          rw [hMQ, Matrix.mul_neg, Matrix.neg_mul]
  have hzero : ∀ a b, ε a = ε b → shcAd y (pmat w) a b = 0 := by
    intro a b hab
    have h := congrFun (congrFun hJW a) b
    simp only [hJd, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.neg_apply] at h
    have hss : s a * s b = 1 := by
      simp only [hsd, hab]
      split_ifs <;> norm_num
    linear_combination (1 / 2 : ℂ) * h - (1 / 2 : ℂ) * (shcAd y (pmat w) a b) * hss
  ext a b
  have hHab : star (shcAd y (pmat w) b a) = shcAd y (pmat w) a b := by
    have h := congrFun (congrFun hH a) b
    rwa [Matrix.conjTranspose_apply] at h
  show (if h : b < a ∧ ε a ≠ ε b then shcAdCL y w ⟨(a, b), h⟩
    else if h' : a < b ∧ ε b ≠ ε a then star (shcAdCL y w ⟨(b, a), h'⟩) else 0) = shcAd y (pmat w) a b
  split_ifs with h1 h2
  · rfl
  · exact hHab
  · symm
    apply hzero
    by_contra hne
    rcases lt_trichotomy a b with hlt | heq | hgt
    · exact h2 ⟨hlt, Ne.symm hne⟩
    · exact hne (by rw [heq])
    · exact h1 ⟨hgt, hne⟩
end ReciprocityTheory.ChartRestriction.DS.PolarJacobianDeterminant
