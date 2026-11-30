-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.HW.torep_wt_w
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T17:19:50.217601+00:00
-- url     : https://prove2.me/submissions/4293887b-7593-4ed6-9420-d9b348478d4d

import Definitions.hex_df.hex_52.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Weight
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_d0.hex_44.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ContinuousTorepK
import Theorems.hex_58.hex_98.Thm_ReciprocityTheory_ChartRestriction_DS_HW_torepSig_of_mem
import Theorems.hex_86.hex_72.Thm_ReciprocityTheory_ChartRestriction_DS_HW_torep_exp_eigen
import Theorems.hex_a2.hex_98.Thm_ReciprocityTheory_ChartRestriction_DS_HW_torep_diag_sum
import Theorems.hex_c9.hex_43.Thm_ReciprocityTheory_ChartRestriction_DS_HW_torep_inK_diag
import Theorems.hex_a1.hex_c8.Thm_ReciprocityTheory_ChartRestriction_DS_HW_torep_exp_diag
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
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
open Matrix
namespace ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
private lemma kset_mul_lemma {ε : Fin n → Bool} {g h : Matrix (Fin n) (Fin n) ℂ} (hg : g ∈ Kset ε)
    (hh : h ∈ Kset ε) : g * h ∈ Kset ε := by
  have hg2 : g * Jm ε = Jm ε * g := hg.2
  have hh2 : h * Jm ε = Jm ε * h := hh.2
  unfold Kset
  exact ⟨mul_mem hg.1 hh.1, by rw [Matrix.mul_assoc, hh2, ← Matrix.mul_assoc, hg2, Matrix.mul_assoc]⟩
private lemma torepK_mul_lemma_2 (ε : Fin n → Bool) {g h : Matrix (Fin n) (Fin n) ℂ} (hg : g ∈ Kset ε)
    (hh : h ∈ Kset ε) (hgh : g * h ∈ Kset ε) : torepK ε hgh = torepK ε hg * torepK ε hh := by
  apply Subtype.ext
  apply Subtype.ext
  apply Units.ext
  rfl
private lemma diag_mem_lemma_3 {ε : Fin n → Bool} (f : Fin n → ℂ) (hf : ∀ b, f b * star (f b) = 1) :
    Matrix.diagonal f ∈ Kset ε := by
  unfold Kset
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext b
    exact hf b
  · simp only [Jm, Matrix.diagonal_mul_diagonal]
    congr 1
    funext b
    ring
private lemma expI_lemma_4 (x : ℝ) :
    Complex.exp ((x : ℂ) * Complex.I) * star (Complex.exp ((x : ℂ) * Complex.I)) = 1 := by
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add,
    show (x : ℂ) * Complex.I + (x : ℂ) * -Complex.I = 0 by ring, Complex.exp_zero]
private lemma torepK_congr_lemma_6 (ε : Fin n → Bool) {g g' : Matrix (Fin n) (Fin n) ℂ} (hg : g ∈ Kset ε)
    (hg' : g' ∈ Kset ε) (h : g = g') : torepK ε hg = torepK ε hg' := by
  subst h
  rfl
private lemma torepK_one_lemma_7 (ε : Fin n → Bool) : torepK ε (torep_one_mem ε) = 1 := by
  apply Subtype.ext
  apply Subtype.ext
  apply Units.ext
  rfl
private lemma oneParam_lemma_5 {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] (F : ℝ → A) (D : A)
    (hadd : ∀ s t, F (s + t) = F s * F t) (h0 : F 0 = 1) (hD : HasDerivAt F D 0) (t : ℝ) :
    F t = NormedSpace.exp (t • D) := by
  have hder : ∀ u, HasDerivAt F (F u * D) u := by
    intro u
    have h1 : HasDerivAt (fun x => F (x - u)) D u :=
      HasDerivAt.comp_sub_const u u (by rw [sub_self]; exact hD)
    have h2 := h1.const_mul (F u)
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    show F x = F u * F (x - u)
    rw [← hadd]
    congr 1
    ring
  have hcomm : ∀ u, F u * D = D * F u := by
    intro u
    have e1 : HasDerivAt (fun h => F u * F h) (F u * D) 0 := hD.const_mul (F u)
    have e2 : HasDerivAt (fun h => F h * F u) (D * F u) 0 := hD.mul_const (F u)
    have e3 : (fun h => F u * F h) = fun h => F h * F u := funext fun h => by
      rw [← hadd, ← hadd, add_comm]
    rw [e3] at e1
    exact e1.unique e2
  have key : ∀ (P Q : ℝ → A) (X Y : A), (∀ u, HasDerivAt P (P u * X) u) → (∀ u, HasDerivAt Q (Y * Q u) u) →
      (∀ u, P u * X * Q u + P u * (Y * Q u) = 0) → P 0 * Q 0 = 1 → ∀ u, P u * Q u = 1 := by
    intro P Q X Y hP hQ hPQ h00 u
    have hG : ∀ u, HasDerivAt (fun u => P u * Q u) 0 u := by
      intro u
      have h := (hP u).mul (hQ u)
      convert h using 1
      all_goals first
        | rfl
        | exact (hPQ u).symm
    have h := is_const_of_deriv_eq_zero (f := fun u => P u * Q u) (fun x => (hG x).differentiableAt)
      (fun x => (hG x).deriv) u 0
    rw [show P u * Q u = P 0 * Q 0 from h, h00]
  have hE1 : ∀ u : ℝ, HasDerivAt (fun u : ℝ => NormedSpace.exp (u • -D)) (NormedSpace.exp (u • -D) * (-D)) u := by
    intro u
    first
    | exact hasDerivAt_exp_smul_const (𝕂 := ℝ) (-D) u
    | exact hasDerivAt_exp_smul_const (-D) u
  have hE2 : ∀ u : ℝ, HasDerivAt (fun u : ℝ => NormedSpace.exp (u • -D)) ((-D) * NormedSpace.exp (u • -D)) u := by
    intro u
    first
    | exact hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-D) u
    | exact hasDerivAt_exp_smul_const' (-D) u
  have hE3 : ∀ u : ℝ, HasDerivAt (fun u : ℝ => NormedSpace.exp (u • D)) (NormedSpace.exp (u • D) * D) u := by
    intro u
    first
    | exact hasDerivAt_exp_smul_const (𝕂 := ℝ) D u
    | exact hasDerivAt_exp_smul_const D u
  have hder' : ∀ u, HasDerivAt F (D * F u) u := fun u => by rw [← hcomm u]; exact hder u
  have h1 := key (fun u : ℝ => NormedSpace.exp (u • -D)) F (-D) D hE1 hder'
    (fun u => by simp only [mul_neg, neg_mul, mul_assoc, neg_add_cancel]) (by simp [h0]) t
  have h2 := key (fun u : ℝ => NormedSpace.exp (u • D)) (fun u : ℝ => NormedSpace.exp (u • -D)) D (-D) hE3 hE2
    (fun u => by simp only [mul_neg, neg_mul, mul_assoc, add_neg_cancel]) (by simp) t
  calc F t = (NormedSpace.exp (t • D) * NormedSpace.exp (t • -D)) * F t := by rw [h2, one_mul]
    _ = NormedSpace.exp (t • D) * (NormedSpace.exp (t • -D) * F t) := by rw [mul_assoc]
    _ = NormedSpace.exp (t • D) := by rw [h1, mul_one]
end ReciprocityTheory.ChartRestriction.DS.HW
end
end

set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.HW
theorem _root_.solution {ε : Fin n → Bool} {Λ : Fin n → ℝ} (T : KType ε Λ) :
    Formalism.MainNotions.S.IsWtOn (Formalism.REAL.Kset ε) (torepSig T) Λ T.w := by
  intro θ _
  classical
  obtain ⟨d, hd⟩ : ∃ d : Fin n → ℂ, d = fun b => (θ b : ℂ) * Complex.I := ⟨_, rfl⟩
  have hmem : ∀ t : ℝ, Matrix.diagonal (fun b => Complex.exp (((t * θ b : ℝ) : ℂ) * Complex.I)) ∈ Kset ε :=
    fun t => diag_mem_lemma_3 _ fun b => expI_lemma_4 (t * θ b)
  have hexp : ∀ t : ℝ, NormedSpace.exp ((t : ℂ) • Matrix.diagonal d) =
      Matrix.diagonal (fun b => Complex.exp (((t * θ b : ℝ) : ℂ) * Complex.I)) := by
    intro t
    have h1 : (t : ℂ) • Matrix.diagonal d = Matrix.diagonal (fun b => (((t * θ b : ℝ) : ℂ) * Complex.I)) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, hd, smul_eq_mul]
        push_cast
        ring
      · rw [Matrix.smul_apply, Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hij, smul_zero]
    rw [h1, torep_exp_diag]
  have hX : inK ε (Matrix.diagonal d) := torep_inK_diag ε d (fun b => by
    simp only [hd]
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
    ring)
  let γ : ℝ → KG ε := fun t => torepK ε (hmem t)
  have hγ : ∀ t : ℝ, toMK (γ t) = NormedSpace.exp ((t : ℂ) • Matrix.diagonal d) := fun t => by
    rw [hexp t]
    rfl
  have hF := T.hasDeriv _ hX γ hγ
  let F : ℝ → (T.V →L[ℂ] T.V) := fun t => ((T.τ (γ t) : unitary (T.V →L[ℂ] T.V)) : T.V →L[ℂ] T.V)
  have hmat : ∀ s t : ℝ, Matrix.diagonal (fun b => Complex.exp ((((s + t) * θ b : ℝ) : ℂ) * Complex.I)) =
      Matrix.diagonal (fun b => Complex.exp (((s * θ b : ℝ) : ℂ) * Complex.I)) *
        Matrix.diagonal (fun b => Complex.exp (((t * θ b : ℝ) : ℂ) * Complex.I)) := by
    intro s t
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext b
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hadd : ∀ s t, F (s + t) = F s * F t := by
    intro s t
    simp only [F, γ]
    rw [torepK_congr_lemma_6 ε (hmem (s + t)) (kset_mul_lemma (hmem s) (hmem t)) (hmat s t),
      torepK_mul_lemma_2 ε (hmem s) (hmem t) (kset_mul_lemma (hmem s) (hmem t)), map_mul]
    try rfl
  have hone : Matrix.diagonal (fun b => Complex.exp ((((0 : ℝ) * θ b : ℝ) : ℂ) * Complex.I)) = 1 := by
    rw [← Matrix.diagonal_one]
    congr 1
    funext b
    simp
  have h0 : F 0 = 1 := by
    simp only [F, γ]
    rw [torepK_congr_lemma_6 ε (hmem 0) (torep_one_mem ε) hone, torepK_one_lemma_7, map_one]
    try rfl
  have hD1 : F 1 = NormedSpace.exp (T.dτ (Matrix.diagonal d)) := by
    rw [oneParam_lemma_5 F _ hadd h0 hF 1, one_smul]
  have hDw : T.dτ (Matrix.diagonal d) T.w = (((∑ a, Λ a * θ a : ℝ) : ℂ) * Complex.I) • T.w := by
    rw [torep_diag_sum d, map_sum, ContinuousLinearMap.sum_apply]
    simp only [map_smul, ContinuousLinearMap.smul_apply, T.w_wt, smul_smul, hd]
    rw [← Finset.sum_smul]
    congr 1
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  have hm1 : Matrix.diagonal (fun a => Complex.exp ((θ a : ℂ) * Complex.I)) =
      Matrix.diagonal (fun b => Complex.exp (((1 * θ b : ℝ) : ℂ) * Complex.I)) := by
    congr 1
    funext b
    rw [one_mul]
  rw [hm1, torepSig_of_mem T (hmem 1)]
  show F 1 T.w = _
  rw [hD1, torep_exp_eigen _ T.w _ hDw, ← Complex.exp_eq_exp_ℂ]
end ReciprocityTheory.ChartRestriction.DS.HW
