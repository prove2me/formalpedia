-- Prove2me | solution 1 for GlobalTheory.SepReal.CoefProjProof.extend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:17:54.890662+00:00
-- url     : https://prove2.me/submissions/6487d1bc-89bc-43b5-a939-69c8578924eb

import Mathlib
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
import Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
import Definitions.hex_db.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CoefficientProjection
import Theorems.hex_99.hex_72.Thm_GlobalTheory_SepReal_UnitaryMatrixFamily_exists_umat
import Theorems.hex_ef.hex_18.Thm_GlobalTheory_SepReal_UnitaryMatrixFamily_rep_one_apply
import Theorems.hex_2f.hex_82.Thm_GlobalTheory_SepReal_UnitaryMatrixFamily_rep_mul
import Theorems.hex_92.hex_63.Thm_GlobalTheory_SepReal_UnitaryMatrixFamily_rep_inner_left
import Theorems.hex_e3.hex_b1.Thm_GlobalTheory_SepReal_CoefProjProof_dense_orbit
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
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Ell
open scoped InnerProductSpace
open GlobalTheory.SepReal
noncomputable section
open GlobalTheory GlobalTheory.SepReal GlobalTheory.SepReal.CoefProjProof
open GlobalTheory.SepReal.UnitaryMatrixFamily
variable {n : ℕ} {ε' : Fin n → Bool} {H' K : Type} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
namespace GlobalTheory.SepReal.CoefProjProof
theorem _root_.solution (σ : Mat n → (H' →L[ℂ] H')) (ρ : Mat n → (K →L[ℂ] K)) (w : H') (ξ : K)
    (hσ : IsURepOn (UJset ε') σ) (hirr : IsIrredOn (UJset ε') σ) (hρ : IsURepOn (UJset ε') ρ) (hw : ‖w‖ = 1)
    (hξ : ∀ g : UJ ε', ⟪ξ, ρ (umat g) ξ⟫_ℂ = ⟪w, σ (umat g) w⟫_ℂ * ⟪ξ, ξ⟫_ℂ) :
    ∃ j : H' →L[ℂ] K, (∀ h ∈ UJset ε', ∀ a, j (σ h a) = ρ h (j a)) ∧ j w = ξ := by
  have hu : w ≠ 0 := by
    intro h; rw [h, norm_zero] at hw; exact zero_ne_one hw
  set A := Finsupp.linearCombination ℂ fun g : UJ ε' => σ (umat g) w with hA
  set B := Finsupp.linearCombination ℂ fun g : UJ ε' => ρ (umat g) ξ with hB
  have hd : DenseRange A := dense_orbit σ hσ hirr w hu
  have hgram : ∀ g h : UJ ε', ⟪ρ (umat g) ξ, ρ (umat h) ξ⟫_ℂ =
      ⟪σ (umat g) w, σ (umat h) w⟫_ℂ * ⟪ξ, ξ⟫_ℂ := by
    intro g h
    rw [rep_inner_left hρ, rep_inner_left hσ, ← rep_mul hρ, ← rep_mul hσ, hξ]
  have hn : ∀ c, ‖B c‖ = ‖ξ‖ * ‖A c‖ := by
    intro c
    have h : ⟪B c, B c⟫_ℂ = ⟪A c, A c⟫_ℂ * ⟪ξ, ξ⟫_ℂ := by
      simp only [hA, hB, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
        inner_smul_left, inner_smul_right, hgram, Finset.sum_mul, mul_assoc]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    have h' : ‖B c‖ ^ 2 = (‖ξ‖ * ‖A c‖) ^ 2 := by
      rw [mul_pow, mul_comm]; exact_mod_cast h
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h'
  have hT : ∀ c, B.extendOfNorm A (A c) = B c :=
    LinearMap.extendOfNorm_eq hd ⟨‖ξ‖, fun c => (hn c).le⟩
  have hg : ∀ g : UJ ε', B.extendOfNorm A (σ (umat g) w) = ρ (umat g) ξ := fun g => by
    simpa [hA, hB] using hT (Finsupp.single g 1)
  refine ⟨B.extendOfNorm A, fun s hs a => ?_, by simpa [rep_one_apply hσ, rep_one_apply hρ] using hg 1⟩
  obtain ⟨t, rfl⟩ := exists_umat hs
  have hlin : ((B.extendOfNorm A).comp (σ (umat t))).toLinearMap ∘ₗ A =
      ((ρ (umat t)).comp (B.extendOfNorm A)).toLinearMap ∘ₗ A := by
    apply Finsupp.lhom_ext
    intro g r
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_comp', Function.comp_apply,
      hA, Finsupp.linearCombination_single, map_smul]
    rw [← rep_mul hσ, hg, hg, rep_mul hρ]
  have hEq : (B.extendOfNorm A).comp (σ (umat t)) = (ρ (umat t)).comp (B.extendOfNorm A) := by
    apply DFunLike.coe_injective
    refine hd.equalizer ((B.extendOfNorm A).comp (σ (umat t))).continuous ((ρ (umat t)).comp (B.extendOfNorm A)).continuous ?_
    funext c
    exact LinearMap.congr_fun hlin c
  exact DFunLike.congr_fun hEq a
end GlobalTheory.SepReal.CoefProjProof
