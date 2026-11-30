-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.qrA_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:24:21.539157+00:00
-- url     : https://prove2.me/submissions/1c6824a6-1d14-40c2-aa47-707ce4419658

import Definitions.hex_fa.hex_b3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriDens
import Definitions.hex_d9.hex_91.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_QrMapMeasurableSetImage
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
open Finset Matrix MeasureTheory InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {N : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (Z : Matrix (Fin N) (Fin N) ℂ) (hZ : Z.det ≠ 0) :
    ∃ Q : Matrix (Fin N) (Fin N) ℂ, ∃ t : TriCo N, Qᴴ * Q = 1 ∧ t ∈ triPos N ∧ Q * upMat t = Z := by
  classical
  let f : Fin N → EuclideanSpace ℂ (Fin N) := fun j => WithLp.toLp 2 (Z.col j)
  have hli : LinearIndependent ℂ f := by
    have h0 := Matrix.linearIndependent_cols_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det Z).2 (isUnit_iff_ne_zero.2 hZ))
    exact h0.map' (WithLp.linearEquiv 2 ℂ (Fin N → ℂ)).symm.toLinearMap (LinearEquiv.ker _)
  have hdim : Module.finrank ℂ (EuclideanSpace ℂ (Fin N)) = Fintype.card (Fin N) := by simp
  let b := InnerProductSpace.gramSchmidtOrthonormalBasis hdim f
  have hgs : ∀ j, InnerProductSpace.gramSchmidt ℂ f j ≠ 0 := fun j =>
    InnerProductSpace.gramSchmidt_ne_zero j hli
  have hb : ∀ i, b i = InnerProductSpace.gramSchmidtNormed ℂ f i := by
    intro i
    refine InnerProductSpace.gramSchmidtOrthonormalBasis_apply hdim ?_
    intro h
    have := InnerProductSpace.gramSchmidtNormed_unit_length i hli
    rw [h, norm_zero] at this
    exact zero_ne_one this
  obtain ⟨Q, hQdef⟩ : ∃ Q : Matrix (Fin N) (Fin N) ℂ, ∀ a i, Q a i = (b i).ofLp a :=
    ⟨Matrix.of fun a i => (b i).ofLp a, fun _ _ => rfl⟩
  obtain ⟨R, hRdef⟩ : ∃ R : Matrix (Fin N) (Fin N) ℂ, ∀ i j, R i j = inner ℂ (b i) (f j) :=
    ⟨Matrix.of fun i j => inner ℂ (b i) (f j), fun _ _ => rfl⟩
  have hRup : R.IsUpperTriangular := by
    intro i j hji
    rw [hRdef]
    exact InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular hdim f hji
  have hself : ∀ j, inner ℂ (InnerProductSpace.gramSchmidt ℂ f j) (f j) =
      (‖InnerProductSpace.gramSchmidt ℂ f j‖ : ℂ) ^ 2 := by
    intro j
    have hf : f j = InnerProductSpace.gramSchmidt ℂ f j +
        ∑ i ∈ Finset.Iio j, (ℂ ∙ InnerProductSpace.gramSchmidt ℂ f i).starProjection (f j) := by
      rw [InnerProductSpace.gramSchmidt_def ℂ f j]
      abel
    rw [hf, inner_add_right, inner_sum, Finset.sum_eq_zero (fun i hi => ?_), add_zero,
      inner_self_eq_norm_sq_to_K]
    · rfl
    · rw [Submodule.starProjection_singleton, inner_smul_right,
        InnerProductSpace.gramSchmidt_orthogonal ℂ f (ne_of_gt (Finset.mem_Iio.1 hi)), mul_zero]
  have hdiag : ∀ j, R j j = ((‖InnerProductSpace.gramSchmidt ℂ f j‖ : ℝ) : ℂ) := by
    intro j
    have ha : ‖InnerProductSpace.gramSchmidt ℂ f j‖ ≠ 0 := norm_ne_zero_iff.2 (hgs j)
    rw [hRdef, hb j, InnerProductSpace.gramSchmidtNormed, inner_smul_left, hself j]
    simp only [map_inv₀, RCLike.conj_ofReal, Complex.conj_ofReal]
    change (((‖InnerProductSpace.gramSchmidt ℂ f j‖ : ℝ) : ℂ))⁻¹ *
        ((‖InnerProductSpace.gramSchmidt ℂ f j‖ : ℝ) : ℂ) ^ 2 = ((‖InnerProductSpace.gramSchmidt ℂ f j‖ : ℝ) : ℂ)
    have hc : ((‖InnerProductSpace.gramSchmidt ℂ f j‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha
    rw [sq, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  have ht : triCoOf R ∈ triPos N := by
    intro j
    show 0 < (R j j).re
    rw [hdiag j, Complex.ofReal_re]
    exact norm_pos_iff.2 (hgs j)
  have hupR : upMat (triCoOf R) = R := by
    ext a c
    by_cases hac : a = c
    · subst hac
      simp only [upMat, triCoOf, if_true]
      rw [hdiag a, Complex.ofReal_re]
    · by_cases h : a < c
      · simp only [upMat, triCoOf, if_neg hac, dif_pos h]
      · simp only [upMat, if_neg hac, dif_neg h]
        exact (hRup (lt_of_le_of_ne (not_lt.1 h) (Ne.symm hac))).symm
  have hQ : Qᴴ * Q = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    have e := (orthonormal_iff_ite.1 b.orthonormal) i j
    rw [PiLp.inner_apply] at e
    rw [Matrix.one_apply, ← e]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.conjTranspose_apply, hQdef, hQdef, RCLike.inner_apply, Complex.star_def]
    ring
  have hQR : Q * R = Z := by
    ext a j
    rw [Matrix.mul_apply]
    have e := congrArg (fun v : EuclideanSpace ℂ (Fin N) => v.ofLp a) (b.sum_repr' (f j))
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      f, PiLp.toLp_apply, Matrix.col_apply] at e
    rw [← e]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hQdef, hRdef]
    ring
  exact ⟨Q, triCoOf R, hQ, ht, by rw [hupR]; exact hQR⟩
end ReciprocityTheory.ChartRestriction.DS
