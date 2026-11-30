-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.OfTwo.exists_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:44:55.228396+00:00
-- url     : https://prove2.me/submissions/d092df1d-7997-490c-8d40-eeeccdec546b

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_fc.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjMemSupp
import Definitions.hex_7f.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjTransposeFrameEmbedding
import Definitions.hex_27.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsOfConjEq
import Theorems.hex_c3.hex_b7.Thm_GlobalTheory_CompanionTheory_PlaneSA_OfTwo_conj_conj
import Theorems.hex_5b.hex_8d.Thm_GlobalTheory_CompanionTheory_PlaneSA_OfTwo_exists_of_conj_eq
import Theorems.hex_47.hex_9a.Thm_GlobalTheory_CompanionTheory_PlaneSA_OfTwo_exists_orth
import Theorems.hex_4e.hex_d5.Thm_GlobalTheory_CompanionTheory_PlaneSA_OfTwo_sum_row
import Theorems.hex_c8.hex_1a.Thm_GlobalTheory_CompanionTheory_PlaneSA_OfTwo_conj_row
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Formalism.UG Sa2 Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.OfTwo
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {M : ℕ} {J : Matrix (Fin M) (Fin M) E}
namespace GlobalTheory.CompanionTheory.PlaneSA.OfTwo
theorem _root_.solution (hcm : IsCMExt F E σ) (hJ : IsHermND σ J) {u₀ u₁ : Fin M → E} (hd : PlaneND σ J u₀ u₁) :
    ∃ (β : F) (a : E) (V : Matrix (Fin M) (Fin 2) E) (P : Matrix (Fin 2) (Fin M) E),
      β ≠ 0 ∧ a ≠ 0 ∧ IsFrame (σ : E →+* E) J (J2 E β) a V P ∧
      ∀ x : Fin M → E, (hf σ J u₀ x = 0 ∧ hf σ J u₁ x = 0) ↔ P.mulVec x = 0 := by
  have hσ := conj_conj hcm
  obtain ⟨v₀, v₁, a, b, ha, hb, h1, h2, h3, h4, h5⟩ :=
    exists_orth hσ hJ.1 (fun x hx => exists_of_conj_eq hcm hx) hd
  set A := algebraMap F E a with hAd
  set B := algebraMap F E b with hBd
  have hA : A ≠ 0 := by rw [hAd]; exact (map_ne_zero _).2 ha
  have hB : B ≠ 0 := by rw [hBd]; exact (map_ne_zero _).2 hb
  have hσA : σ A = A := σ.commutes a
  have hσB : σ B = B := σ.commutes b
  let V : Matrix (Fin M) (Fin 2) E := fun i k => ![v₀ i, v₁ i] k
  let P : Matrix (Fin 2) (Fin M) E := fun k j => ![A⁻¹ * rowJ σ J v₀ j, B⁻¹ * rowJ σ J v₁ j] k
  have hK : J2 E (-b / a) = !![1, 0; 0, B / A] := by
    simp [J2, map_div₀, map_neg, hAd, hBd, neg_div]
  refine ⟨-b / a, A, V, P, div_ne_zero (neg_ne_zero.2 hb) ha, hA, ⟨?_, ?_, ?_⟩, fun x => (h5 x).trans ?_⟩
  · rw [Matrix.one_fin_two]
    refine Matrix.ext fun k l => ?_
    rw [Matrix.mul_apply]
    fin_cases k <;> fin_cases l
    · change ∑ j, (A⁻¹ * rowJ σ J v₀ j) * v₀ j = 1
      rw [sum_row, h1, inv_mul_cancel₀ hA]
    · change ∑ j, (A⁻¹ * rowJ σ J v₀ j) * v₁ j = 0
      rw [sum_row, h3, mul_zero]
    · change ∑ j, (B⁻¹ * rowJ σ J v₁ j) * v₀ j = 0
      rw [sum_row, h4, mul_zero]
    · change ∑ j, (B⁻¹ * rowJ σ J v₁ j) * v₁ j = 1
      rw [sum_row, h2, inv_mul_cancel₀ hB]
  · rw [hK]
    refine Matrix.ext fun i k => ?_
    rw [Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases k
    · change ∑ j, J i j * v₀ j = A • (σ (A⁻¹ * rowJ σ J v₀ i) * 1 + σ (B⁻¹ * rowJ σ J v₁ i) * 0)
      simp only [map_mul, map_inv₀, RingHom.coe_coe, hσA, conj_row hσ hJ.1, smul_eq_mul]
      field_simp
      simp
    · change ∑ j, J i j * v₁ j = A • (σ (A⁻¹ * rowJ σ J v₀ i) * 0 + σ (B⁻¹ * rowJ σ J v₁ i) * (B / A))
      simp only [map_mul, map_inv₀, hσB, conj_row hσ hJ.1, smul_eq_mul]
      field_simp
      simp
  · rw [hK]
    refine Matrix.ext fun k j => ?_
    rw [Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases k
    · change ∑ i, σ (v₀ i) * J i j = A • (1 * (A⁻¹ * rowJ σ J v₀ j) + 0 * (B⁻¹ * rowJ σ J v₁ j))
      change rowJ σ J v₀ j = _
      simp only [smul_eq_mul]
      field_simp
      simp
    · change ∑ i, σ (v₁ i) * J i j = A • (0 * (A⁻¹ * rowJ σ J v₀ j) + (B / A) * (B⁻¹ * rowJ σ J v₁ j))
      change rowJ σ J v₁ j = _
      simp only [smul_eq_mul]
      field_simp
      simp
  · have e0 : P.mulVec x 0 = A⁻¹ * hf σ J v₀ x := sum_row _ _ _
    have e1 : P.mulVec x 1 = B⁻¹ * hf σ J v₁ x := sum_row _ _ _
    constructor
    · rintro ⟨g0, g1⟩
      funext k
      fin_cases k
      · change P.mulVec x 0 = 0
        rw [e0, g0, mul_zero]
      · change P.mulVec x 1 = 0
        rw [e1, g1, mul_zero]
    · intro g
      have g0 := congrFun g 0
      have g1 := congrFun g 1
      rw [e0] at g0
      rw [e1] at g1
      exact ⟨by simpa [hA] using g0, by simpa [hB] using g1⟩
end GlobalTheory.CompanionTheory.PlaneSA.OfTwo
