-- Prove2me | solution 1 for PositivityTheory.SA.dense_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:09:27.361472+00:00
-- url     : https://prove2.me/submissions/84607dba-436f-4490-ad38-9112f0fadb10

import Definitions.hex_9b.hex_24.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CayleyTransformUnitarySkewInvolutive
import Definitions.hex_f1.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitaryClassRepTrivialAtCm
import Definitions.hex_76.hex_7c.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_UnitaryDensity_Cayley
import Theorems.hex_9c.hex_2f.Thm_P2M_PositivityTheory_SA_map_inv__5f72bc18eeed
import Theorems.hex_1c.hex_c6.Thm_P2M_PositivityTheory_SA_map_smul__0d61ecbab5e1
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_a2.hex_b3.Thm_GlobalTheory_CayleyInv_cayley_transform
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_87.hex_91.Thm_GlobalTheory_NormOneInfinite_normOne_infinite
import Theorems.hex_d7.hex_73.Thm_GlobalTheory_NormSum_RepAt_exists_unit_det
import Theorems.hex_cf.hex_84.Thm_GlobalTheory_NormSum_RepAt_normOne_infinite
import Theorems.hex_c6.hex_e0.Thm_P2M_GlobalTheory_UnRep_WeakApprox_map_inv__258392d9c0ad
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open PositivityTheory PositivityTheory.SA
open Matrix Filter Topology
namespace PositivityTheory.SA
theorem _root_.solution {K R : Type} [Field K] [CharZero K] [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [IsArtinianRing R] [Nontrivial R] (ι : K →+* R) (hd : DenseRange ι) (c : K →+* K) (σ : R →+* R)
    (hσι : ∀ x, σ (ι x) = ι (c x)) (hc : ∀ x, c (c x) = x) (hne : ∃ z, c z ≠ z) (hσ : ∀ x, σ (σ x) = x)
    (cσ : Continuous σ) (hu : ∀ x : R, IsUnit x → (∀ᶠ y in 𝓝 x, IsUnit y) ∧ ContinuousAt Ring.inverse x) {n : ℕ}
    (G : Matrix (Fin n) (Fin n) K) (hG : (G.map c)ᵀ = G) (hdet : G.det ≠ 0) (g : Matrix (Fin n) (Fin n) R)
    (hg : gᵀ * G.map ι * g.map σ = G.map ι) :
    g ∈ closure {M | ∃ γ : Matrix (Fin n) (Fin n) K, γᵀ * G * γ.map c = G ∧ M = γ.map ι} := by
  have hmm : ∀ A : Matrix (Fin n) (Fin n) K, (A.map ι).map σ = (A.map c).map ι := fun A => Matrix.ext fun _ _ => hσι _
  have hdet' : IsUnit (G.map ι).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact hdet.isUnit.map ι
  have h2 : IsUnit (2 : R) := by simpa [map_ofNat] using (two_ne_zero (α := K)).isUnit.map ι
  obtain ⟨c1, c2, -, -⟩ := GlobalTheory.CayleyInv.cayley_transform R σ n (G.map ι) hσ
    (by rw [hmm, ← transpose_map, hG]) hdet' h2
  obtain ⟨-, -, d3, d4⟩ := GlobalTheory.CayleyInv.cayley_transform K c n G hc hG hdet.isUnit (two_ne_zero (α := K)).isUnit
  obtain ⟨lam, ⟨hlam, -⟩, hl⟩ := GlobalTheory.NormSum.RepAt.exists_unit_det ι g _ (GlobalTheory.NormSum.RepAt.normOne_infinite c hc hne)
  have hl0 : lam ≠ 0 := left_ne_zero_of_mul_eq_one hlam
  have hl1 : ι lam * σ (ι lam) = 1 := by rw [hσι, ← map_mul, hlam, map_one]
  obtain ⟨hS, hS1⟩ := c1 (ι lam • g) (by
    rw [map_smul₀, transpose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, hl1, one_smul, hg]) hl
  have hS2 := c2 _ hl
  set S := (1 - ι lam • g) * (1 + ι lam • g)⁻¹
  let P : Matrix (Fin n) (Fin n) R → Matrix (Fin n) (Fin n) R :=
    fun A => ι 2⁻¹ • (A - (G.map ι * A.map σ * (G.map ι)⁻¹)ᵀ)
  have cP : Continuous P := (continuous_id.sub (((continuous_const.matrix_mul (continuous_id.matrix_map cσ)).matrix_mul
    continuous_const).matrix_transpose)).const_smul (ι 2⁻¹)
  have PS : P S = S := by
    have e : G.map ι * S.map σ * (G.map ι)⁻¹ = -Sᵀ := by
      rw [eq_neg_of_add_eq_zero_right hS, Matrix.neg_mul, Matrix.mul_assoc, mul_nonsing_inv _ hdet', Matrix.mul_one]
    simp only [P]
    rw [e, transpose_neg, transpose_transpose, sub_neg_eq_add, ← two_smul R S, smul_smul, ← map_ofNat ι 2, ← map_mul,
      inv_mul_cancel₀ two_ne_zero, map_one, one_smul]
  have c3 : Continuous fun A => 1 + P A := continuous_const.add cP
  have hS1' : IsUnit (1 + P S).det := by rwa [PS]
  have hf : Tendsto (fun A => ι lam⁻¹ • ((1 - P A) * (1 + P A)⁻¹)) (𝓝 S) (𝓝 g) := by
    have : ContinuousAt (fun A => ι lam⁻¹ • ((1 - P A) * (1 + P A)⁻¹)) S :=
      ((continuous_const.sub cP).continuousAt.mul (ContinuousAt.comp (f := fun A => 1 + P A)
        (continuousAt_matrix_inv _ (hu _ hS1').2) c3.continuousAt)).const_smul (ι lam⁻¹)
    have e : ι lam⁻¹ • ((1 - P S) * (1 + P S)⁻¹) = g := by
      rw [PS, hS2, smul_smul, ← map_mul, inv_mul_cancel₀ hl0, map_one, one_smul]
    exact e ▸ this.tendsto
  have hD : DenseRange fun A : Matrix (Fin n) (Fin n) K => A.map ι := DenseRange.piMap fun _ => DenseRange.piMap fun _ => hd
  refine mem_closure_of_frequently_of_tendsto (((mem_closure_iff_frequently.1 (hD S)).and_eventually
    (c3.matrix_det.continuousAt.eventually (hu _ hS1').1)).mono ?_) hf
  rintro _ ⟨⟨A, rfl⟩, hA⟩
  let T : Matrix (Fin n) (Fin n) K := (2⁻¹ : K) • (A - (G * A.map c * G⁻¹)ᵀ)
  have hT : T.map ι = P (A.map ι) := by
    simp only [T, P]
    rw [map_smul₀, Matrix.map_sub _ (map_sub ι), transpose_map, Matrix.map_mul, Matrix.map_mul, map_inv' ι hdet, hmm]
  have h1 : (1 + T).map ι = 1 + P (A.map ι) := by
    rw [Matrix.map_add _ (map_add ι), Matrix.map_one _ (map_zero ι) (map_one ι), hT]
  have h0 : (1 + T).det ≠ 0 := fun z => by
    rw [← h1, ← RingHom.mapMatrix_apply, ← RingHom.map_det, z, map_zero] at hA
    exact not_isUnit_zero hA
  have hsk : Tᵀ * G + G * T.map c = 0 := by
    simp only [T]
    rw [map_smul₀, map_inv₀, map_ofNat, transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, d4, smul_zero]
  refine ⟨lam⁻¹ • ((1 - T) * (1 + T)⁻¹), ?_, ?_⟩
  · rw [map_smul₀, transpose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, d3 T hsk h0.isUnit,
      map_inv₀, ← mul_inv, hlam, inv_one, one_smul]
  · rw [map_smul₀, Matrix.map_mul, map_inv' ι h0, h1, Matrix.map_sub _ (map_sub ι),
      Matrix.map_one _ (map_zero ι) (map_one ι), hT]
end PositivityTheory.SA
