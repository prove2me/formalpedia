-- Prove2me | solution 1 for GlobalTheory.MomOne.Translates.theta_in_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:45:46.988679+00:00
-- url     : https://prove2.me/submissions/266f70bb-7b21-4abd-ad73-6319279a45c8

import Mathlib
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_ae.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IteratedFDerivCombMem
import Definitions.hex_27.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MeasureOfProducts
import Definitions.hex_5e.hex_64.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormSumProdLeOfCoord
import Definitions.hex_f2.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DifferentiableU1
import Definitions.hex_67.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLawsStatement
import Definitions.hex_85.hex_51.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmLatticeHeisenbergRelationsOneVariableStatement
import Definitions.hex_08.hex_af.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ImagQuadraticMaximalOrderArithmeticAtSplitPrimeStatement
import Definitions.hex_fb.hex_63.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ThetaVectorsSetupExistsEqSmulStatement
import Definitions.hex_05.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HeisenbergOperatorsOrthogonalFrameCoordsStatement
import Definitions.hex_aa.hex_33.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsOrthogonalFrameNormsCoprimeOfUnimodularStatement
import Definitions.hex_cb.hex_76.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmThetaOperatorInvariantOfLiftCongrOneStatement
import Definitions.hex_4e.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsPadicIntFrameChangeEtaleBasisStatement
import Definitions.hex_fc.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCmThetaEqSumProdTranslatesStatement
import Definitions.hex_8a.hex_10.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TorsionLiftPairingInOrthogonalFrameStatement
import Definitions.hex_65.hex_90.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmLatticeTranslationOperatorEqPhaseMulNegComp
import Theorems.hex_fc.hex_d9.Thm_GlobalTheory_MomOne_Translates_eq_zero_of_jets
import Theorems.hex_e6.hex_73.Thm_GlobalTheory_MomOne_Translates_primeTo_common
import Theorems.hex_9f.hex_23.Thm_GlobalTheory_MomOne_Translates_product_algebraic
import Theorems.hex_a2.hex_08.Thm_GlobalTheory_MomOne_Translates_good_zero
import Theorems.hex_4b.hex_ac.Thm_GlobalTheory_MomOne_Translates_cmLatticeWeylOperator_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c0.hex_28.Thm_GlobalTheory_MomOne_ShiftComp_Hom_comp
import Theorems.hex_65.hex_0c.Thm_GlobalTheory_T_cmLattice_heisenberg_relations_one_variable
import Theorems.hex_cd.hex_72.Thm_GlobalTheory_T_exists_cmTheta_eq_sum_prod_translates
import Theorems.hex_22.hex_f4.Thm_GlobalTheory_T_heisenbergOperators_orthogonalFrame_coords
import Theorems.hex_0d.hex_c4.Thm_GlobalTheory_T_theta_vectors_setup_exists_eq_smul
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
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
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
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
open PowerSeries GlobalTheory.MomOne Formalism.L2.Ker.JMB
open scoped ComplexConjugate BigOperators Topology
noncomputable section
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.Translates
variable {q : ℕ} [Fact q.Prime]
namespace GlobalTheory.MomOne.Translates
theorem _root_.solution (ι : ℂ ≃+* ℂ_[q]) (δ : ℂ) (θ : ℂ → ℂ) {g : ℕ} (S : Setup g) (hO : S.Ok)
    (hS : Split S.d q) (hθ : IsTh S.d θ) (hδ : δ ≠ 0)
    (hL : ∀ ι' : ℂ ≃+* ℂ_[q], ∃ Ω' : ℂ_[q], ‖Ω'‖ = 1 ∧ ThetaLaws ι' S.d (Ω' / ι' δ) θ)
    (x : Fin g → Fin g → ℂ) (a : Fin g → ℕ) (hx : ∀ i, x i ∈ S.La)
    (hxx : ∀ i j, beta S.d S.Hm (x i) (x j) = if i = j then (a i : ℂ) else 0)
    (ha : ∀ i, 0 < a i ∧ Nat.Coprime (a i) q) (e : (Fin g → ℂ) → ℂ) (he : S.IsTheta e) (hj : S.AlgJets δ e) :
    ∃ (m : ℕ) (r : Fin m → ℂ) (t : Fin m → Fin g → ℂ), (∀ j, r j ∈ Qbar) ∧ (∀ j i, PrimeTo S.d q (t j i)) ∧
      ∀ z : Fin g → ℂ, e (∑ i, z i • x i) = ∑ j, r j * ∏ i, U1 S.d (t j i) θ (z i) ^ a i := by
  have hd := hO.1.pos
  obtain ⟨m, r, t, Θ, hΘ, hne, hr, ht, hz⟩ := GlobalTheory.T.exists_cmTheta_eq_sum_prod_translates q g S x a θ Fact.out hO hx hxx ha hθ
  obtain ⟨c, rfl⟩ := GlobalTheory.T.theta_vectors_setup_exists_eq_smul g S e Θ hO he hΘ hne
  obtain ⟨C1, -, -, C4⟩ := GlobalTheory.T.heisenbergOperators_orthogonalFrame_coords g S x a hd hxx fun i => (ha i).1
  have hc : c ∈ Qbar := by
    by_contra hc
    have hΦ : ContDiff ℂ ⊤ (fun z : Fin g → ℂ => Θ (∑ i, z i • x i)) := hΘ.1.comp (by fun_prop)
    have h0 := eq_zero_of_jets _ hΦ δ hδ fun k σ => by
      obtain ⟨s, hs, hst⟩ := primeTo_common (d := S.d) (q := q) (fun p : Fin m × Fin g => t p.1 p.2)
        fun p => ht _ _
      have h1 := product_algebraic S.d ι δ θ hO.1 hO.2.1 hS hθ hδ hL a r hr t ht 0
        (fun i => ⟨1, one_pos, Nat.coprime_one_left _, 0, 0, by simp⟩) 0 s 0 hs
        (fun j i => by simpa using hst (j, i)) (fun i => good_zero ι _ _) k (fun l => Pi.single (σ l) 1)
        (fun l i => by
          rw [Pi.single_apply]; split_ifs
          exacts [one_mem _, zero_mem _])
      simp only [Pi.zero_apply, cmLatticeWeylOperator_zero hd, (GlobalTheory.T.cmLattice_heisenberg_relations_one_variable S.d hd).2.1, ← hz] at h1
      have h2 := hj k (fun l => x (σ l)) fun l => ⟨1, one_pos, by simpa using hx _⟩
      have e1 : (fun l => δ⁻¹ • x (σ l)) =
          fun l => ∑ i, (δ⁻¹ • (Pi.single (σ l) 1 : Fin g → ℂ)) i • x i := by
        funext l; simp [Pi.single_apply, ite_smul]
      rw [e1, C4 _ he.1] at h2
      have e2 : (fun z : Fin g → ℂ => (c • Θ) (∑ i, z i • x i)) = c • fun z : Fin g → ℂ => Θ (∑ i, z i • x i) := rfl
      rw [e2, iteratedFDeriv_const_smul_apply (hΦ.of_le le_top).contDiffAt, smul_apply, smul_eq_mul] at h2
      by_contra hn
      apply hc
      have := div_mem h2 h1
      rwa [mul_div_cancel_right₀ _ hn] at this
    apply hne
    funext v
    have := congrFun h0 fun i => beta S.d S.Hm v (x i) / (a i : ℂ)
    rw [C1 v]; exact this
  refine ⟨m, fun j => c * r j, t, fun j => mul_mem hc (hr j), ht, fun z => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, hz, Finset.mul_sum, mul_assoc]
end GlobalTheory.MomOne.Translates
