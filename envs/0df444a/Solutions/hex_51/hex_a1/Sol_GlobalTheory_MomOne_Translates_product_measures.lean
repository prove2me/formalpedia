-- Prove2me | solution 1 for GlobalTheory.MomOne.Translates.product_measures
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:34:20.506811+00:00
-- url     : https://prove2.me/submissions/f6cff274-ccc8-45ff-8643-603a19112359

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
import Theorems.hex_71.hex_b3.Thm_GlobalTheory_MomOne_Translates_primeTo_add
import Theorems.hex_5f.hex_2d.Thm_GlobalTheory_MomOne_Translates_primeTo_neg
import Theorems.hex_0f.hex_8e.Thm_GlobalTheory_MomOne_Translates_thetaTranslation_comp_eq_cocycle_mul
import Theorems.hex_ff.hex_b8.Thm_GlobalTheory_MomOne_Translates_cmLatticeTranslationOperator_eq_phase_mul_neg_comp
import Theorems.hex_8b.hex_80.Thm_GlobalTheory_MomOne_Translates_family_scale
import Theorems.hex_a1.hex_e1.Thm_GlobalTheory_MomOne_Translates_comb_translate
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_20.hex_f2.Thm_GlobalTheory_MomOne_ProdMeasure_measure_of_products
import Theorems.hex_ea.hex_f4.Thm_GlobalTheory_MomOne_translate_norm_prod_le
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_65.hex_0c.Thm_GlobalTheory_T_cmLattice_heisenberg_relations_one_variable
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
theorem _root_.solution (d : ℕ) (ι : ℂ ≃+* ℂ_[q]) (δ : ℂ) (Ω : ℂ_[q]) (θ : ℂ → ℂ) (hd : 0 < d) (hδ : δ ≠ 0)
    (hΩ : Ω ≠ 0) (hθ : Differentiable ℂ θ) (hL : ThetaLaws ι d (Ω / ι δ) θ) {g m : ℕ} (a : Fin g → ℕ)
    (c : Fin m → ℂ) (t : Fin m → Fin g → ℂ) (ht : ∀ j i, PrimeTo d q (t j i)) :
    ∃ N : ℝ, ∀ τ : Fin g → ℂ, (∀ i, PrimeTo d q (τ i)) →
      ∃ μ : C(Fin g → ℤ_[q], ℂ_[q]) →L[ℂ_[q]] ℂ_[q], ‖μ‖ = N ∧
        ∀ (n s : ℕ) (y : Fin g → ℂ), Nat.Coprime s q → (∀ j i, InOK d ((s : ℂ) * (τ i + t j i))) →
          (∀ i, Good ι d n s (y i)) → ∀ (k : ℕ) (ys : Fin k → Fin g → ℂ) (F : C(Fin g → ℤ_[q], ℂ_[q])),
          (∀ A, F A = (∏ i, ι (kap1 d 1 (y i)) ^ (PadicInt.toZModPow n (A i)).val) *
            ∏ l, (Ω⁻¹ * ∑ i, ι (ys l i) * GlobalTheory.MomOne.zc (A i))) →
          ι (iteratedFDeriv ℂ k (fun z : Fin g → ℂ =>
            ∑ j, c j * ∏ i, W1 d (y i) (U1 d (τ i) (U1 d (t j i) θ)) (z i) ^ a i) 0 (fun l => δ⁻¹ • ys l)) = μ F := by
  have hU : ∀ x F, Differentiable ℂ F → Differentiable ℂ (U1 d x F) := fun x F h =>
    ((GlobalTheory.T.cmLattice_heisenberg_relations_one_variable d hd).2.2.1 x F h).1
  obtain ⟨μ₀, h₀, -⟩ := ProdMeasure.measure_of_products d q ι δ Ω θ hd hδ hΩ hθ hL g m a c t ht
  refine ⟨‖μ₀‖, fun τ hτ => ?_⟩
  have ht' : ∀ j i, PrimeTo d q (τ i + t j i) := fun j i => primeTo_add (hτ i) (ht j i)
  obtain ⟨μ, h₁, h₂⟩ := ProdMeasure.measure_of_products d q ι δ Ω θ hd hδ hΩ hθ hL g m a
    (fun j => c j * ∏ i, rho d (τ i) (t j i) ^ a i) (fun j i => τ i + t j i) ht'
  refine ⟨μ, le_antisymm ?_ ?_, fun n s y hs hst hy k ys F hF => ?_⟩
  · refine (h₁ _ (norm_nonneg _)).2 fun ν => ?_
    have := translate_norm_prod_le d q ι _ θ hL g m a (fun j => ι (c j)) t τ _ ht hτ
      ((h₀ _ (norm_nonneg _)).1 le_rfl) ν
    simp only [thetaTranslation_comp_eq_cocycle_mul hd] at this
    rwa [family_scale ι _ a c (fun j i => rho d (τ i) (t j i)) (fun j i => U1 d (τ i + t j i) θ)
      (fun j i => hU _ _ hθ)] at this
  · refine (h₀ _ (norm_nonneg _)).2 fun ν => ?_
    have := translate_norm_prod_le d q ι _ θ hL g m a _ (fun j i => τ i + t j i) (fun i => -τ i) _ ht'
      (fun i => primeTo_neg (hτ i)) ((h₁ _ (norm_nonneg _)).1 le_rfl) ν
    rw [← family_scale ι _ a c (fun j i => rho d (τ i) (t j i)) (fun j i => U1 d (-τ i) (U1 d (τ i + t j i) θ))
      (fun j i => hU _ _ (hU _ _ hθ))] at this
    simpa only [← cmLatticeTranslationOperator_eq_phase_mul_neg_comp hd] using this
  · rw [comb_translate hd]
    exact h₂ n s y hs hst hy k ys F hF
end GlobalTheory.MomOne.Translates
