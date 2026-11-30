-- Prove2me | solution 1 for Formalism.MainNotions.BridgeCPX.coefT_Cls
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:21:15.462725+00:00
-- url     : https://prove2.me/submissions/e0a5cf96-7bc7-45f7-8b83-9344d1ad1ae8

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_7b.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_RightDerivativeZeroOutsideSupport
import Definitions.hex_40.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_DecayHypothesisOfLargeConstants
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_df.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCPX
import Theorems.hex_ef.hex_55.Thm_Formalism_MainNotions_BridgeCPX_rep_mul
import Theorems.hex_7b.hex_c1.Thm_Formalism_MainNotions_BridgeCPX_rep_inner_left
import Theorems.hex_c8.hex_87.Thm_Formalism_MainNotions_BridgeCPX_Vsub_stable
import Theorems.hex_34.hex_2a.Thm_Formalism_MainNotions_BridgeCPX_kfin_mem_Vsub
import Theorems.hex_e4.hex_1c.Thm_Formalism_MainNotions_BridgeCPX_cay1
import Theorems.hex_a6.hex_ce.Thm_Formalism_MainNotions_BridgeCPX_cay2
import Theorems.hex_12.hex_72.Thm_Formalism_MainNotions_BridgeCPX_cj_mem
import Theorems.hex_d1.hex_57.Thm_Formalism_MainNotions_BridgeCPX_exists_UJ
import Theorems.hex_83.hex_b0.Thm_Formalism_MainNotions_BridgeCPX_clm_expand
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_33.hex_e2.Thm_Formalism_MainNotions_BridgeLemma_compact_to_unitary_hermitian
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open MeasureTheory Matrix Filter Topology
open scoped InnerProductSpace ContDiff Convolution
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCPX
open Formalism.MainNotions.S Formalism.REAL
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.MainNotions.BridgeLemma Formalism.MainNotions.PlaceDegreeData Formalism.BasicNotions
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
namespace Formalism.MainNotions.BridgeCPX
theorem _root_.solution {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool}
    {σ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (H →L[ℂ] H)}
    {Pc : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (hPc : IsCayleyU k r ε Pc)
    (hσ : IsURepOn (UJset ε) (fun g => σ (Pc⁻¹ * g * Pc))) (hirr : IsIrredOn (UJset ε) (fun g => σ (Pc⁻¹ * g * Pc)))
    (hadm : AdmProjAt ε (fun g => σ (Pc⁻¹ * g * Pc))) {w : H} (hw : w ≠ 0)
    {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
    {f : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (Wq →L[ℂ] Wp)} (hf : UnitaryLevelOperators.IsKFinCoefT σ f) :
    Cls (Formalism.QuantumDeterminants.Hpk k r) Pc hσ w f := by
  have hP : IsCay ε (Formalism.QuantumDeterminants.Hpk k r) Pc := ⟨hPc.2, hPc.1.2⟩
  have iP : Pc⁻¹ = Pcᴴ := Matrix.inv_eq_left_inv (cay1 hP)
  obtain ⟨a, ha, b, hb, P0, Q0, hQ, hP0, hfe⟩ := hf
  have kf : ∀ y : H, IsKFinHpk (k := k) (r := r) σ y → IsKFin ε (fun g => σ (Pc⁻¹ * g * Pc)) y := by
    rintro y ⟨S, hfd, hyS, hst⟩
    exact ⟨S, hfd, hyS, fun g hg u hu => hst _ (compact_to_unitary_hermitian _ _ _ Pc g hPc hg) u hu⟩
  obtain ⟨α, hα⟩ := exists_UJ (cj_mem hP ha)
  obtain ⟨β, hβ⟩ := exists_UJ (cj_mem hP hb)
  set σ' : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (H →L[ℂ] H) := fun g => σ (Pc⁻¹ * g * Pc) with hσ'
  refine ⟨Fin (Module.finrank ℂ Wp) × Fin (Module.finrank ℂ Wq), inferInstance,
    fun p => σ' (umat α) (ContinuousLinearMap.adjoint P0 (stdOrthonormalBasis ℂ Wp p.1)),
    fun p => σ' (umat β⁻¹) (Q0 (stdOrthonormalBasis ℂ Wq p.2)),
    fun p => (innerSL ℂ (stdOrthonormalBasis ℂ Wq p.2)).smulRight (stdOrthonormalBasis ℂ Wp p.1), ?_, ?_, ?_⟩
  · intro p
    exact Vsub_stable hσ w α (kfin_mem_Vsub hσ hirr hadm hw (kf _ (hP0 _)))
  · intro p
    exact Vsub_stable hσ w β⁻¹ (kfin_mem_Vsub hσ hirr hadm hw (kf _ (hQ _)))
  · intro g hg
    obtain ⟨γ, hγ⟩ := exists_UJ (cj_mem hP hg)

    have back : ∀ m : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ, Pcᴴ * cj Pc m * Pc = m := by
      intro m
      unfold cj
      calc Pcᴴ * (Pc * m * Pcᴴ) * Pc = (Pcᴴ * Pc) * m * (Pcᴴ * Pc) := by simp only [Matrix.mul_assoc]
        _ = m := by rw [cay1 hP]; simp
    set g' := Pcᴴ * umat (α⁻¹ * γ * β⁻¹) * Pc with hg'
    have e1 : a * g' * b = g := by
      rw [← back a, ← back b, ← back g, ← hα, ← hβ, ← hγ, hg']
      calc Pcᴴ * umat α * Pc * (Pcᴴ * umat (α⁻¹ * γ * β⁻¹) * Pc) * (Pcᴴ * umat β * Pc)
          = Pcᴴ * (umat α * (Pc * Pcᴴ) * umat (α⁻¹ * γ * β⁻¹) * (Pc * Pcᴴ) * umat β) * Pc := by
            simp only [Matrix.mul_assoc]
        _ = Pcᴴ * umat (α * (α⁻¹ * γ * β⁻¹) * β) * Pc := by
            rw [cay2 hP, Matrix.mul_one, Matrix.mul_one]; rfl
        _ = Pcᴴ * umat γ * Pc := by congr 3; group
    have e2 : f g = P0.comp ((σ' (umat (α⁻¹ * γ * β⁻¹))).comp Q0) := by
      rw [← e1]
      have := hfe g'
      simp only at this
      rw [this, hσ', hg', iP]
    rw [e2]
    conv_lhs => rw [clm_expand (P0.comp ((σ' (umat (α⁻¹ * γ * β⁻¹))).comp Q0))]
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    show ⟪stdOrthonormalBasis ℂ Wp p.1, P0 (σ' (umat (α⁻¹ * γ * β⁻¹)) (Q0 (stdOrthonormalBasis ℂ Wq p.2)))⟫_ℂ = _
    rw [← ContinuousLinearMap.adjoint_inner_left, rep_mul hσ, rep_mul hσ, rep_inner_left hσ α, hγ]
end Formalism.MainNotions.BridgeCPX
