-- Prove2me | solution 1 for GlobalTheory.NormSum.Expand.approx_La
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:03:26.55393+00:00
-- url     : https://prove2.me/submissions/d9ce8205-4525-4f4c-a50d-2509a3a2da59

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_2f.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPointStatement
import Definitions.hex_8f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLineStatement
import Definitions.hex_43.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumUnderAdelicPairModulusOneStatement
import Definitions.hex_64.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DefiniteThetaPairTestVectorExpansion
import Theorems.hex_b4.hex_c8.Thm_GlobalTheory_NormSum_Expand_closeTo_add
import Theorems.hex_19.hex_c7.Thm_GlobalTheory_NormSum_Expand_closeTo_smul
import Theorems.hex_6f.hex_be.Thm_GlobalTheory_NormSum_Expand_closeTo_zero
import Theorems.hex_04.hex_aa.Thm_GlobalTheory_NormSum_Expand_approx_YY
import Theorems.hex_d5.hex_bf.Thm_GlobalTheory_NormSum_Expand_lamOf_mem
import Theorems.hex_25.hex_d6.Thm_GlobalTheory_NormSum_Expand_pt_add
import Theorems.hex_55.hex_34.Thm_GlobalTheory_NormSum_Expand_pt_neg
import Theorems.hex_f4.hex_d8.Thm_GlobalTheory_NormSum_Expand_pt_K
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_dc.hex_6e.Thm_GlobalTheory_NormSum_MovedLattice_pt_add
import Theorems.hex_e3.hex_22.Thm_GlobalTheory_NormSum_MovedTheta_pt_add
import Theorems.hex_2b.hex_27.Thm_GlobalTheory_NormSum_MovedTheta_pt_neg
import Theorems.hex_60.hex_52.Thm_GlobalTheory_NormSum_VacMove_pt_add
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.Expand
variable {D : D7}
namespace GlobalTheory.NormSum.Expand
theorem _root_.solution (hψ : GL3Theta.InducedCMType D) {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {N N' : ℕ}
    (g : GL (Fin N) (AE D)) (g' : GL (Fin N') (AE D)) {L L'}
    (hL : Moves D g L) (hL' : Moves D g' L') {x : VC D N N'} (hx : x ∈ La0 D (tor0 D cc δ) N N') :
    ∃ B, x = pt D (tor0 D cc δ) δ B ∧ ∀ M : ℕ, 0 < M →
      ∃ B', pt D (tor0 D cc δ) δ B' ∈ La D (tor0 D cc δ) L L' ∧ CloseTo D cc M g g' B B' := by
  refine AddSubgroup.closure_induction (p := fun x _ => ∃ B, x = pt D (tor0 D cc δ) δ B ∧ ∀ M : ℕ, 0 < M →
      ∃ B', pt D (tor0 D cc δ) δ B' ∈ La D (tor0 D cc δ) L L' ∧ CloseTo D cc M g g' B B') ?_ ?_ ?_ ?_ hx
  · rintro x ⟨w, hw, A, hA, rfl⟩
    obtain ⟨c, hc, rfl⟩ := lamOf_mem hw
    refine ⟨_, (pt_K hψ c A).symm, fun M hM => ?_⟩
    obtain ⟨B', hB', h⟩ := approx_YY (cc := cc) g g' hL hL' M hM hA
    refine ⟨_, ?_, h c hc⟩
    rw [pt_K hψ]
    exact AddSubgroup.subset_closure ⟨_, hw, B', hB', rfl⟩
  · have h0 : pt D (tor0 D cc δ) δ (0 : Matrix (Fin N') (Fin N) D.host.E) = 0 := by
      ext τ i j; simp [pt, embV, tor0]
    exact ⟨0, h0.symm, fun M _ => ⟨0, by rw [h0]; exact zero_mem _, closeTo_zero⟩⟩
  · rintro _ _ _ _ ⟨A, rfl, hA⟩ ⟨B, rfl, hB⟩
    refine ⟨A + B, (pt_add A B).symm, fun M hM => ?_⟩
    obtain ⟨A', h1, h2⟩ := hA M hM
    obtain ⟨B', h3, h4⟩ := hB M hM
    exact ⟨A' + B', by rw [pt_add]; exact add_mem h1 h3, closeTo_add h2 h4⟩
  · rintro _ _ ⟨A, rfl, hA⟩
    refine ⟨_, (pt_neg A).symm, fun M hM => ?_⟩
    obtain ⟨A', h1, h2⟩ := hA M hM
    exact ⟨_, by rw [pt_neg]; exact neg_mem h1,
      closeTo_smul h2 (-1) (by rw [map_neg, map_one]; exact neg_mem (one_mem _))⟩
end GlobalTheory.NormSum.Expand
