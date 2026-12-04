-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.IdxEx.chiTriv_mid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T07:22:26.541577+00:00
-- url     : https://prove2.me/submissions/dcad452b-27e7-42a7-98bc-bc28be4c2eeb

import Mathlib
import Definitions.hex_8c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_52.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsNormalFormLattice
import Definitions.hex_42.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatticeNormalFormCoordinates
import Definitions.hex_91.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeightedBoxSumAtPrimeEqOfBoundedSchwartz
import Definitions.hex_e6.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnfoldingBoundedIntegral
import Definitions.hex_78.hex_32.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnipotentRadicalsActAffineUnfoldingSpaces
import Definitions.hex_e7.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnfoldingAffineSpaceMemIffIntrinsic
import Definitions.hex_38.hex_be.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ParahoricLeIntegralGl
import Definitions.hex_8b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsNormEqOfSplitFactor
import Definitions.hex_bb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiMapsAndOmegaLaw
import Definitions.hex_0a.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleRepresentativesFiniteLevelCosetsStatement
import Definitions.hex_4d.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeNormalFormModuloUnipotentSemidirectStatement
import Definitions.hex_aa.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasLatticeNormalFormOfBetweenStatement
import Definitions.hex_51.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowTypeMulOnLevelAtTwistPrimeStatement
import Definitions.hex_1e.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowTypeMulOnSymmetricLevelAtTypePrimeStatement
import Definitions.hex_46.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowTypeOneAddPrimeSmulEqOneStatement
import Definitions.hex_85.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepDatumBoundedAtTypePrimeStatement
import Definitions.hex_ed.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AffineEigenvalueEqOneOfBoxSumNeZeroStatement
import Definitions.hex_a9.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnfoldingCharArgMulLeftUnipotentStatement
import Definitions.hex_d7.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormOneDetEqOneStatement
import Definitions.hex_de.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelGroupModTypePrimeStatement
import Definitions.hex_53.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelGroupReductionStepZeroTypePrimeStatement
import Definitions.hex_db.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelCharacterStepZeroTypePrimeStatement
import Definitions.hex_0b.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelStepZeroAtTwistPrimeFullStatement
import Definitions.hex_15.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProjConjLevelLeIntegralGLAtTypePrimeStatement
import Definitions.hex_3c.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeNormalFormViaMatrixStatement
import Definitions.hex_09.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotMemVGsOfMemQE
import Theorems.hex_70.hex_da.Thm_GlobalTheory_Mem_Col2_IdxEx_integrand_funBdd
import Theorems.hex_5d.hex_c5.Thm_GlobalTheory_Mem_Col2_IdxEx_psi_mul_neg
import Theorems.hex_e3.hex_03.Thm_GlobalTheory_Mem_Col2_IdxEx_charTo
import Theorems.hex_f2.hex_30.Thm_P2M_GlobalTheory_Mem_Col2_IdxEx_omPhi_bdd__771bc5e745f9
import Theorems.hex_45.hex_0f.Thm_GlobalTheory_Mem_Col2_IdxEx_conj_mem
import Theorems.hex_87.hex_37.Thm_GlobalTheory_Mem_Col2_IdxEx_intAt_n1Arg_of_mem
import Theorems.hex_8b.hex_9c.Thm_GlobalTheory_Mem_Col2_IdxEx_muAt_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_0a.hex_8b.Thm_GlobalTheory_DatumLaw_phiAt_target
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_35.hex_5a.Thm_GlobalTheory_LastSteps_psi_add
import Theorems.hex_2b.hex_e1.Thm_GlobalTheory_Mem_LevFin_intAt_neg
import Theorems.hex_22.hex_db.Thm_GlobalTheory_Proof_exists_xx1_eq_iff_inX_eN_Ufl_conditions_unfoldingAffineSpace_mem_iff_intrinsic
import Theorems.hex_65.hex_51.Thm_GlobalTheory_Proof_unipotentRadicals_act_affine_unfoldingSpaces_affine_action
import Theorems.hex_33.hex_08.Thm_GlobalTheory_QNormal_inX_injective
import Theorems.hex_e1.hex_3c.Thm_GlobalTheory_QNormal_localUnfoldingNonvanishing_iff_eventuallyNonzero
import Theorems.hex_18.hex_b4.Thm_GlobalTheory_QNormal_omPhi_eq
import Theorems.hex_f2.hex_2c.Thm_GlobalTheory_QNormal_unfoldingAffinePointMap_apply_inclusion
import Theorems.hex_95.hex_05.Thm_GlobalTheory_T_affine_eigenvalue_eq_one_of_boxSum_ne_zero
import Theorems.hex_28.hex_bf.Thm_GlobalTheory_T_exists_xx1_eq_iff_inX_eN_Ufl_conditions
import Theorems.hex_2d.hex_df.Thm_GlobalTheory_T_norm_one_det_eq_one
import Theorems.hex_31.hex_94.Thm_GlobalTheory_T_unfoldingCharArg_mul_left_unipotent
import Theorems.hex_26.hex_ac.Thm_GlobalTheory_T_unipotentRadicals_act_affine_unfoldingSpaces
import Theorems.hex_63.hex_90.Thm_GlobalTheory_TopStep_intAt_neg
import Theorems.hex_ac.hex_54.Thm_GlobalTheory_boxSum_eq_of_funBdd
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.IdxEx
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.QNormal
open GlobalTheory.IndefiniteRowSideFullHecke.SourceLatticeInvariance (DegOneUnram)
open GlobalTheory.IndefiniteRowSideFullHecke.SandwichNormalForm (NF)
open GlobalTheory.Proof.NormalFormAtPrime
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {P : rowSG Pr sel mu}
namespace GlobalTheory.Mem.Col2.IdxEx
theorem _root_.solution (hc : cst.Ok) (hs : cst.sharp = true) (hd : DegOneUnram P.1)
    (hD : P.1 ∉ Pr.vGs → 2 * (R.m - 1) + 1 ≤ cst.D P) {i : ℕ} (hi : i + 3 ≤ R.m)
    {hal : AutY X R i} {h : AutY X R (i + 1)} (h1 : admitted Pr i P.1 hal) (h2 : admitted Pr (i + 1) P.1 h)
    (H : FiniteSumNonzeroLargeDepth Ch sel mu cst i P hal h) : ChiTriv Ch sel mu cst (i + 1) P h := by
  intro r hr hfix
  have hκ := conj_mem hr
  have hdet : LinearEquiv.det (h⁻¹ * r * h) = 1 := by
    rw [map_mul, map_mul, GlobalTheory.T.norm_one_det_eq_one X.E _ _ r ⟨hr.1, hfix⟩, map_inv, mul_one, inv_mul_cancel]
  have hphi : ∀ x, PhiAt Ch mu cst.sharp i P.1 ((h⁻¹ * r * h).toLinearMap ∘ₗ x) =
      lamRow Ch mu cst.sharp (i + 1) P.1 (h⁻¹ * r * h).toLinearMap * PhiAt Ch mu cst.sharp i P.1 x := by
    intro x
    have : PhiAt Ch mu cst.sharp i P.1 ((h⁻¹ * r * h).toLinearMap ∘ₗ x) *
        muAt Ch sel mu cst i P ((LinearEquiv.det (h⁻¹ * r * h) : X.Eˣ) : X.E) =
        lamRow Ch mu cst.sharp (i + 1) P.1 (h⁻¹ * r * h).toLinearMap * PhiAt Ch mu cst.sharp i P.1 x :=
      GlobalTheory.DatumLaw.phiAt_target Ch sel mu cst _ (by omega) P hκ x
    rwa [hdet, Units.val_one, muAt_one, mul_one] at this
  have hom : ∀ x, omPhi Ch sel mu cst i P hal h (r.toLinearMap ∘ₗ x) =
      lamRow Ch mu cst.sharp (i + 1) P.1 (h⁻¹ * r * h).toLinearMap * omPhi Ch sel mu cst i P hal h x := by
    intro x
    rw [omPhi_eq, omPhi_eq, mul_left_comm, ← hphi]
    congr 2
    refine LinearMap.ext fun v => ?_
    change h.symm (r (x (hal v))) = h.symm (r (h (h.symm (x (hal v)))))
    rw [h.apply_symm_apply]
  obtain ⟨b1, b2⟩ := omPhi_bdd' (Ch := Ch) hc hD (by omega) h1 h2
  obtain ⟨A₀, B₀, H⟩ := (localUnfoldingNonvanishing_iff_eventuallyNonzero Ch sel mu cst i P hal h).1 H
  obtain ⟨xj, hx⟩ := Function.ne_iff.1 (H (max A₀ R.m) (max B₀ R.m) (le_max_left _ _) (le_max_left _ _))
  have I := integrand_funBdd (charTo hc P) b1 b2 xj
  have hc1 : 1 ≤ cOf R (i + 1) := by unfold cOf; omega
  have hc2 : cOf R i = cOf R (i + 1) + 1 := by unfold cOf; omega
  obtain ⟨xj', T, b, hT⟩ := GlobalTheory.Proof.unipotentRadicals_act_affine_unfoldingSpaces.affine_action GlobalTheory.Proof.exists_xx1_eq_iff_inX_eN_Ufl_conditions.unfoldingAffineSpace_mem_iff_intrinsic X.E _ _ _ _ hc1 hc2 r hr.1 1 (one_mem _) xj
  obtain rfl : xj' = xj := by
    refine LinearMap.ext fun v => inX_injective (c := cOf R (i + 1)) ?_
    have := LinearMap.congr_fun (hT 0) (Loc.inX X.E _ _ v)
    rw [unfoldingAffinePointMap_apply_inclusion] at this
    rw [← this]
    change _ = r (Loc.xx1 xj' 0 (Loc.inX X.E _ _ v))
    rw [unfoldingAffinePointMap_apply_inclusion, hfix]
  have hn := intAt_n1Arg_of_mem hc hD (by omega) h2 hr
  refine GlobalTheory.T.affine_eigenvalue_eq_one_of_boxSum_ne_zero X.E X.K P.1 hd _ _ R.m I T b _ (fun t => ?_) ?_
  · have hT' : Loc.xx1 xj' (T t + b) = r.toLinearMap ∘ₗ Loc.xx1 xj' t := (hT t).symm
    unfold integrand chiInv
    rw [hT', hom, GlobalTheory.T.unfoldingCharArg_mul_left_unipotent X.E _ _ _ _ hc1 hc2 r hr.1]
    by_cases h0 : omPhi Ch sel mu cst i P hal h (Loc.xx1 xj' t) = 0
    · simp [h0]
    · rw [neg_add, hc.psi_add P _ _ (by simpa using IndefiniteRowSideFullHecke.SourceLatticeInvariance.intAt_neg (b2 _ h0)) (by simpa using IndefiniteRowSideFullHecke.SourceLatticeInvariance.intAt_neg hn),
        eq_inv_of_mul_eq_one_right (psi_mul_neg (charTo hc P) hn)]
      ring
  · rw [← GlobalTheory.boxSum_eq_of_funBdd X.E X.K P.1 hd.1 _ _ _ I (max A₀ R.m) (max B₀ R.m) (le_max_right _ _) (le_max_right _ _)]
    exact hx
end GlobalTheory.Mem.Col2.IdxEx
