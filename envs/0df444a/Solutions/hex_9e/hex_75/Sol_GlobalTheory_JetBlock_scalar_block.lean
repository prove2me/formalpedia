-- Prove2me | solution 1 for GlobalTheory.JetBlock.scalar_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T18:48:17.318517+00:00
-- url     : https://prove2.me/submissions/bf44dc35-067f-491f-9ef2-8bff1758ed7c

import Mathlib
import Definitions.hex_73.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PaddedWittNormSquare
import Definitions.hex_37.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnInclusionRenaming
import Definitions.hex_6f.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOfUnitCoord
import Definitions.hex_7d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsMulOfApprox
import Definitions.hex_59.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormLeOfCoord
import Definitions.hex_42.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualWeylEqSpanColProd
import Definitions.hex_74.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExtremalRowWeight
import Definitions.hex_9f.hex_ea.Def_Formalism_ThetaSupremumBounds_LiftOperatorBoundOfFockJet
import Definitions.hex_c5.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockSubstLe
import Definitions.hex_a4.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormFockLSqLe
import Theorems.hex_73.hex_77.Thm_GlobalTheory_JetBlock_toNat_eq
import Theorems.hex_f4.hex_4a.Thm_GlobalTheory_JetBlock_taylor_jetC
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_d5.hex_4b.Thm_Formalism_DimensionVariation_blockBound
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_fe.hex_4f.Thm_Formalism_PairingDivisionLocalBalance_GeV_sum
import Theorems.hex_7b.hex_91.Thm_GlobalTheory_JetBlock_fock_subst_le
import Theorems.hex_57.hex_58.Thm_GlobalTheory_JetDeg_VV_hom
import Theorems.hex_04.hex_96.Thm_GlobalTheory_JetDeg_sharp_hom
import Theorems.hex_6b.hex_f4.Thm_GlobalTheory_JetDeg_subD_hom
import Theorems.hex_c1.hex_db.Thm_GlobalTheory_JetDeg_weight_derW
import Theorems.hex_ca.hex_bf.Thm_GlobalTheory_JetFrameCompare_hasSum_taylorCoeff
import Theorems.hex_c9.hex_ed.Thm_GlobalTheory_JetPoint_jetMap_eq_sum
import Theorems.hex_88.hex_83.Thm_GlobalTheory_JetPoint_jetMap_ptTable
import Theorems.hex_66.hex_b9.Thm_GlobalTheory_LvT_PtNorm_eN_eq
import Theorems.hex_37.hex_ec.Thm_GlobalTheory_LvT_PtNorm_eN_pos
import Theorems.hex_eb.hex_75.Thm_GlobalTheory_LvT_PtNorm_fockF_eq
import Theorems.hex_5e.hex_ff.Thm_GlobalTheory_LvT_PtNorm_fockL_nonneg
import Theorems.hex_9b.hex_8a.Thm_GlobalTheory_LvT_PtNorm_gram_dot
import Theorems.hex_73.hex_34.Thm_GlobalTheory_LvT_PtNorm_gram_psd
import Theorems.hex_8e.hex_ab.Thm_GlobalTheory_LvT_PtNorm_gram_sub_psd
import Theorems.hex_92.hex_61.Thm_GlobalTheory_LvT_PtNorm_psd_prod
import Theorems.hex_0d.hex_2b.Thm_GlobalTheory_ProdThetaConj_ConjPair_sum
import Theorems.hex_48.hex_28.Thm_GlobalTheory_ThetaConj_CjF_sum
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_3e.hex_e3.Thm_GlobalTheory_polyDerivLinear_apply
import Theorems.hex_95.hex_87.Thm_GlobalTheory_polyDeriv_C
import Theorems.hex_c7.hex_2e.Thm_GlobalTheory_polyDeriv_monomial
import Theorems.hex_6e.hex_33.Thm_GlobalTheory_polyDeriv_one
import Theorems.hex_5a.hex_23.Thm_GlobalTheory_polyDeriv_zero
import Theorems.hex_ab.hex_26.Thm_GlobalTheory_polyDeriv_zero_fun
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
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.polyDerivLinear_apply
attribute [local simp] GlobalTheory.polyDeriv_C
attribute [local simp] GlobalTheory.polyDeriv_monomial
attribute [local simp] GlobalTheory.polyDeriv_one
attribute [local simp] GlobalTheory.polyDeriv_zero
attribute [local simp] GlobalTheory.polyDeriv_zero_fun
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
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Ker
open Formalism.REAL (fockF)
open GlobalTheory.SubstMem (padRows)
open GlobalTheory.IndefiniteRowSideFullHecke.SubstitutionAdjoint (substAdj sharp ptTable)
open GlobalTheory.IndefiniteRowSideFullHecke.PaddedWittNormSquare
open GlobalTheory.LvT.PtNorm (eN eN_pos eN_eq fockF_eq fockL_nonneg gram gram_dot gram_psd gram_sub_psd psd_prod)
open GlobalTheory.JetPoint (expL expR)
open scoped Matrix ComplexOrder ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.JetBlock
variable {ι : Type} [Fintype ι] {a b : ℕ}
namespace GlobalTheory.JetBlock
theorem _root_.solution (hab : a ≤ b) (lam ν : ι → DomWeight a) (lam' : ι → DomWeight b) (s' s : ι → ℤ)
    (hw : ∀ τ, IsStepWeight (lam τ) (ν τ) (lam' τ) (s' τ) (s τ))
    (G : VCx ι a b → ℂ) (S : ℝ) (r Om : ι → ℝ) (cD : ι → ℂ) (hG : Differentiable ℂ G) (hr : ∀ τ, 0 < r τ)
    (hS : ∀ z, ‖G z‖ ≤ S * Real.exp (unitNormSq r z / 2)) (hOm : ∀ τ, 0 < Om τ)
    (hc : ∀ τ, ‖cD τ * (r τ : ℂ)‖ ^ 2 = 1 / Om τ) {P : Pol ℂ ι a} (hP : P ∈ VV ℂ lam) (φ : Pol ℂ ι b →ₗ[ℂ] ℂ)
    (hφ : ∀ ap : ι → Matrix (Fin a) (Fin b) ℂ, ‖φ (substAdj hab ap (sharp (fun τ => lastEntry (ν τ)) P))‖ ≤
      ∏ τ, ∏ i, sing hab (ap τ) i ^ ((ν τ).w i).toNat) :
    ‖φ (jetMap (jetC cD G) (fun τ => lastEntry (ν τ)) P)‖ ^ 2 ≤ tmax b ν Om S := by
  classical
  set n : ι → ℕ := fun τ => lastEntry (ν τ) with hn
  set Q := subD ℂ ι a b (sharp n P) with hQ
  set Rc : (ι × Fin b × Fin a → ℕ) →₀ ℂ :=
    ∑ μ ∈ Q.support, Finsupp.single (⇑(expR μ)) (φ (monomial (expL μ) (Q.coeff μ))) with hRc
  have hsum : ∀ g : (ι × Fin b × Fin a → ℕ) → ℂ,
      Rc.sum (fun e A => g e • A) = φ (jetMap (fun m => g m) n P) := by
    intro g
    have : Rc.sum (fun e A => g e • A) = Finsupp.linearCombination ℂ g Rc := by
      rw [Finsupp.linearCombination_apply]
      simp only [smul_eq_mul, mul_comm]
    rw [this, hRc, GlobalTheory.JetPoint.jetMap_eq_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finsupp.linearCombination_single, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  have hcast : ∀ τ i, (((ν τ).w i : ℤ) : ℝ) = (((ν τ).w i).toNat : ℝ) := fun τ i => by
    exact_mod_cast (Int.toNat_of_nonneg ((hw τ).2.1 i)).symm
  have hF : Differentiable ℂ fun u : DVar ι a b → ℂ => G fun τ β α => (r τ : ℂ)⁻¹ * u (τ, β, α) :=
    hG.comp (by fun_prop)
  have key := Formalism.DimensionVariation.blockBound ι (Fin b × Fin a) ℂ a (fun τ i => ((ν τ).w i : ℝ)) (fun τ => wtSize (ν τ))
    (fun _ u => sing hab fun α β => conj (u (β, α))) _ _ Rc (fun τ => cD τ * r τ) Om S
    (fun τ i => by exact_mod_cast (hw τ).2.1 i) (fun τ => by simp only [hcast, wtSize, Nat.cast_sum])
    (fun τ u i => (fock_subst_le hab _).choose_spec.1 i)
    (fun τ u => by
      rw [Formalism.DimensionVariation.nsq, Fintype.sum_prod_type]
      simpa [sing] using (fock_subst_le hab fun α β => conj (u (β, α))).choose_spec.2.1)
    hF.continuous (GlobalTheory.JetFrameCompare.hasSum_taylorCoeff hF)
    (fun u => by
      refine (hS _).trans (le_of_eq ?_)
      have : ∀ τ, (r τ : ℂ) ≠ 0 := fun τ => by exact_mod_cast (hr τ).ne'
      simp only [unitNormSq, Formalism.DimensionVariation.nsq, Fintype.sum_prod_type, mul_inv_cancel_left₀ (this _)])
    (fun e he τ => by
      obtain ⟨μ, hμ, he⟩ := Finsupp.mem_support_finsetSum e he
      have he' : e = ⇑(expR μ) := Finset.mem_singleton.mp (Finsupp.support_single_subset he)
      have h := GlobalTheory.JetDeg.subD_hom (b := b) τ (GlobalTheory.JetDeg.sharp_hom n τ (GlobalTheory.JetDeg.VV_hom lam τ hP))
        (mem_support_iff.mp hμ)
      rw [GlobalTheory.JetDeg.weight_derW] at h
      rw [he', Fintype.sum_prod_type]
      simp only [Finsupp.comapDomain_apply]
      rw [h, wtSize]
      simp [toNat_eq (hw τ), Finset.sum_add_distrib, hn, mul_comm])
    (fun u => by
      rw [hsum]
      have e : (fun m : DVar ι a b →₀ ℕ => Formalism.DimensionVariation.mono (Formalism.DimensionVariation.cj u) m) =
          ptTable fun τ => Matrix.of fun α β => conj (u (τ, β, α)) := by
        funext m
        rw [ptTable, Finsupp.prod_fintype _ _ (by simp)]
        rfl
      rw [e, GlobalTheory.JetPoint.jetMap_ptTable hab]
      simp only [hcast, Real.rpow_natCast]
      exact hφ _)
    hOm (fun τ => by rw [hc, one_div])
  rw [hsum] at key
  simp only [taylor_jetC hG r hr cD] at key
  refine key.trans (le_of_eq ?_)
  simp only [tmax, Fintype.card_prod, Fintype.card_fin, mul_assoc, mul_comm b a]
end GlobalTheory.JetBlock
