-- Prove2me | solution 1 for GlobalTheory.BrCompare.psi_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:04:51.385488+00:00
-- url     : https://prove2.me/submissions/37ee069e-09e9-4b9e-b711-459f072a79bd

import Mathlib
import Definitions.hex_95.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapelliDeterminantFirstRowsMemBmW
import Definitions.hex_53.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualWeylEqEvalAtOneSmulExtremalOfRowWeight
import Definitions.hex_dd.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TransportedLatticeLocalizationFreeLeCoefficientS
import Definitions.hex_cb.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsBasisAtBlock
import Definitions.hex_64.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CoefficientSpaceEqSpanOrbitExtremalVector
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_cb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylLeOfHighestVectorRowOperatorStableStatement
import Definitions.hex_9f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LastRowTopComponentDualWeylEqMonomialMulStatement
import Definitions.hex_f2.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneratorsInDualWeylModuleStatement
import Definitions.hex_77.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylSpannedByInterlacingStatement
import Definitions.hex_87.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylLastZeroInclusionStatement
import Definitions.hex_6d.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPairingLastRowMonomialReadsCoefficientStatement
import Definitions.hex_4e.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BranchingListCharacterProductStatement
import Definitions.hex_8b.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BranchingAdmissibleFacts
import Theorems.hex_ad.hex_07.Thm_GlobalTheory_BrCompare_rCap_top
import Theorems.hex_3d.hex_21.Thm_GlobalTheory_BrCompare_rCap_kill
import Theorems.hex_38.hex_75.Thm_GlobalTheory_BrCompare_capDet_dual
import Theorems.hex_46.hex_65.Thm_GlobalTheory_BrCompare_zcomp_lift
import Theorems.hex_f2.hex_6c.Thm_GlobalTheory_BrCompare_coeff_zcomp
import Theorems.hex_7a.hex_93.Thm_GlobalTheory_BrCompare_lead_inj
import Theorems.hex_5d.hex_81.Thm_GlobalTheory_BrCompare_chi_eq
import Theorems.hex_04.hex_ae.Thm_GlobalTheory_BrCompare_list_dual
import Theorems.hex_1f.hex_64.Thm_Formalism_BranchingDeterminantCap_bmK_antitone
import Theorems.hex_d8.hex_f9.Thm_Formalism_BranchingDeterminantCap_bmK_liftW
import Theorems.hex_38.hex_4a.Thm_Formalism_BranchingDeterminantCap_bmK_mem_alt
import Theorems.hex_b5.hex_9d.Thm_Formalism_BranchingDeterminantCap_bmLift_xi
import Theorems.hex_50.hex_32.Thm_Formalism_BranchingDeterminantCap_bm_IL_of
import Theorems.hex_4d.hex_61.Thm_Formalism_BranchingDeterminantCap_bm_list_prod
import Theorems.hex_f2.hex_d1.Thm_Formalism_BranchingDeterminantCap_bm_sep
import Theorems.hex_f1.hex_fd.Thm_Formalism_BranchingDeterminantCap_bm_weight_lastW
import Theorems.hex_a9.hex_65.Thm_Formalism_BranchingDeterminantCap_bm_weight_rowW
import Theorems.hex_82.hex_00.Thm_Formalism_BranchingDeterminantCap_capConst
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_73.hex_eb.Thm_Formalism_GradedWeylDivisibility_dualWeylRowGraded
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_7d.hex_ee.Thm_GlobalTheory_BrCoefFock_key
import Theorems.hex_82.hex_e3.Thm_GlobalTheory_BrCompare_capelliDeterminantFirstRows_mem_bmW
import Theorems.hex_76.hex_aa.Thm_GlobalTheory_BrCompare_rE_comm_rCap
import Theorems.hex_99.hex_ad.Thm_GlobalTheory_BrCompare_rE_lead
import Theorems.hex_ef.hex_31.Thm_GlobalTheory_BrCompare_rowWeight_iff
import Theorems.hex_07.hex_09.Thm_GlobalTheory_BrCompare_zcomp_comm_rCap
import Theorems.hex_cb.hex_f9.Thm_GlobalTheory_BrCompare_zcomp_comm_rE
import Theorems.hex_a0.hex_27.Thm_GlobalTheory_BranchFormula_expOf_apply
import Theorems.hex_81.hex_99.Thm_GlobalTheory_BranchFormula_splitLast_X_lastCol
import Theorems.hex_d1.hex_62.Thm_GlobalTheory_BranchFormula_splitLast_X_lastRow
import Theorems.hex_23.hex_37.Thm_GlobalTheory_BranchFormula_splitLast_X_up
import Theorems.hex_a6.hex_96.Thm_GlobalTheory_DualWeyl_eq_evalAt_one_smul_extremal_of_rowWeight
import Theorems.hex_66.hex_59.Thm_GlobalTheory_T_lastRow_top_component_dualWeyl_eq_monomial_mul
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
attribute [local simp] GlobalTheory.BranchFormula.expOf_apply
attribute [local simp] GlobalTheory.BranchFormula.splitLast_X_lastCol
attribute [local simp] GlobalTheory.BranchFormula.splitLast_X_lastRow
attribute [local simp] GlobalTheory.BranchFormula.splitLast_X_up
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
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BranchingDeterminantCap Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.Mem.Gelf GlobalTheory.Mem.GelfCheck GlobalTheory.BrCompare
noncomputable section
open GlobalTheory GlobalTheory.BrCompare
variable {K : Type} [Field K] [CharZero K] {n : ℕ}
namespace GlobalTheory.BrCompare
theorem _root_.solution {lam sg : Fin n → ℕ} (hI : Interlace (lamZ lam) (fun i => (sg i : ℤ))) (ψ : BP K n →ₗ[K] K)
    (hr : ∀ l j, l < j → ∀ x, ψ (rE K n n j l x) = 0)
    (hwt : ∀ a x, ψ (rowE K (n + 1) n a a x) = (bmRho lam sg a : K) * ψ x) (hxi : ψ (xiB K lam sg) = 0)
    (x : BP K n) (hx : x ∈ dualWeyl K (n + 1) n lam) : ψ x = 0 := by
  classical
  have hIL := bm_IL_of lam sg hI
  have hρ : ∀ s : Fin n, bmRho lam sg s.castSucc = sg s := fun s => by simp [bmRho]
  have hC : ∀ u x, ψ (rCap K n n u x) = ((bmChi lam (fun s => ((lam s - sg s : ℕ) : ℤ)) u : ℤ) : K) * ψ x := fun u x => by
    rw [chi_eq hIL]
    exact capDet_dual _ u ψ (fun s => (sg s : ℤ)) hr (fun s x => by rw [rE, hwt, hρ]; simp) x
  have hAdm : bmAdm lam (∑ s, (lam s - sg s)) fun s => ((lam s - sg s : ℕ) : ℤ) := by
    refine ⟨fun s => Int.natCast_nonneg _, by simp, ?_⟩
    simpa only [Nat.cast_sub (hIL _).1, sub_sub_cancel] using hI
  have key : ∀ (k : ℕ) (y : BP K n), y ∈ bmW K n lam (∑ s, (lam s - sg s)) →
      (∀ s, rE K n n s s y = (sg s : K) • y) → ∀ S : Finset (Fin n → ℤ), S.card ≤ k →
      (∀ β, zcomp K n β y ≠ 0 → β ∈ S) → ψ y = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    intro y hy hs S hS hsub
    by_cases h0 : y = 0
    · rw [h0, map_zero]
    obtain ⟨μ, hμ⟩ := ne_zero_iff.1 h0
    have hne : (S.filter fun β => zcomp K n β y ≠ 0).Nonempty := by
      have : zcomp K n (Finsupp.weight (zW n) μ) y ≠ 0 := ne_zero_iff.2 ⟨μ, by rw [coeff_zcomp, if_pos rfl]; exact hμ⟩
      exact ⟨_, Finset.mem_filter.2 ⟨hsub _ this, this⟩⟩
    obtain ⟨β, hβ, hmax⟩ := Finset.exists_max_image _ omg hne
    obtain ⟨hβS, hβ⟩ := Finset.mem_filter.1 hβ
    have hmax' : ∀ β', zcomp K n β' y ≠ 0 → omg β' ≤ omg β := fun β' h => hmax β' (Finset.mem_filter.2 ⟨hsub _ h, h⟩)
    by_cases hb : β = fun s => ((lam s - sg s : ℕ) : ℤ)
    · subst hb
      obtain ⟨f, hf, e⟩ := GlobalTheory.T.lastRow_top_component_dualWeyl_eq_monomial_mul K n lam y (bmK_mem_alt.1 hy).1 (fun s => lam s - sg s) (fun s => Nat.sub_le _ _) hmax'
      simp only [Nat.sub_sub_self (hIL _).1] at hf
      have hfw : IsWeightedHomogeneous (rowW n n) f sg := (rowWeight_iff _ _).2 fun s => by
        refine lead_inj (fun s => lam s - sg s) ?_
        rw [← rE_lead, map_smul, mul_smul_comm, ← e, ← Module.End.mul_apply, ← (zcomp_comm_rE n _ s s).eq,
          Module.End.mul_apply, hs, map_smul]
      obtain ⟨a, ha⟩ : ∃ a : K, f = a • hw K le_rfl sg :=
        ⟨_, GlobalTheory.DualWeyl.eq_evalAt_one_smul_extremal_of_rowWeight K n sg (bmK_antitone lam sg hIL) f hf hfw⟩
      have hl := bmLift_xi (R := K) lam sg hIL
      have hk := rCap_kill hI (bmList lam sg) (fun _ h => h) (y - a • xiB K lam sg)
        (Submodule.sub_mem _ hy (Submodule.smul_mem _ _ (bmK_liftW hl)))
        (by rw [map_sub, map_smul, e, zcomp_lift hl, ha, map_smul, mul_smul_comm, sub_self])
      have h1 := list_dual _ _ ψ hC (bmList lam sg) (y - a • xiB K lam sg)
      rw [hk, map_zero, bm_list_prod lam sg hI, map_sub, map_smul, hxi, smul_zero, sub_zero] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_left (Int.cast_ne_zero.2 (capConst n _ _ hI).1)
    · obtain ⟨hA, hE⟩ := rCap_top y hy β hβ hmax'
      obtain ⟨u, hu⟩ := bm_sep lam _ _ _ hA hAdm hb
      have hcard := Finset.card_erase_lt_of_mem hβS
      have h1 := ih (S.erase β).card (by omega) (rCap K n n u y - ((bmChi lam β u : ℤ) : K) • y)
        (Submodule.sub_mem _ (capelliDeterminantFirstRows_mem_bmW u hy) (Submodule.smul_mem _ _ hy))
        (fun s => by
          rw [map_sub, map_smul, ← Module.End.mul_apply, (rE_comm_rCap n n u s s).eq, Module.End.mul_apply, hs, map_smul,
            smul_sub, smul_comm])
        (S.erase β) le_rfl (fun β' h => by
          rw [map_sub, map_smul, ← Module.End.mul_apply, (zcomp_comm_rCap n β' u).eq, Module.End.mul_apply] at h
          refine Finset.mem_erase.2 ⟨fun e => h ?_, hsub _ fun e => h ?_⟩
          · rw [e, hE, sub_self]
          · rw [e, map_zero, smul_zero, sub_zero])
      rw [map_sub, map_smul, hC, smul_eq_mul, ← sub_mul] at h1
      exact (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 fun e => hu (Int.cast_injective e).symm)
  rw [← sum_weightedHomogeneousComponent (rowW (n + 1) n) x,
    finsum_eq_sum _ (weightedHomogeneousComponent_finsupp (w := rowW (n + 1) n) x), map_sum]
  refine Finset.sum_eq_zero fun ρ _ => ?_
  have hy := (rowWeight_iff ρ _).1 (weightedHomogeneousComponent_isWeightedHomogeneous (w := rowW (n + 1) n) ρ x)
  have hm := dualWeylRowGraded K (n + 1) n lam ρ x hx
  by_cases hρ' : ρ = bmRho lam sg
  · subst hρ'
    refine key _ _ (bmK_mem_alt.2 ⟨hm, fun μ hμ => ?_⟩) (fun s => by rw [rE, hy, hρ])
      ((weightedHomogeneousComponent (rowW (n + 1) n) (bmRho lam sg) x).support.image (Finsupp.weight (zW n))) le_rfl
      fun β h => ?_
    · rw [bm_weight_lastW, ← bm_weight_rowW,
        weightedHomogeneousComponent_isWeightedHomogeneous (w := rowW (n + 1) n) _ x hμ]
      simp [bmRho]
    · obtain ⟨μ, hμ⟩ := ne_zero_iff.1 h
      rw [coeff_zcomp] at hμ
      split_ifs at hμ with e
      · exact Finset.mem_image.2 ⟨μ, mem_support_iff.2 hμ, e⟩
      · exact absurd rfl hμ
  · obtain ⟨a, ha⟩ := Function.ne_iff.1 hρ'
    have h1 := hwt a (weightedHomogeneousComponent (rowW (n + 1) n) ρ x)
    rw [hy, map_smul, smul_eq_mul, ← sub_eq_zero, ← sub_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 fun e => ha (Nat.cast_injective e))
end GlobalTheory.BrCompare
