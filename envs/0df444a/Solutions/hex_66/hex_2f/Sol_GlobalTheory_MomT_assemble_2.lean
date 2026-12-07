-- Prove2me | solution 2 for GlobalTheory.MomT.assemble
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:39:39.21163+00:00
-- url     : https://prove2.me/submissions/d084f0ea-017c-49f6-abc0-5717fbdc9816

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_0d.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AbsNormEqOfSplit
import Definitions.hex_bb.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NotDvdDifferent
import Definitions.hex_32.hex_ef.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallFacts
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_a0.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormPadicEmbeddingLeOneOfMemInverseHalfDifferent
import Definitions.hex_f6.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AbsNormSpanInvol
import Definitions.hex_74.hex_28.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsNormSubEqOne
import Definitions.hex_ce.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PerLatticeFacts
import Definitions.hex_11.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FiniteQuotDivLatMulLatHomAt
import Definitions.hex_39.hex_15.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PeriodLatticeHalfLatticeInclusionsSplitPrime
import Definitions.hex_c5.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AddSubgroupRepsExistenceCardSum
import Definitions.hex_de.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsRepsSupOfFiniteQuot
import Definitions.hex_f3.hex_43.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AlgebraicNumbersPadicPlacesFacts
import Definitions.hex_33.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AbsNormSplitPlace
import Definitions.hex_10.hex_12.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocPAAAndPrimesNe
import Definitions.hex_c5.hex_77.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RatIntOfIsIntegral
import Definitions.hex_e9.hex_46.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousToZModComp
import Definitions.hex_74.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NegOneZpowRound
import Definitions.hex_58.hex_07.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MomentCompanion
import Definitions.hex_78.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelDetCompanion
import Definitions.hex_bd.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsPrimeUnder
import Definitions.hex_65.hex_19.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexPerDvd
import Definitions.hex_ab.hex_91.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ApplyMemLocP
import Definitions.hex_99.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexNeZeroOfSmul
import Definitions.hex_5a.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MomentsCosetSum
import Definitions.hex_b6.hex_10.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemSuppBarOfNe
import Theorems.hex_10.hex_53.Thm_GlobalTheory_MomT_lamC_of_mem
import Theorems.hex_aa.hex_11.Thm_GlobalTheory_MomT_lamC_mul
import Theorems.hex_8b.hex_68.Thm_GlobalTheory_MomT_lamC_zpow
import Theorems.hex_21.hex_70.Thm_GlobalTheory_MomT_thInd_add
import Theorems.hex_bd.hex_16.Thm_GlobalTheory_MomT_mulLat_le_divLat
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
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_4f.hex_37.Thm_GlobalTheory_MomT_CosetBar_lamC_mul
import Theorems.hex_9a.hex_37.Thm_GlobalTheory_MomT_CosetSum_lamC_mul
import Theorems.hex_e5.hex_93.Thm_GlobalTheory_MomT_PtMoments_lamC_mul
import Theorems.hex_5e.hex_e4.Thm_GlobalTheory_MomT_clo_congr
import Theorems.hex_8a.hex_97.Thm_GlobalTheory_MomT_clo_mul
import Theorems.hex_09.hex_f1.Thm_GlobalTheory_MomT_clo_sum
import Theorems.hex_9f.hex_2a.Thm_GlobalTheory_MomT_clo_zero
import Theorems.hex_1f.hex_bb.Thm_GlobalTheory_MomT_finite_quot_divLat_mulLat_homAt
import Theorems.hex_0a.hex_f9.Thm_GlobalTheory_latSum_eq_sum_sum_reps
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
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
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
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.MomT
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable
variable {X : Fields} (A : Amb X) {a b : ℕ} (S : Finset (HeightOneSpectrum (𝓞 X.E)))
  (N : Submodule (𝓞 X.E) (Sp X.E a)) (N' : Submodule (𝓞 X.E) (Sp X.E b))
namespace GlobalTheory.MomT
theorem _root_.solution {p : ℕ} [Fact p.Prime] (lam : TaylorLogMetric.Qbar →+* ℂ_[p]) (ι : X.K →+* ℂ_[p])
    (hlam : ∀ k, A.σ₀ k ∈ TaylorLogMetric.Qbar ∧ TaylorLogMetric.lamC lam (A.σ₀ k) = ι k) (cA c : ℕ) (hcA : 0 < cA) (hc : 0 < c)
    (hN : IsSdLat N) (hN' : IsSdLat N') (Ξ : HomE X.E a b → X.K)
    (hχ : A.chiF a b N N' ∈ TaylorLogMetric.Qbar) (hχ1 : ‖TaylorLogMetric.lamC lam (A.chiF a b N N')‖ = 1)
    (C : AddSubgroup (HomE X.E a b)) (hC : C ≤ (divLat cA (homAt S N N')).toAddSubgroup) (J : Finset (HomE X.E a b))
    (hJ : IsReps (mulLat c (homAt S N N')).toAddSubgroup C J)
    (h0 : ∀ x ∈ divLat cA (homAt S N N'), ∀ y ∈ mulLat c (homAt S N N'), Ξ (x + y) = Ξ x)
    (h1 : ∀ x ∈ divLat cA (homAt S N N'), ∀ y ∈ C, Ξ (x + y) = Ξ x)
    (h2 : ∀ x ∈ divLat cA (homAt S N N'), ‖ι (Ξ x)‖ ≤ 1)
    (Sup : Set (HomE X.E a b)) (tab : HomE X.E a b → (DVar X.Tau a b →₀ ℕ) → ℂ_[p])
    (h3 : ∀ x ∈ divLat cA (homAt S N N'), Ξ x ≠ 0 → InIntClosure Sup tab Set.univ
      fun m => TaylorLogMetric.lamC lam (∑ j ∈ J, jetC A.cD (A.thInd S N N' c (x + j)) m)) :
    InIntClosure Sup tab (RatIdx A S cA c N N' Ξ) fun m => ι (jetSum A S cA c N N' Ξ m) := by
  classical
  obtain ⟨R, hR, hsum⟩ := _root_.GlobalTheory.latSum_eq_sum_sum_reps X.E _ (divLat cA (homAt S N N')) (mulLat c (homAt S N N')) C J
    (mulLat_le_divLat _ _ _) hC (_root_.GlobalTheory.MomT.finite_quot_divLat_mulLat_homAt X.E a b S N N' cA c hN.1 hN'.1 hcA hc) hJ
  have hχ0 : A.chiF a b N N' ≠ 0 := by
    intro h
    rw [h, lamC_of_mem lam (zero_mem _)] at hχ1
    have : lam ⟨0, zero_mem _⟩ = 0 := map_zero lam
    rw [this, norm_zero] at hχ1
    exact zero_ne_one hχ1
  have hinv : TaylorLogMetric.lamC lam (A.chiF a b N N')⁻¹ = (TaylorLogMetric.lamC lam (A.chiF a b N N'))⁻¹ := by
    simpa using lamC_zpow lam hχ (-1)
  refine clo_congr (clo_sum R (fun x m => if Ξ x = 0 then 0 else ι (Ξ x) * TaylorLogMetric.lamC lam (A.chiF a b N N')⁻¹ *
      TaylorLogMetric.lamC lam (∑ j ∈ J, jetC A.cD (A.thInd S N N' c (x + j)) m)) (M := Set.univ) fun x hx => ?_)
    subset_rfl (Set.subset_univ _) fun m hm => ?_
  · by_cases h : Ξ x = 0
    · simpa [h] using clo_zero Sup tab Set.univ
    · simp only [if_neg h]
      refine clo_mul (h3 x (hR x hx) h) _ ?_
      rw [norm_mul, hinv, norm_inv, hχ1, inv_one, mul_one]
      exact h2 x (hR x hx)
  · unfold jetSum
    rw [hsum X.K _ (fun x hx y hy => by rw [h0 x hx y hy]; unfold Amb.jetK; rw [thInd_add A S N N' c x y hy]), map_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hj : ∀ j ∈ J, Ξ (x + j) = Ξ x := fun j hj => h1 x (hR x hx) j (hJ.1 j hj)
    rw [Finset.sum_congr rfl fun j hj' => by rw [hj j hj'], ← Finset.mul_sum]
    split_ifs with h
    · simp [h]
    have hk : ∀ j ∈ J, A.σ₀ (A.jetK S N N' c (x + j) m) =
        (A.chiF a b N N')⁻¹ * jetC A.cD (A.thInd S N N' c (x + j)) m := by
      intro j hj'
      have := hm (x + j) (add_mem (hR x hx) (hC (hJ.1 j hj'))) (by rw [hj j hj']; exact h)
      unfold Amb.jetK desc
      rw [dif_pos this]
      exact this.choose_spec
    have e : A.σ₀ (∑ j ∈ J, A.jetK S N N' c (x + j) m) =
        (A.chiF a b N N')⁻¹ * ∑ j ∈ J, jetC A.cD (A.thInd S N N' c (x + j)) m := by
      rw [map_sum, Finset.mul_sum]; exact Finset.sum_congr rfl hk
    have hq : ∑ j ∈ J, jetC A.cD (A.thInd S N N' c (x + j)) m ∈ TaylorLogMetric.Qbar := by
      have := mul_mem hχ (hlam (∑ j ∈ J, A.jetK S N N' c (x + j) m)).1
      rwa [e, mul_inv_cancel_left₀ hχ0] at this
    rw [map_mul, ← (hlam (∑ j ∈ J, A.jetK S N N' c (x + j) m)).2, e, lamC_mul lam (inv_mem hχ) hq, mul_assoc]
end GlobalTheory.MomT
