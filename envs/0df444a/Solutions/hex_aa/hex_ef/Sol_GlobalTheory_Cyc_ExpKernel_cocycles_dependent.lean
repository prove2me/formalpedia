-- Prove2me | solution 1 for GlobalTheory.Cyc.ExpKernel.cocycles_dependent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:15:09.340418+00:00
-- url     : https://prove2.me/submissions/30b6ada8-7816-41fd-b80b-473552b4976e

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_f3.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousFixingSubgroupEquiv
import Definitions.hex_f5.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormSubLtOneOfFix
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMulMemLatIff
import Definitions.hex_82.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualExponentialExistsUniqueCyclotomicLevel
import Definitions.hex_ba.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualExponentialImageContainsLattice
import Definitions.hex_bf.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsForallEqPowOfPowEqSelf
import Definitions.hex_34.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaFix
import Definitions.hex_1c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusAndExponentModEq
import Definitions.hex_f3.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDegree
import Definitions.hex_f8.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardCocyclesCharRepModPowLeOfDuality
import Definitions.hex_4a.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DependentOfCardLe
import Definitions.hex_77.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualExponentialKernelCyclotomicCocycles
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b9.hex_f8.Thm_GlobalTheory_Cyc_CocycleCount_card_cocycles_charRep_modPow_le_of_duality
import Theorems.hex_ba.hex_b4.Thm_GlobalTheory_Cyc_CocycleCount_dependent_of_card_le
import Theorems.hex_f4.hex_3a.Thm_GlobalTheory_Cyc_DiffSmall_finite_Ks
import Theorems.hex_27.hex_b7.Thm_GlobalTheory_Cyc_IsCyc_continuous
import Theorems.hex_f6.hex_fe.Thm_GlobalTheory_Cyc_LiftExp_norm_zpow_sub_one
import Theorems.hex_ca.hex_03.Thm_GlobalTheory_Cyc_TwistLift_contAction_charRep
import Theorems.hex_16.hex_a6.Thm_GlobalTheory_Cyc_TwistLift_continuous_fixingSubgroupEquiv
import Theorems.hex_3a.hex_24.Thm_GlobalTheory_Cyc_TwistLift_continuous_iff_coe
import Theorems.hex_5c.hex_5e.Thm_GlobalTheory_Cyc_TwistLift_continuous_toZModPow
import Theorems.hex_2e.hex_2e.Thm_GlobalTheory_Cyc_TwistLift_finite_Ks
import Theorems.hex_4f.hex_6e.Thm_GlobalTheory_Cyc_TwistLift_isCyc_unique
import Theorems.hex_8a.hex_fd.Thm_GlobalTheory_Cyc_gen_dense
import Theorems.hex_b9.hex_32.Thm_GlobalTheory_Cyc_isCyc_cycChar
import Theorems.hex_1e.hex_9b.Thm_GlobalTheory_InertiaEigenvalues_isActC_galActC
import Theorems.hex_23.hex_a9.Thm_GlobalTheory_TateDecomp_finite_Ks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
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
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc GlobalTheory.Cyc.TwistLift GlobalTheory.ExpImage
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.ExpKernel
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.Cyc.ExpKernel
theorem _root_.solution (hT : Formalism.GaloisCohomology.LocalTateDualityK) (hE : Formalism.GaloisCohomology.LocalEulerCharK)
    (χ : GQ l →* ℚ_[l]ˣ) (hχ : IsCyc χ) (K : FinExt l) (s : ℕ) (hs : Lev l s) (e : ℕ)
    {ι : Type} [Fintype ι] (hι : Fintype.card ι = Module.finrank ℚ_[l] (Ks K s) + 1 + 1)
    (z : ι → GQ l → ℚ_[l])
    (hz : ∀ i, CocOn (Gj K s) (fun σ y => ((χ σ ^ (-(e : ℤ)) : ℚ_[l]ˣ) : ℚ_[l]) * y) Set.univ (z i)) :
    ∃ c : ι → ℚ_[l], c ≠ 0 ∧ ∀ σ ∈ Gj K s, ∑ i, c i * z i σ = 0 := by
  classical
  set L := Ks K s with hL
  set N := s + padicValNat l (e + 1) with hN
  obtain ⟨hΦ1, -⟩ := continuous_fixingSubgroupEquiv L
  set Φ := L.fixingSubgroupEquiv with hΦ
  let χZ : Formalism.GaloisCohomology.GK l L →* ℤ_[l]ˣ := (cyclotomicCharacter (PadicAlgCl l) l).comp
      (MulSemiringAction.toRingAut (Formalism.GaloisCohomology.GK l L) (PadicAlgCl l))
  have hχZ : ∀ g, ((χZ g : ℤ_[l]) : ℚ_[l]) = (χ (Φ.symm g : GQ l) : ℚ_[l]) := fun g => by
    rw [isCyc_unique hχ (isCyc_cycChar l)]; rfl
  let ψ : Formalism.GaloisCohomology.GK l L →* ℤ_[l]ˣ := χZ ^ (-(e : ℤ))
  have hψ : ∀ g, ((ψ g : ℤ_[l]) : ℚ_[l]) =
      ((χ (Φ.symm g : GQ l) ^ (-(e : ℤ)) : ℚ_[l]ˣ) : ℚ_[l]) := fun g => by
    rw [Units.val_zpow_eq_zpow_val, ← hχZ]
    have h1 : ψ g = χZ g ^ (-(e : ℤ)) := rfl
    have h2 := map_zpow (Units.map (PadicInt.Coe.ringHom (p := l)).toMonoidHom) (χZ g) (-(e : ℤ))
    have h3 := congrArg Units.val h2
    rw [Units.val_zpow_eq_zpow_val] at h3
    rw [h1]
    exact h3
  have hψc : Continuous fun g => (ψ g : ℤ_[l]) := by
    rw [continuous_iff_coe]
    simp only [hψ, Units.val_zpow_eq_zpow_val]
    exact (hχ.continuous.comp (continuous_subtype_val.comp hΦ1)).zpow₀ _
      fun g => Or.inl (Units.ne_zero _)
  obtain ⟨g₀, hg₀, hg₁⟩ := (gen_dense l _ χ (GlobalTheory.InertiaEigenvalues.isActC_galActC l) hχ K s hs).1
  have hg : ‖(χZ (Φ ⟨g₀, hg₀⟩) : ℤ_[l]) * (ψ (Φ ⟨g₀, hg₀⟩)⁻¹ : ℤ_[l]) - 1‖ =
      (l : ℝ) ^ (-(N : ℤ)) := by
    have h1 := LiftExp.norm_zpow_sub_one l s hs _ hg₁ ((e + 1 : ℕ) : ℤ) (by omega)
    rw [padicValInt.of_nat] at h1
    rw [PadicInt.norm_def]
    push_cast
    rw [hχZ, hψ, hN]
    push_cast at h1 ⊢
    rw [← h1]
    congr 2
    simp only [map_inv, MulEquiv.symm_apply_apply, Subgroup.coe_inv, Units.val_inv_eq_inv_val,
      inv_zpow', neg_neg]
    rw [zpow_add_one₀ (Units.ne_zero _), mul_comm]
  let ε := Fintype.equivFinOfCardEq hι
  obtain ⟨c, hc0, hc⟩ := GlobalTheory.Cyc.CocycleCount.dependent_of_card_le l (Formalism.GaloisCohomology.GK l L) ψ (l ^ N) (Module.finrank ℚ_[l] L + 1)
    (fun r hr => by
      have hcont : ReciprocityTheory.Gal.ContAction (ReciprocityTheory.Gal.charRep (redChar ψ r)) :=
        contAction_charRep _ ((continuous_toZModPow _).comp hψc)
      haveI : NeZero (l ^ r) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
      have hdual := hT l L (finite_Ks K s) r (ZMod (l ^ r))
        (ReciprocityTheory.Gal.charRep (redChar ψ r)) hr hcont
      exact GlobalTheory.Cyc.CocycleCount.card_cocycles_charRep_modPow_le_of_duality l _ χZ ψ hψc N r _ _ hg hdual.1 hdual.2.2.2.2.1
        (hE l L (finite_Ks K s) r (ZMod (l ^ r)) (ReciprocityTheory.Gal.charRep (redChar ψ r)) hr hcont))
    (fun i g => z (ε.symm i) (Φ.symm g : GQ l))
    (fun i => (hz _).1.comp_continuous (continuous_subtype_val.comp hΦ1) fun g => (Φ.symm g).2)
    (fun i g h => by
      rw [hψ, map_mul]
      exact (hz _).2.2 _ (Φ.symm g).2 _ (Φ.symm h).2)
  refine ⟨fun i => c (ε i), fun h => hc0 (funext fun i => ?_), fun σ hσ => ?_⟩
  · simpa using congrFun h (ε.symm i)
  · have h1 := hc (Φ ⟨σ, hσ⟩)
    rw [MulEquiv.symm_apply_apply] at h1
    rw [← h1, ← ε.sum_comp]
    simp
end GlobalTheory.Cyc.ExpKernel
