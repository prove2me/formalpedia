-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TBOne.exists_beta_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T20:23:48.917606+00:00
-- url     : https://prove2.me/submissions/9aae7276-4800-4301-9ef6-09cf3ae0d9b4

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_aa.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XiQuotientInvariantsLiftRationally
import Definitions.hex_31.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteDimensionalKsOfGood
import Definitions.hex_68.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamSubrepQuotientAndStrictness
import Definitions.hex_f9.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamRepresentationTensorComparison
import Definitions.hex_fb.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamFilQuotientXiPowerAinf
import Definitions.hex_0a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyThetaOnBdRPlusPeriodData
import Definitions.hex_d5.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SesLatticeTrivialQuotient
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_fa.hex_c2.Thm_GlobalTheory_BdRQuot_fil_quotient
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_8f.hex_b4.Thm_GlobalTheory_DRFil_actVdR_tmul
import Theorems.hex_ee.hex_50.Thm_GlobalTheory_DeRhamCompare_co_tmul
import Theorems.hex_ba.hex_96.Thm_GlobalTheory_InvariantLift_beta_act
import Theorems.hex_9c.hex_f4.Thm_GlobalTheory_InvariantLift_beta_eE
import Theorems.hex_8b.hex_16.Thm_GlobalTheory_InvariantLift_beta_smul
import Theorems.hex_b1.hex_4e.Thm_GlobalTheory_InvariantLift_eE_coe
import Theorems.hex_dd.hex_8d.Thm_GlobalTheory_InvariantLift_iD_apply
import Theorems.hex_22.hex_40.Thm_GlobalTheory_InvariantLift_xiU_coe
import Theorems.hex_1f.hex_f8.Thm_GlobalTheory_InvariantLift_zpow_mul_mem
import Theorems.hex_83.hex_44.Thm_GlobalTheory_Per_ExactMult_map_mul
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
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.DRFil.actVdR_tmul
attribute [local simp] GlobalTheory.DeRhamCompare.co_tmul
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TBOne
open TensorProduct Module GlobalTheory.InvariantLift
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} (AI : LocAinf l P)
namespace GlobalTheory.CompanionTheory.TBOne
theorem _root_.solution (LT : LocTied l P AI) (J : ThetaL P AI) (K : FinExt l) (a : ℤ) :
    ∃ β : ↥(Mxi (AinfSub l) (xiU AI) a) →+ P.R.BdR,
      (∀ (c : ℤ_[l]) m, β (c • m) = algebraMap ℤ_[l] ℚ_[l] c • β m) ∧
      (∀ m, β m ∈ (P.PD K).Fil a) ∧
      (∀ b, a ≤ b → ∀ m, β m ∈ (P.PD K).Fil b ↔ (m : WCb l) ∈ Mxi (AinfSub l) (xiU AI) b) ∧
      (∀ b, a ≤ b → ∀ x ∈ (P.PD K).Fil a, ∃ (k : ℕ) (m : ↥(Mxi (AinfSub l) (xiU AI) a)),
        algebraMap ℤ_[l] ℚ_[l] (l : ℤ_[l]) ^ k • x - β m ∈ (P.PD K).Fil b) ∧
      (∀ (g : GQ l) (m m' : ↥(Mxi (AinfSub l) (xiU AI) a)), (m' : WCb l) = AI.actWCbHom g m →
        β m' = P.actQdR g (β m)) ∧
      (a = 0 → ∀ m : ↥(Mxi (AinfSub l) (xiU AI) a), (m : WCb l) = 1 → β m = 1) := by
  have hF : ∀ c x, x ∈ (P.PD K).Fil c ↔ x ∈ (P.PD (botExt l)).Fil c := fun c x => by
    rw [← SetLike.mem_coe, P.PD_Fil K (botExt l) c, SetLike.mem_coe]
  obtain ⟨-, -, w, hw, ht, -⟩ := GlobalTheory.BdRQuot.fil_quotient l P AI LT J 0
  have hunit : IsUnit (P.ιB P.tB) := by
    have := (P.PD (botExt l)).t_unit
    rw [P.period_datum_t_eq] at this
    exact this.map P.ιB
  rw [ht] at hunit
  obtain ⟨u, hu⟩ := isUnit_of_mul_isUnit_left hunit
  have H := zpow_mul_mem AI u hu J w hw ht a
  refine ⟨beta AI u a, beta_smul AI u LT a, ?_, ?_, ?_, beta_act AI u hu a, ?_⟩
  · intro m
    obtain ⟨y, rfl⟩ := (eE AI a).surjective m
    rw [hF, beta_eE]
    have := (H 0 (iD AI y)).mpr (AI.ainf_image_mem_filtration_zero (botExt l) y)
    rwa [zero_add] at this
  · intro b hab m
    obtain ⟨n, rfl⟩ := Int.exists_add_of_le hab
    obtain ⟨y, rfl⟩ := (eE AI a).surjective m
    obtain ⟨-, h2, -⟩ := GlobalTheory.BdRQuot.fil_quotient l P AI LT J n
    rw [hF, beta_eE, add_comm a, H, iD_apply, h2, eE_coe]
    have key : ∀ y' : Ainf l, (((xiU AI) ^ ((n : ℤ) + a) : (WCb l)ˣ) : WCb l) * inclW l y' =
        (((xiU AI) ^ a : (WCb l)ˣ) : WCb l) * inclW l (AI.ξ ^ n * y') := by
      intro y'
      rw [zpow_add, Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val, xiU_coe, map_mul, map_pow]
      ring
    constructor
    · rintro ⟨y', rfl⟩
      exact ⟨inclW l y', ⟨y', rfl⟩, key y'⟩
    · rintro ⟨_, ⟨y', rfl⟩, h⟩
      refine ⟨y', inclW_inj (((xiU AI) ^ a).isUnit.mul_left_cancel ?_)⟩
      rw [← key]
      exact h.symm
  · intro b hab x hx
    obtain ⟨n, rfl⟩ := Int.exists_add_of_le hab
    obtain ⟨h1, -, -⟩ := GlobalTheory.BdRQuot.fil_quotient l P AI LT J n
    have hx' : (((u ^ a)⁻¹ : (P.R.BdR)ˣ) : P.R.BdR) * x ∈ (P.PD (botExt l)).Fil 0 := by
      rw [← H 0, ← mul_assoc, Units.mul_inv, one_mul, zero_add, ← hF]
      exact hx
    obtain ⟨k, y, hy⟩ := h1 _ hx'
    refine ⟨k, eE AI a y, ?_⟩
    rw [← H, add_comm, ← hF] at hy
    convert hy using 1
    rw [beta_eE, mul_sub, iD_apply, mul_left_comm, ← mul_assoc _ _ x, Units.mul_inv, one_mul,
      map_natCast, Algebra.smul_def, map_pow, map_natCast]
  · rintro rfl m hm
    obtain ⟨y, rfl⟩ := (eE AI 0).surjective m
    have h1 : inclW l y = 1 := by
      have := hm
      rw [eE_coe] at this
      simpa using this
    have h2 : y = 1 := inclW_inj (h1.trans (map_one _).symm)
    rw [beta_eE, h2]
    simp
end GlobalTheory.CompanionTheory.TBOne
