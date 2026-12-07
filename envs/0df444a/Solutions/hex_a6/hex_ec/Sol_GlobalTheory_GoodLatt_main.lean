-- Prove2me | solution 1 for GlobalTheory.GoodLatt.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:18:07.514334+00:00
-- url     : https://prove2.me/submissions/c258de67-f0a1-47dc-845f-61009e4bb306

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_3f.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameInertiaCharactersPowersOfOmegaStatement
import Definitions.hex_1f.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineOfInertiaTrivialOnCrystallinePeriodsStatement
import Definitions.hex_f7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PotentiallyCrystallineModuleEqCrystallineRestric
import Definitions.hex_45.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InerDecomp
import Definitions.hex_b3.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobStableInertiaThrough
import Definitions.hex_da.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaQlLeInertiaOfFiniteExtensionStatement
import Definitions.hex_66.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaConjMemStatement
import Definitions.hex_4a.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobInvMulMemInerStatement
import Definitions.hex_53.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTameFieldGoodLatticePotentiallyCrystalline
import Theorems.hex_03.hex_f2.Thm_GlobalTheory_GoodLatt_chars_main
import Theorems.hex_97.hex_37.Thm_GlobalTheory_GoodLatt_dpcris_ann
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_9f.hex_0b.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_main
import Theorems.hex_6c.hex_75.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_main
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ab.hex_8b.Thm_Formalism_NG_epsMap_apply
import Theorems.hex_62.hex_d7.Thm_GlobalTheory_ArtinSchreierWitt_main
import Theorems.hex_38.hex_fa.Thm_GlobalTheory_BKReal_PiSys_gal_pi
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_14.hex_c4.Thm_GlobalTheory_CrysInertDescent_conj_mem
import Theorems.hex_58.hex_47.Thm_GlobalTheory_CrysInertDescent_main
import Theorems.hex_c2.hex_80.Thm_GlobalTheory_Cyc_IoMap_main
import Theorems.hex_8f.hex_b4.Thm_GlobalTheory_DRFil_actVdR_tmul
import Theorems.hex_ee.hex_50.Thm_GlobalTheory_DeRhamCompare_co_tmul
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
import Theorems.hex_11.hex_1a.Thm_GlobalTheory_DiscEval_main
import Theorems.hex_33.hex_c0.Thm_GlobalTheory_HWL_TensorWitt_main
import Theorems.hex_92.hex_4a.Thm_GlobalTheory_InertiaDecomp_iner_decomp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_ff.hex_f6.Thm_GlobalTheory_IsolatedTheoremThree_main
import Theorems.hex_03.hex_2c.Thm_GlobalTheory_MemLoc_SecUniq_main
import Theorems.hex_bf.hex_3d.Thm_GlobalTheory_NormPowSubOne_main
import Theorems.hex_3e.hex_4b.Thm_GlobalTheory_PcRes_main
import Theorems.hex_d4.hex_d2.Thm_GlobalTheory_Per_AinfComplete_main
import Theorems.hex_4b.hex_df.Thm_GlobalTheory_PowFixNear_main
import Theorems.hex_75.hex_f6.Thm_GlobalTheory_SimpStatement_main
import Theorems.hex_a8.hex_a7.Thm_GlobalTheory_T_conj_mem_inertia_of_mem
import Theorems.hex_fd.hex_82.Thm_GlobalTheory_T_crystalline_of_inertia_trivial_on_crystallinePeriods
import Theorems.hex_3d.hex_29.Thm_GlobalTheory_T_exists_frob_inv_mul_mem_inertia
import Theorems.hex_a8.hex_84.Thm_GlobalTheory_T_inertia_Ql_le_inertia_of_finite_extension
import Theorems.hex_58.hex_68.Thm_GlobalTheory_T_tame_inertia_characters_powers_of_omega
import Theorems.hex_3b.hex_b1.Thm_GlobalTheory_TameIner_main
import Theorems.hex_6a.hex_22.Thm_GlobalTheory_WittTensorFixed_main
import Theorems.hex_50.hex_8c.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_main
import Theorems.hex_67.hex_26.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_main
import Theorems.hex_ab.hex_b1.Thm_ReciprocityTheory_Coh_Cx_Hom_H_cls
import Theorems.hex_2d.hex_67.Thm_ReciprocityTheory_Coh_Cx_Hom_Z_apply
import Theorems.hex_3d.hex_fa.Thm_ReciprocityTheory_Coh_Cx_Hom_comp_f
import Theorems.hex_48.hex_80.Thm_ReciprocityTheory_Coh_Cx_Hom_id_H
import Theorems.hex_04.hex_b3.Thm_ReciprocityTheory_Coh_Cx_Hom_id_f
import Theorems.hex_01.hex_47.Thm_ReciprocityTheory_Coh_Cx_cls_add
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_Coh_Cx_cls_d
import Theorems.hex_e0.hex_0a.Thm_ReciprocityTheory_Coh_Cx_cls_eq_zero_iff
import Theorems.hex_a3.hex_f8.Thm_ReciprocityTheory_Coh_Cx_cls_neg
import Theorems.hex_e5.hex_0b.Thm_ReciprocityTheory_Coh_Cx_cls_smul
import Theorems.hex_5c.hex_d8.Thm_ReciprocityTheory_Coh_Cx_cls_sub
import Theorems.hex_72.hex_c2.Thm_ReciprocityTheory_Coh_Cx_cls_zero
import Theorems.hex_dc.hex_81.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_Tmap_mk
import Theorems.hex_e9.hex_b3.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_dHom_apply
import Theorems.hex_b1.hex_29.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_kerMap_coe
import Theorems.hex_4f.hex_01.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_IsFrob_pow_apply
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.NG.epsMap_apply
attribute [local simp] GlobalTheory.BK.Hom.onPol_cls
attribute [local simp] GlobalTheory.BK.coe_Eunit
attribute [local simp] GlobalTheory.BK.hat_coe
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.DRFil.actVdR_tmul
attribute [local simp] GlobalTheory.DeRhamCompare.co_tmul
attribute [local simp] GlobalTheory.Decompl.crd_tmul
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.H_cls
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.Z_apply
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.comp_f
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_H
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_f
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_add
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_d
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_eq_zero_iff
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_neg
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_smul
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_sub
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_zero
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.Tmap_mk
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.dHom_apply
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.kerMap_coe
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
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory.GoodLatt
set_option maxHeartbeats 1000000
namespace GlobalTheory.GoodLatt
theorem _root_.solution : GlobalTheory.Published.FontaineBcris → ∀ (l : ℕ) [Fact l.Prime] (a e : ℕ) [NeZero a] [NeZero e] (ϖ : PiSys l e) (LL : FinExt l) [HasUnr a LL] [TameDescentExponentData ↥LL.1 l e a] (Pl : LocPrime l) (AI : LocAinf l Pl), IsStd Pl AI → a = (l - 1).factorial → ∀ (K' : FinExt l) (h : (Formalism.MainNotions.ElementDenominator.qlExt l).1 ≤ K'.1) (hN : (GKin h).Normal) (hF : (GKin h).FiniteIndex) (hS : ∀ (g : Gl l) (c : ↥(K0 K')), ∃ c' : ↥(K0 K'), (Pl.PD (Formalism.MainNotions.ElementDenominator.qlExt l)).actB g (algebraMap ↥(K0 K') Pl.R.B c) = algebraMap ↥(K0 K') Pl.R.B c') (Sig : Finset ((pc Pl h hN hF hS).Iner →* (↥LL.1)ˣ)) (Fr : Gl l) (N : ℕ), (pc Pl h hN hF hS).IsFrob Fr → FrobStable (pc Pl h hN hF hS).Iner Fr Sig → 1 ∈ Sig → Sig.card ≤ N → N < l → (∀ χ ∈ Sig, ∀ g : (pc Pl h hN hF hS).Iner, (g : Gl l) ∈ (pc Pl h hN hF hS).H → χ g = 1) → (∀ χ ∈ Sig, Nat.Coprime (orderOf χ) l) → ∃ Sig' : Finset (ZMod e), (∀ c ∈ Sig', (l : ZMod e) * c ∈ Sig') ∧ (0 : ZMod e) ∈ Sig' ∧ Sig'.card ≤ N ∧ maxPeriod l Sig' = Formalism.MainNotions.ElementDenominator.rPrime (pc Pl h hN hF hS).Iner Fr Sig ∧ ∀ T : QLat LL, (pc Pl h hN hF hS).IsPotCrys T.ρ → (pc Pl h hN hF hS).InertiaThrough T.ρ Sig → IsCrys (Pl.PD (ϖ.field a)) (resF T (ϖ.field a)).ρ ∧ TameType a ϖ Pl T Sig' := by
  intro hB l _ a e _ _ ϖ LL _ _ Pl AI hStd ha K' h hN hF hS Sig Fr N hFr hFS h1 hcard hNl hH hcop
  classical
  obtain ⟨hw1, ⟨g0, hg0, w0, hw0, hprim⟩, hchar⟩ := GlobalTheory.T.tame_inertia_characters_powers_of_omega l a e ϖ LL
  have hIK : IK (Formalism.MainNotions.ElementDenominator.qlExt l) ≤ (pc Pl h hN hF hS).Iner := fun g hg => GlobalTheory.T.inertia_Ql_le_inertia_of_finite_extension l Pl K' h hN hF hS g hg
  let res : ((pc Pl h hN hF hS).Iner →* (↥LL.1)ˣ) → (↥(IK (Formalism.MainNotions.ElementDenominator.qlExt l)) →* (↥LL.1)ˣ) :=
    fun χ => χ.comp (Subgroup.inclusion hIK)
  have hres : ∀ χ (g : ↥(IK (Formalism.MainNotions.ElementDenominator.qlExt l))), res χ g = χ ⟨g, hIK g.2⟩ := fun _ _ => rfl
  obtain ⟨Φ, hΦ, hj⟩ := GlobalTheory.T.exists_frob_inv_mul_mem_inertia l Pl AI hStd K' h hN hF hS Fr hFr
  have hopen : ∀ χ ∈ Sig, IsOpen ((res χ).ker : Set ↥(IK (Formalism.MainNotions.ElementDenominator.qlExt l))) := by
    intro χ hχ
    have hK'open : IsOpen ((GK K' : Subgroup (GQ l)) : Set (GQ l)) := by
      haveI : FiniteDimensional ℚ_[l] K'.1 := K'.2
      exact IntermediateField.fixingSubgroup_isOpen K'.1
    refine Subgroup.isOpen_mono (H₁ := (GK K').comap
      ((GK (Formalism.MainNotions.ElementDenominator.qlExt l)).subtype.comp (IK (Formalism.MainNotions.ElementDenominator.qlExt l)).subtype)) ?_ ?_
    · intro x hx
      rw [MonoidHom.mem_ker, hres]
      exact hH χ hχ _ hx
    · exact hK'open.preimage (continuous_subtype_val.comp continuous_subtype_val)
  have hcop' : ∀ χ ∈ Sig, Nat.Coprime (orderOf (res χ)) l := by
    intro χ hχ
    refine Nat.Coprime.coprime_dvd_left (orderOf_dvd_of_pow_eq_one ?_) (hcop χ hχ)
    ext g
    have h2 : (χ ^ orderOf χ) ⟨g, hIK g.2⟩ = 1 := by rw [pow_orderOf_eq_one]; rfl
    rw [MonoidHom.pow_apply] at h2
    rw [MonoidHom.pow_apply, hres, h2]
    rfl

  have hR : ∀ χ ∈ Sig, ∀ g h' : (pc Pl h hN hF hS).Iner, (h' : Gl l) ∈ IK (Formalism.MainNotions.ElementDenominator.qlExt l) →
      (g : Gl l) = Fr⁻¹ * h' * Fr → χ h' = χ g ^ l := by
    intro χ hχ g h' hh' hg
    have hg' : Φ⁻¹ * (h' : Gl l) * Φ ∈ IK (Formalism.MainNotions.ElementDenominator.qlExt l) := GlobalTheory.T.conj_mem_inertia_of_mem l _ Φ hh'
    have key : χ h' = χ ⟨Φ⁻¹ * (h' : Gl l) * Φ, hIK hg'⟩ ^ l :=
      (hchar (res χ) (hopen χ hχ) (hcop' χ hχ)).1 Φ hΦ ⟨_, hg'⟩ ⟨h', hh'⟩ rfl
    let j : (pc Pl h hN hF hS).Iner := ⟨Φ⁻¹ * Fr, hj⟩
    have e2 : (⟨Φ⁻¹ * (h' : Gl l) * Φ, hIK hg'⟩ : (pc Pl h hN hF hS).Iner) = j * g * j⁻¹ := by
      apply Subtype.ext
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, j]
      rw [hg]
      group
    rw [e2, map_mul, map_mul, map_inv, mul_comm (χ j) (χ g), mul_inv_cancel_right] at key
    exact key

  have hcx : ∀ χ ∈ Sig, (∀ g : (pc Pl h hN hF hS).Iner, (g : Gl l) ∈ IK (Formalism.MainNotions.ElementDenominator.qlExt l) → χ g ^ e = 1) →
      ∃ c : ZMod e, ∀ g : (pc Pl h hN hF hS).Iner, (g : Gl l) ∈ IK (Formalism.MainNotions.ElementDenominator.qlExt l) → ∀ w : ↥LL.1,
        (w : Om l) * ϖ.seq 0 = ((g : Gl l) : GQ l) (ϖ.seq 0) → ((χ g : (↥LL.1)ˣ) : ↥LL.1) = w ^ c.val := by
    intro χ hχ hχe
    have hre : res χ ^ e = 1 := by
      ext g
      rw [MonoidHom.pow_apply, hres, hχe ⟨g, hIK g.2⟩ g.2]
      rfl
    obtain ⟨c, hc⟩ := (hchar (res χ) (hopen χ hχ) (hcop' χ hχ)).2 hre
    exact ⟨c, fun g hg w hw => hc ⟨g, hg⟩ w hw⟩
  have he1 : e + 1 = l ^ a := TameDescentExponentData.succ_eq (K := ↥LL.1) (l := l) (e := e) (a := a)
  have hka : ∀ k, 1 ≤ k → k ≤ N → k ∣ a := by
    intro k hk1 hkN
    rw [ha]
    exact Nat.dvd_factorial hk1 (by omega)
  obtain ⟨Sig', hl, h0, hc, hmax, hSig⟩ := chars_main (pc Pl h hN hF hS).Iner (IK (Formalism.MainNotions.ElementDenominator.qlExt l)) (pc Pl h hN hF hS).H
    (fun g (w : ↥LL.1) => (w : Om l) * ϖ.seq 0 = ((g : Gl l) : GQ l) (ϖ.seq 0)) l a e N Fr Sig
    (Nat.one_le_iff_ne_zero.2 (NeZero.ne a)) hka he1 hIK (pc Pl h hN hF hS).normal
    (fun F g hg => GlobalTheory.conj_mem_Iner _ F g hg) (fun τ g hg => GlobalTheory.T.conj_mem_inertia_of_mem l g τ hg)
    (fun g hg => GlobalTheory.InertiaDecomp.iner_decomp l Pl _ K' h hN hF hS g hg)
    hFS h1 hcard hH hR hw1 g0 hg0 w0 hw0 hprim hcx
  refine ⟨Sig', hl, h0, hc, hmax, ?_⟩
  intro T hpot hthr
  have hPR := GlobalTheory.PcRes.main l Pl (Formalism.MainNotions.ElementDenominator.qlExt l) K' LL h hN hF hS T.V T.ρ
  have hcrys : IsCrys (Pl.PD K') (resF T K').ρ := hPR.2.1 hpot
  have hD : ∀ x ∈ Dcris (Pl.PD K') (resF T K').ρ, x ∈ (pc Pl h hN hF hS).Dpcris T.ρ := by
    intro x hx
    have hx' : x ∈ Dcris (Pl.PD K') (T.ρ.comp (Subgroup.inclusion (GK_le h))) := hx
    exact hPR.1.ge hx'
  have hNK' : (GK K').Normal := by
    constructor
    intro n hn g
    have hmem : ∀ g' : GQ l, g' ∈ GK (Formalism.MainNotions.ElementDenominator.qlExt l) := by
      intro g'
      show g' ∈ (⊥ : IntermediateField ℚ_[l] (Om l)).fixingSubgroup
      rw [IntermediateField.mem_fixingSubgroup_iff]
      rintro x hx
      obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.1 hx
      exact g'.commutes c
    have := hN.conj_mem ⟨n, hmem n⟩ (by rw [GKin, Subgroup.mem_subgroupOf]; exact hn) ⟨g, hmem g⟩
    rw [GKin, Subgroup.mem_subgroupOf] at this
    exact this
  obtain ⟨hI1, hI2⟩ := GlobalTheory.T.crystalline_of_inertia_trivial_on_crystallinePeriods hB l LL Pl AI hStd K' (ϖ.field a) hNK' T hcrys
  refine ⟨hI1 ?_, ?_⟩
  · intro g hg hgF x hx
    have hA := dpcris_ann _ _ _ hthr ⟨g, hIK hg⟩ (Polynomial.X - Polynomial.C 1) ?_ x (hD x hx)
    · simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, map_one] at hA
      have h2 : actVB (pc Pl h hN hF hS).PD T.ρ g (@id (T.V ⊗[ℚ_[l]] Pl.R.B) x) -
          @id (T.V ⊗[ℚ_[l]] Pl.R.B) x = 0 := hA
      exact sub_eq_zero.1 h2
    · intro χ hχ
      obtain ⟨c, -, hcχ⟩ := hSig χ hχ
      have h1' := hcχ ⟨g, hIK hg⟩ hg 1 (by simpa using (ϖ.gal_pi a ⟨g, hgF⟩).symm)
      rw [one_pow] at h1'
      rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, h1', sub_self]
  · intro g hg w hw
    apply hI2 g hg
    intro x hx
    apply dpcris_ann _ _ _ hthr ⟨g, hIK hg⟩ _ _ x (hD x hx)
    intro χ hχ
    obtain ⟨c, hc', hcχ⟩ := hSig χ hχ
    rw [hcχ ⟨g, hIK hg⟩ hg w hw, Polynomial.IsRoot, Polynomial.eval_prod]
    exact Finset.prod_eq_zero hc' (by simp)
end GlobalTheory.GoodLatt
