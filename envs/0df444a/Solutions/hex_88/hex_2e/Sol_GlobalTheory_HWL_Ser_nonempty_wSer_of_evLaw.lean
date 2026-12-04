-- Prove2me | solution 1 for GlobalTheory.HWL.Ser.nonempty_wSer_of_evLaw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:17:01.978209+00:00
-- url     : https://prove2.me/submissions/900a4f49-e713-4994-b498-19be41fbbe50

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_1c.hex_98.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CyclotomicFrobeniusPowerSeriesXEqMulQuotient
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_cb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankCyclotomicExtAndCyclotomicCharSurjective
import Definitions.hex_b4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocPrimeVNormalised
import Definitions.hex_7b.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueEv
import Definitions.hex_2e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneAddXMulDerivativeBinomial
import Theorems.hex_68.hex_0a.Thm_GlobalTheory_HWL_Ser_ev_gam
import Theorems.hex_e3.hex_21.Thm_GlobalTheory_HWL_Ser_exists_ev
import Theorems.hex_4d.hex_c6.Thm_GlobalTheory_HWL_Ser_exists_primitive_pow
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_5c.hex_66.Thm_GlobalTheory_Fon_EE_dense
import Theorems.hex_7f.hex_fc.Thm_GlobalTheory_Fon_EE_inj
import Theorems.hex_f6.hex_c3.Thm_GlobalTheory_Fon_EE_sat
import Theorems.hex_8e.hex_6e.Thm_GlobalTheory_Fon_X_mul_qq
import Theorems.hex_2b.hex_2c.Thm_GlobalTheory_Fon_coeff_one_gam_X
import Theorems.hex_90.hex_50.Thm_GlobalTheory_Fon_constantCoeff_gam_X
import Theorems.hex_12.hex_a7.Thm_GlobalTheory_Fon_cyclotomicFrobeniusPowerSeries_X_eq_mul_quotient
import Theorems.hex_87.hex_a7.Thm_GlobalTheory_Fon_cyclotomicFrobenius_comm_gammaAction
import Theorems.hex_4e.hex_e4.Thm_GlobalTheory_Fon_gamEE_ext
import Theorems.hex_4a.hex_8d.Thm_GlobalTheory_Fon_gam_l
import Theorems.hex_50.hex_4d.Thm_GlobalTheory_Fon_phiEE_ext
import Theorems.hex_93.hex_9e.Thm_GlobalTheory_HWL_SeriesEval_exists_ev
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_02.hex_fb.Thm_P2M_GlobalTheory_Fon_EE_isUnit___5bd346588a59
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
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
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
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.Ser
open PowerSeries
variable {l : ℕ} [Fact l.Prime] {O L : Type} [CommRing O] [Field L] [CharZero L] [Algebra ℚ L] [Algebra ℤ_[l] O]
  [Algebra ℤ_[l] L] [Algebra O L] [IsScalarTower ℤ_[l] O L] {v : AddValuation L (WithTop ℚ)}
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] {PD : PeriodData G Qp K₀ K B BdR}
    [Algebra Qp L] [TopologicalSpace L] {n s : ℕ}
namespace GlobalTheory.HWL.Ser
theorem _root_.solution [NeZero n] [IsHausdorff (Ideal.span {(l : O)}) O] (Γ : WGam PD L O v n s)
    (hp : PD.p = l) (c : Γ.Gam →* ℤ_[l]ˣ) (hc : ∀ g, algebraMap ℤ_[l] O (c g : ℤ_[l]) = (Γ.χΓ g : O))
    (hv : ∀ (c : ℤ_[l]) (j a : ℕ), (j : WithTop ℚ) ≤ v (algebraMap ℤ_[l] L c - (a : L)) →
      (l : ℤ_[l]) ^ j ∣ c - a) (H : EvLaw l (O := O) v inferInstance) : Nonempty (WSer Γ) := by
  have hc' : ∀ g, algebraMap O L (Γ.χΓ g : O) = algebraMap ℤ_[l] L (c g : ℤ_[l]) :=
    fun g => by rw [← hc, ← IsScalarTower.algebraMap_apply]
  obtain ⟨ev, hX, hjunk, hnorm⟩ := exists_ev H
  refine ⟨{
    φ₀ := GlobalTheory.Fon.phi0 l O
    q₀ := GlobalTheory.Fon.qq l O
    q₀_def := by rw [hp]; exact GlobalTheory.Fon.X_mul_qq _ _
    φ₀_X := GlobalTheory.Fon.cyclotomicFrobeniusPowerSeries_X_eq_mul_quotient _ _
    γ₀ := (GlobalTheory.Fon.gamHom O).comp ((Units.coeHom ℤ_[l]).comp c)
    γ₀_comm := fun g a => GlobalTheory.Fon.cyclotomicFrobenius_comm_gammaAction _ _ a
    γ₀_X := fun g => ⟨GlobalTheory.Fon.constantCoeff_gam_X _ _, (GlobalTheory.Fon.coeff_one_gam_X _ _).trans (hc g)⟩
    EE := GlobalTheory.Fon.EE l O n
    eeAlgA := GlobalTheory.Fon.algEE l O n
    eeTow := GlobalTheory.Fon.towEE l O n
    EE_inj := GlobalTheory.Fon.EE_inj _ _ _
    EE_π := GlobalTheory.Fon.EE_isUnit_π _ _ _
    EE_complete := by rw [hp]; exact GlobalTheory.Fon.lComplete_EE _ _ _
    EE_dense := by rw [hp]; exact GlobalTheory.Fon.EE_dense _ _ _
    EE_sat := by rw [hp]; exact GlobalTheory.Fon.EE_sat _ _ _
    φE := GlobalTheory.Fon.phiEE _ _ _
    φE_ext := GlobalTheory.Fon.phiEE_ext _ _ _
    γE := (GlobalTheory.Fon.gamEE _ _).comp c
    γE_ext := fun g a => GlobalTheory.Fon.gamEE_ext _ _ (c g) a
    lev := fun i ζ => (ev ζ).comp (Pi.evalAlgHom O (fun _ => O⟦X⟧) i)
    lev_letter := fun i ζ a h => ?_
    lev_π := ?_
    lev_cont := fun i ζ a k r => (H _ (hnorm ζ)).2 (ev ζ) rfl (a i) k r
    lev_Γ := ?_
    lev_φ := ?_
    lev_junk := ?_ }⟩
  · change ev ζ (a i) = 0
    rw [h, map_zero]
  · rw [hp]
    intro i ζ h
    refine ⟨exp L, constantCoeff_exp, derivative_exp _, ?_⟩
    change 1 + ev ζ X = _
    rw [hX ζ h, add_sub_cancel]
  · rw [hp]
    rintro g i ζ _ j a h hj rfl f
    rw [hc'] at hj ⊢
    exact ev_gam H h.pow_eq_one _ (hv _ j a hj) (hX ζ ⟨j, h⟩) (hX _ (exists_primitive_pow h a)) (f i)
  · rw [hp]
    rintro i ζ ⟨j, h⟩ f
    have := ev_gam H h.pow_eq_one (l : ℤ_[l]) (a := l) (by simp) (hX ζ ⟨j, h⟩) (hX _ (exists_primitive_pow h l))
      (f (i - 1))
    rw [GlobalTheory.Fon.gam_l, map_natCast] at this
    exact this
  · rw [hp]
    intro i ζ h
    rw [hjunk ζ h]
end GlobalTheory.HWL.Ser
