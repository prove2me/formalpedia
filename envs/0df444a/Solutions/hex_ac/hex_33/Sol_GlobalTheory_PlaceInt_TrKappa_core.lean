-- Prove2me | solution 1 for GlobalTheory.PlaceInt.TrKappa.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:37:30.384246+00:00
-- url     : https://prove2.me/submissions/95a41b5a-a1d9-40c6-898a-a9cf673327d3

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_e9.hex_95.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalModuleMatrixApplyPointsActionLaws
import Definitions.hex_8c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsIntegralExponentialSimilitudeGauge
import Definitions.hex_5d.hex_29.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ProdSymmetricTranslationUnitsEqKappaRatio
import Theorems.hex_e8.hex_b9.Thm_GlobalTheory_PlaceInt_TrKappa_iter_zero
import Theorems.hex_18.hex_90.Thm_GlobalTheory_PlaceInt_TrKappa_iter_succ
import Theorems.hex_7a.hex_18.Thm_GlobalTheory_PlaceInt_TrKappa_iter_mul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_80.hex_f4.Thm_GlobalTheory_FamGerm_Pt1_Transl_mul
import Theorems.hex_45.hex_0d.Thm_GlobalTheory_FormalCalc_formalExp_zero
import Theorems.hex_5a.hex_9e.Thm_GlobalTheory_FormalCalc_formalLog_one
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_3e.hex_a0.Thm_GlobalTheory_FormalSeries_jacobian_X
import Theorems.hex_3d.hex_4e.Thm_GlobalTheory_FormalSeries_jacobian_apply
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
attribute [local simp] GlobalTheory.FormalCalc.formalExp_zero
attribute [local simp] GlobalTheory.FormalCalc.formalLog_one
attribute [local simp] GlobalTheory.FormalSeries.jacobian_X
attribute [local simp] GlobalTheory.FormalSeries.jacobian_apply
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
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
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open ReciprocityTheory.ChartRestriction.G.TB.WickVanishing GlobalTheory.PlaceInt.MatAct GlobalTheory.PlaceInt.Kappa
open GlobalTheory GlobalTheory.PlaceInt GlobalTheory.PlaceInt.TrKappa
variable {R : Type} [CommRing R]
namespace GlobalTheory.PlaceInt.TrKappa
theorem _root_.solution [IsDomain R] [CharZero R] (ψ E0 Ea En : R →+* R) (U κ T I : R) (N : ℕ) (hN : Odd N)
    (h1 : ∀ f, ψ (E0 f) = E0 f) (h2 : ∀ f, ψ (Ea f) = Ea f) (h3 : ∀ f, E0 (E0 f) = E0 f)
    (h4 : ∀ f, E0 (Ea f) = Ea f) (h5 : ∀ f, En (E0 f) = E0 f) (h6 : ∀ f, E0 (ψ f) = Ea f)
    (h7 : ∀ f, En (ψ f) = E0 f) (hκ : IsUnit κ) (hU : IsUnit U) (hκ0 : E0 κ = 1) (hper : ψ^[N] κ = κ)
    (hord : iter ψ U N = 1)
    (hcube : ψ (ψ κ) * κ * Ea κ * Ea κ * T = ψ κ * ψ κ * Ea (ψ κ))
    (hmul : ψ U * E0 U = U * Ea U * T) (hneg : En κ * I = Ea κ) (hsym : E0 U * I * En U = 1) :
    U * ψ κ = κ := by
  obtain ⟨k', hk'⟩ := hκ.exists_right_inv
  have hκne : κ ≠ 0 := hκ.ne_zero
  obtain ⟨χ, hχ⟩ : ∃ χ, χ * κ = U * ψ κ := ⟨U * ψ κ * k', by linear_combination U * ψ κ * hk'⟩
  have hχu : IsUnit χ := isUnit_of_mul_isUnit_left (hχ ▸ hU.mul (hκ.map ψ))
  have e0 : E0 χ = E0 U * Ea κ := by
    have := congrArg E0 hχ
    rwa [map_mul, map_mul, hκ0, _root_.mul_one, h6] at this
  have e1 : ψ χ * ψ κ = ψ U * ψ (ψ κ) := by rw [← map_mul, hχ, map_mul]
  have e2 : Ea χ * Ea κ = Ea U * Ea (ψ κ) := by rw [← map_mul, hχ, map_mul]
  have e3 : ψ χ * E0 χ = χ * Ea χ := by
    have hne : ψ κ * κ * Ea κ ≠ 0 := (((hκ.map ψ).mul hκ).mul (hκ.map Ea)).ne_zero
    apply mul_right_cancel₀ hne
    rw [e0]
    linear_combination (E0 U * Ea κ * κ * Ea κ) * e1 + (ψ (ψ κ) * κ * Ea κ * Ea κ) * hmul + (U * Ea U) * hcube
      - (ψ κ * Ea χ * Ea κ) * hχ - (U * ψ κ * ψ κ) * e2
  obtain ⟨c', hc'⟩ := hχu.exists_right_inv
  have hc0 : E0 χ * E0 c' = 1 := by rw [← map_mul, hc', map_one]
  have e4 : ψ χ = (Ea χ * E0 c') * χ := by linear_combination E0 c' * e3 - ψ χ * hc0
  have e5 : ∀ k : ℕ, ∃ l, ψ l = l ∧ E0 l = l ∧ iter ψ χ k = l * χ ^ k := by
    intro k
    induction k with
    | zero => exact ⟨1, map_one _, map_one _, by simp [iter_zero]⟩
    | succ k ih =>
      obtain ⟨l, a, b, c⟩ := ih
      refine ⟨l * (Ea χ * E0 c') ^ k, by simp only [map_mul, map_pow, a, h1, h2],
        by simp only [map_mul, map_pow, b, h3, h4], ?_⟩
      rw [iter_succ, c, map_mul, map_pow, a, e4]
      ring
  have e6 : iter ψ χ N = 1 := by
    have := iter_mul ψ χ U κ hχ N
    rw [hord, hper] at this
    exact mul_right_cancel₀ hκne this
  have hN0 : N ≠ 0 := by rintro rfl; simp at hN
  have e7 : χ = E0 χ := by
    obtain ⟨l, -, b, c⟩ := e5 N
    rw [e6] at c
    have c0 := congrArg E0 c
    rw [map_one, map_mul, map_pow, b] at c0
    have hl : l ≠ 0 := by rintro rfl; simp at c
    have hp : χ ^ N = E0 χ ^ N := mul_left_cancel₀ hl (c.symm.trans c0)
    have hg := (Commute.all χ (E0 χ)).geom_sum₂_mul N
    rw [hp, sub_self] at hg
    rcases mul_eq_zero.1 hg with hg | hg
    · exfalso
      have := congrArg E0 hg
      simp only [map_sum, map_mul, map_pow, h3, map_zero] at this
      rw [geom_sum₂_self] at this
      exact mul_ne_zero (Nat.cast_ne_zero.2 hN0) (pow_ne_zero _ (hχu.map E0).ne_zero) this
    · exact sub_eq_zero.1 hg
  have e8 : ψ χ = χ := by rw [e7, h1]
  have e9 : ∀ k, iter ψ χ k = χ ^ k := by
    intro k
    induction k with
    | zero => simp [iter_zero]
    | succ k ih => rw [iter_succ, ih, map_pow, e8, pow_succ']
  have e10 : χ * En κ = En U := by
    have := congrArg En hχ
    rwa [map_mul, map_mul, h7, hκ0, _root_.mul_one, e7, h5, ← e7] at this
  have e11 : χ ^ 2 = 1 := by
    have hne : En κ ≠ 0 := (hκ.map En).ne_zero
    rw [← e7] at e0
    apply mul_right_cancel₀ hne
    linear_combination χ * e10 + En U * e0 - (E0 U * En U) * hneg + En κ * hsym
  obtain ⟨r, rfl⟩ := hN
  have e12 : χ = 1 := by
    have := e9 (2 * r + 1)
    rw [e6, pow_succ, pow_mul, e11, one_pow, _root_.one_mul] at this
    exact this.symm
  rw [← hχ, e12, _root_.one_mul]
end GlobalTheory.PlaceInt.TrKappa
