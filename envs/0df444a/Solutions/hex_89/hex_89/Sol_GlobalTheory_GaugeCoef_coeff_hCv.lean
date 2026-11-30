-- Prove2me | solution 1 for GlobalTheory.GaugeCoef.coeff_hCv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:44:50.965864+00:00
-- url     : https://prove2.me/submissions/2203e876-c991-45a5-9b95-1d71936f9bd6

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_da.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_PderivCoeffOptionEquivLeft
import Definitions.hex_c1.hex_61.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IntSOfMulEqOne
import Definitions.hex_6e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsNotMemForallMem
import Definitions.hex_d4.hex_63.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmEmbeddingsIntegralAndDistinctModMaximal
import Definitions.hex_cb.hex_de.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralSmulCurveCoeffSeriesOfChartHOfLinearLog
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c2.hex_ac.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_prod
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_fa.hex_34.Thm_GlobalTheory_CurveJet_optionEquivLeft_inT
import Theorems.hex_45.hex_0d.Thm_GlobalTheory_FormalCalc_formalExp_zero
import Theorems.hex_5a.hex_9e.Thm_GlobalTheory_FormalCalc_formalLog_one
import Theorems.hex_0b.hex_94.Thm_GlobalTheory_PlaceProj_IsLim_range
import Theorems.hex_48.hex_09.Thm_GlobalTheory_RowLaw_AddCurve_pair_const
import Theorems.hex_a9.hex_54.Thm_ReciprocityTheory_PGsh_Up_MulStable_prod
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.FormalCalc.formalExp_zero
attribute [local simp] GlobalTheory.FormalCalc.formalLog_one
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt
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
open GlobalTheory GlobalTheory.GaugeCoef
open scoped BigOperators
open Classical MvPowerSeries Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.RowLaw.AddCurve GlobalTheory.CurveJet GlobalTheory.PlaceProj
variable {C : Type} [Field C]
variable {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ]
namespace GlobalTheory.GaugeCoef
theorem _root_.solution (X : RawChart C d I κ) {γ : κ → PowerSeries C} (hγ : ∀ i, PowerSeries.constantCoeff (γ i) = 0)
    (n : ℕ) : PowerSeries.coeff n (optionEquivLeft κ C (hCv X γ)) = hCoef X γ n := by
  ext μ
  let g : (κ →₀ ℕ) → (Fin 2 × κ →₀ ℕ) := fun ν =>
    ν.mapDomain (fun x : κ => ((0 : Fin 2), x)) + μ.mapDomain (fun x : κ => ((1 : Fin 2), x))
  have i0 : Function.Injective (fun x : κ => ((0 : Fin 2), x)) := fun _ _ h => (Prod.ext_iff.1 h).2
  have i1 : Function.Injective (fun x : κ => ((1 : Fin 2), x)) := fun _ _ h => (Prod.ext_iff.1 h).2
  have g0 : ∀ ν x, g ν (0, x) = ν x := fun ν x => by
    simp only [g, Finsupp.add_apply]
    rw [Finsupp.mapDomain_apply i0, Finsupp.mapDomain_notin_range _ _ (by simp), add_zero]
  have g1 : ∀ ν x, g ν (1, x) = μ x := fun ν x => by
    simp only [g, Finsupp.add_apply]
    rw [Finsupp.mapDomain_apply i1, Finsupp.mapDomain_notin_range _ _ (by simp), zero_add]
  have gi : Function.Injective g := fun ν ν' h => by
    ext x
    rw [← g0 ν, h, g0]
  have hP := pair_const (fun x => constantCoeff_inT κ (hγ x))
    (fun x => (constantCoeff_X _ : constantCoeff (MvPowerSeries.X (some x) : MvPowerSeries (Option κ) C) = 0))
  have term : ∀ e : Fin 2 × κ →₀ ℕ, coeff (μ.optionElim n) (e.prod fun p m =>
      (if p.1 = 0 then inT κ (γ p.2) else (MvPowerSeries.X (some p.2) : MvPowerSeries (Option κ) C)) ^ m) =
      if ∀ x, e (1, x) = μ x then PowerSeries.coeff n (∏ x, γ x ^ e (0, x)) else 0 := by
    intro e
    have hm : (∏ x, (MvPowerSeries.X x : MvPowerSeries κ C) ^ e (1, x)) =
        monomial (Finsupp.equivFunOnFinite.symm fun x => e (1, x)) 1 := by
      rw [monomial_one_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      rfl
    rw [← coeff_coeff_optionEquivLeft, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_prod_type,
      Fin.prod_univ_two]
    simp only [if_true, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, if_false, map_mul, map_prod, map_pow,
      optionEquivLeft_inT, optionEquivLeft_X_some]
    simp only [← map_pow, ← map_prod]
    rw [PowerSeries.coeff_mul_C, PowerSeries.coeff_map, hm, coeff_C_mul, coeff_monomial]
    by_cases h : ∀ x, e (1, x) = μ x
    · rw [if_pos h, if_pos (by ext x; exact (h x).symm), mul_one]
    · rw [if_neg h, if_neg (fun h' => h fun x => by rw [h']; rfl), mul_zero]
  rw [coeff_coeff_optionEquivLeft]
  unfold hCv hAt
  refine Eq.trans ?_ (coeff_subst (τ := Unit) (a := γ) (hasSubst_of_constantCoeff_zero hγ)
    (fun ν : κ →₀ ℕ => coeff (g ν) X.h) (Finsupp.single () n)).symm
  rw [coeff_subst (hasSubst_of_constantCoeff_zero hP), ← finsum_mem_univ, finsum_mem_inter_support_eq _ Set.univ (Set.range g), finsum_mem_range gi]
  · refine finsum_congr fun ν => ?_
    rw [term, if_pos (g1 ν), Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp only [g0]
    rfl
  · ext e
    simp only [Set.mem_inter_iff, Set.mem_univ, true_and, Function.mem_support, iff_and_self]
    intro he
    rw [term] at he
    have h : ∀ x, e (1, x) = μ x := by
      by_contra h
      rw [if_neg h, smul_zero] at he
      exact he rfl
    refine ⟨Finsupp.equivFunOnFinite.symm fun x => e (0, x), ?_⟩
    ext ⟨j, x⟩
    fin_cases j
    · exact g0 _ x
    · exact (g1 _ x).trans (h x).symm
end GlobalTheory.GaugeCoef
