-- Prove2me | solution 1 for GlobalTheory.OnePlace.Unr.biadditive_substLogarithmsIntoParameters_of_logExponent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:39:49.352945+00:00
-- url     : https://prove2.me/submissions/46a7daec-422d-4478-b91a-61b1e70e8fbb

import Mathlib
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
import Definitions.hex_18.hex_b7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FinalS
import Definitions.hex_49.hex_60.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionHypothesesOfLevelOne
import Definitions.hex_ff.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KurComplete
import Definitions.hex_47.hex_83.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Cobdry
import Definitions.hex_25.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualOm
import Definitions.hex_cb.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralWOfMulEqOne
import Definitions.hex_06.hex_28.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StandardSeriesBConditionsLargePrime
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegralOrbitSeries
import Definitions.hex_f8.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdjointSubstLogarithmsIntoParametersOfLogExponen
import Theorems.hex_c6.hex_f5.Thm_GlobalTheory_OnePlace_Unr_simeqW_map_iff
import Theorems.hex_01.hex_21.Thm_GlobalTheory_OnePlace_Unr_map_lg
import Theorems.hex_fd.hex_64.Thm_GlobalTheory_OnePlace_Unr_map_pair
import Theorems.hex_bb.hex_d0.Thm_GlobalTheory_OnePlace_Unr_subst_inPar
import Theorems.hex_7e.hex_16.Thm_GlobalTheory_OnePlace_Unr_divAB_inPar
import Theorems.hex_05.hex_cd.Thm_GlobalTheory_OnePlace_Unr_simeq_zero
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_82.hex_7f.Thm_Formalism_G_LogP_hs2
import Theorems.hex_76.hex_13.Thm_Formalism_G_LogP_hs3
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_4a.hex_76.Thm_Formalism_InvariantFactorPaths_G7_CoboundarySeries_subst_single_var
import Theorems.hex_6e.hex_2e.Thm_Formalism_InvariantFactorPaths_G7_FormalGroupLaws_subst_single_var
import Theorems.hex_2f.hex_87.Thm_Formalism_InvariantFactorPaths_G7_FrobeniusSubstitution_map_pair
import Theorems.hex_ab.hex_f6.Thm_Formalism_InvariantFactorPaths_G7_FrobeniusSubstitution_subst_single_var
import Theorems.hex_13.hex_72.Thm_Formalism_InvariantFactorPaths_G7_GramFrameCompositionLinFacts_hs2
import Theorems.hex_5b.hex_4c.Thm_Formalism_InvariantFactorPaths_G7_GramFrameCompositionLinFacts_hs3
import Theorems.hex_03.hex_82.Thm_Formalism_InvariantFactorPaths_G7_GramFrameCompositionLinFacts_subst_swap2
import Theorems.hex_cf.hex_53.Thm_Formalism_InvariantFactorPaths_G7_LogarithmEquivalence_simeqRules
import Theorems.hex_ac.hex_57.Thm_Formalism_InvariantFactorPaths_G7_Top_simeqRules
import Theorems.hex_e4.hex_2d.Thm_Formalism_L2_Th1_D_Pair_cc_lgF
import Theorems.hex_f1.hex_ce.Thm_Formalism_L2_Th1_D_Pair_constantCoeff_inVar_eq_zero
import Theorems.hex_88.hex_50.Thm_Formalism_L2_Th1_D_Pair_hs2
import Theorems.hex_b6.hex_bb.Thm_Formalism_L2_Th1_D_Pair_hs3
import Theorems.hex_70.hex_dd.Thm_Formalism_L2_Th1_D_Pair_log_law
import Theorems.hex_88.hex_12.Thm_Formalism_L2_Th1_D_Pair_subst2_comp
import Theorems.hex_bb.hex_94.Thm_Formalism_L2_Th1_D_Pair_subst_single_var
import Theorems.hex_69.hex_f8.Thm_Formalism_L2_Th1_D_Pair_subst_swap2
import Theorems.hex_3d.hex_97.Thm_Formalism_L2_Th1_D_TorusDerivation_subst_single_var
import Theorems.hex_10.hex_1c.Thm_Formalism_MainNotions_J_hs2
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_49.hex_a5.Thm_GlobalTheory_CompareInert_mem_Wp_of_kur
import Theorems.hex_fe.hex_91.Thm_GlobalTheory_CompareInert_norm_l_lt
import Theorems.hex_68.hex_4b.Thm_GlobalTheory_UnitModel_coeff_fstP
import Theorems.hex_11.hex_14.Thm_GlobalTheory_UnitModel_coeff_sndP
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
import Theorems.hex_41.hex_fe.Thm_P2M_Formalism_L2_Th1_D_KernelCokernelKilling_integral_X__2606e57c7606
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
attribute [local simp] GlobalTheory.UnitModel.coeff_fstP
attribute [local simp] GlobalTheory.UnitModel.coeff_sndP
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta GlobalTheory.ThStr GlobalTheory.ThBe0 MvPowerSeries
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D Formalism.L2.Th1.D.Pair
open Formalism.DworkPowerSeriesWeights (Integral mvExp)
open Formalism.InvariantFactorPaths.G7 (lgF at1 DivAB d1 swap2 in3 UnrOK IsLawOfLog)
open GlobalTheory.CompareInert (mem_Wp_of_kur Wp_subset_Kur exists_pow_norm_le norm_l_lt)
open GlobalTheory GlobalTheory.OnePlace GlobalTheory.OnePlace.Unr
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.OnePlace.Unr
theorem _root_.solution {σ : ℂ_[l] →+* ℂ_[l]} {b : MvPowerSeries (Fin 2) (MaximalUnramifiedExtension l)} (hb : IsBe0 σ (map (MaximalUnramifiedExtension l).subtype b))
    {F : MvPowerSeries (Fin 2) (MaximalUnramifiedExtension l)} (hF : IsLawOfLog l F) : F1 F (inPar l b) := by
  have hl : 2 ≤ l := (Fact.out : l.Prime).two_le
  have hL : ∀ i : Fin 3, constantCoeff (at1 i (lgF (MaximalUnramifiedExtension l) l)) = 0 := fun i => constantCoeff_inVar_eq_zero _ (cc_lgF hl)
  have hL2 : ∀ i j : Fin 3, constantCoeff (at1 i (lgF (MaximalUnramifiedExtension l) l) + at1 j (lgF (MaximalUnramifiedExtension l) l)) = 0 := fun i j => by
    rw [map_add, hL, hL, add_zero]
  have hin : constantCoeff (in3 F) = 0 := by
    unfold in3
    exact constantCoeff_subst_eq_zero (hs2 (by simp) (by simp))
      (by intro i; fin_cases i <;> simp) hF.1
  have hlaw : PowerSeries.subst (in3 F) (lgF (MaximalUnramifiedExtension l) l) = at1 0 (lgF (MaximalUnramifiedExtension l) l) + at1 1 (lgF (MaximalUnramifiedExtension l) l) :=
    log_law hF.1 hF.2.2 (constantCoeff_X _) (constantCoeff_X _)
  refine ⟨divAB_inPar hl fun n hn => ?_, ?_, ?_⟩
  · by_contra h
    have := hb.axes n (by rw [coeff_map]; exact (map_ne_zero _).2 h)
    tauto
  · unfold d1
    rw [subst_inPar hl b hin (constantCoeff_X _), subst_inPar hl b (constantCoeff_X _) (constantCoeff_X _),
      subst_inPar hl b (constantCoeff_X _) (constantCoeff_X _), hlaw]
    refine simeq_zero ((simeqW_map_iff _ _).1 ?_)
    have h := hb.add₁
    rw [← map_lg, ← map_lg, ← map_lg, ← map_add, ← map_pair b (hL2 _ _) (hL _), ← map_pair b (hL _) (hL _),
      ← map_pair b (hL _) (hL _), ← map_add] at h
    exact h
  · unfold d1
    rw [subst_swap2 hin (constantCoeff_X _), subst_swap2 (constantCoeff_X _) (constantCoeff_X _),
      subst_swap2 (constantCoeff_X _) (constantCoeff_X _),
      subst_inPar hl b (constantCoeff_X _) hin, subst_inPar hl b (constantCoeff_X _) (constantCoeff_X _),
      subst_inPar hl b (constantCoeff_X _) (constantCoeff_X _), hlaw]
    refine simeq_zero ?_
    have h := hb.add₂
    rw [← map_lg, ← map_lg, ← map_lg, ← map_add, ← map_pair b (hL _) (hL2 _ _), ← map_pair b (hL _) (hL _),
      ← map_pair b (hL _) (hL _), ← map_add, simeqW_map_iff] at h
    have hs : HasSubst ![(X 2 : MvPowerSeries (Fin 3) (MaximalUnramifiedExtension l)), X 0, X 1] :=
      hs3 (constantCoeff_X _) (constantCoeff_X _) (constantCoeff_X _)
    have h' := (Formalism.InvariantFactorPaths.G7.Top.simeqRules (MaximalUnramifiedExtension l) (Fin 3)).2.2.2.2 (Fin 3) _ _
      ![(X 2 : MvPowerSeries (Fin 3) (MaximalUnramifiedExtension l)), X 0, X 1]
      (by intro i; fin_cases i <;> exact constantCoeff_X _)
      (by intro i; fin_cases i <;> exact KernelCokernelKilling.integral_X' _) h
    rw [subst_add hs, subst2_comp hs (hL _) (hL2 _ _), subst2_comp hs (hL _) (hL _), subst2_comp hs (hL _) (hL _),
      subst_add hs, subst_single_var hs, subst_single_var hs, subst_single_var hs] at h'
    exact h'
end GlobalTheory.OnePlace.Unr
