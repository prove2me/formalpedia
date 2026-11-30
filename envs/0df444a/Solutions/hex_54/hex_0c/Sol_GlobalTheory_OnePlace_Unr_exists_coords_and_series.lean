-- Prove2me | solution 1 for GlobalTheory.OnePlace.Unr.exists_coords_and_series
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:18:43.043343+00:00
-- url     : https://prove2.me/submissions/e4a35656-5774-41be-a7e2-7175543b5f29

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
import Theorems.hex_6a.hex_45.Thm_GlobalTheory_OnePlace_Unr_kur_of_inWf
import Theorems.hex_f5.hex_57.Thm_GlobalTheory_OnePlace_Unr_exists_restrict
import Theorems.hex_27.hex_f4.Thm_GlobalTheory_OnePlace_Unr_integralW_map_iff
import Theorems.hex_c6.hex_f5.Thm_GlobalTheory_OnePlace_Unr_simeqW_map_iff
import Theorems.hex_01.hex_21.Thm_GlobalTheory_OnePlace_Unr_map_lg
import Theorems.hex_06.hex_e7.Thm_GlobalTheory_OnePlace_Unr_letLog_eq
import Theorems.hex_fd.hex_64.Thm_GlobalTheory_OnePlace_Unr_map_pair
import Theorems.hex_bb.hex_d0.Thm_GlobalTheory_OnePlace_Unr_subst_inPar
import Theorems.hex_9f.hex_3c.Thm_GlobalTheory_OnePlace_Unr_biadditive_substLogarithmsIntoParameters_of_logExponent
import Theorems.hex_39.hex_ea.Thm_GlobalTheory_OnePlace_Unr_adjoint_substLogarithmsIntoParameters_of_logExponent
import Theorems.hex_aa.hex_78.Thm_GlobalTheory_OnePlace_Unr_sum_even
import Theorems.hex_e8.hex_d4.Thm_GlobalTheory_OnePlace_Unr_map_iterate
import Theorems.hex_d2.hex_2b.Thm_Formalism_DworkPowerSeriesWeights_Transfer_cc_of_noLow
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_d8.hex_4a.Thm_Formalism_FrobeniusOrbits_Cond_fix
import Theorems.hex_40.hex_af.Thm_Formalism_FrobeniusOrbits_Galois_exists_restrict
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_4a.hex_76.Thm_Formalism_InvariantFactorPaths_G7_CoboundarySeries_subst_single_var
import Theorems.hex_6e.hex_2e.Thm_Formalism_InvariantFactorPaths_G7_FormalGroupLaws_subst_single_var
import Theorems.hex_2f.hex_87.Thm_Formalism_InvariantFactorPaths_G7_FrobeniusSubstitution_map_pair
import Theorems.hex_ab.hex_f6.Thm_Formalism_InvariantFactorPaths_G7_FrobeniusSubstitution_subst_single_var
import Theorems.hex_cf.hex_53.Thm_Formalism_InvariantFactorPaths_G7_LogarithmEquivalence_simeqRules
import Theorems.hex_56.hex_74.Thm_Formalism_InvariantFactorPaths_G7_Top_lawExists
import Theorems.hex_ac.hex_57.Thm_Formalism_InvariantFactorPaths_G7_Top_simeqRules
import Theorems.hex_a4.hex_1d.Thm_Formalism_L2_Th1_D_InverseCommuting_sum_even
import Theorems.hex_e4.hex_2d.Thm_Formalism_L2_Th1_D_Pair_cc_lgF
import Theorems.hex_51.hex_58.Thm_Formalism_L2_Th1_D_Pair_cc_ps
import Theorems.hex_88.hex_12.Thm_Formalism_L2_Th1_D_Pair_subst2_comp
import Theorems.hex_bb.hex_94.Thm_Formalism_L2_Th1_D_Pair_subst_single_var
import Theorems.hex_a4.hex_c9.Thm_Formalism_L2_Th1_D_Pair_subst_sum
import Theorems.hex_3d.hex_97.Thm_Formalism_L2_Th1_D_TorusDerivation_subst_single_var
import Theorems.hex_af.hex_6b.Thm_Formalism_L2_Th1_D_TorusDerivation_subst_sum
import Theorems.hex_5c.hex_d3.Thm_Formalism_L2_Th1_D_TranslateJetMomentLawAnyIdempotentLevel_cc_zXY
import Theorems.hex_de.hex_15.Thm_Formalism_L2_Th1_D_TranslateJetMomentLawAnyIdempotentLevel_letLog_eq
import Theorems.hex_bc.hex_d4.Thm_Formalism_L2_Th1_D_b0
import Theorems.hex_8c.hex_c4.Thm_Formalism_L2_Th1_D_bMinus1
import Theorems.hex_cd.hex_6e.Thm_Formalism_L2_Th1_D_biextension_hypotheses_of_level_one
import Theorems.hex_0e.hex_6e.Thm_Formalism_L2_Th1_D_kurRoots
import Theorems.hex_f1.hex_fa.Thm_Formalism_L2_Th1_D_meanSimeq
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_49.hex_a5.Thm_GlobalTheory_CompareInert_mem_Wp_of_kur
import Theorems.hex_fe.hex_91.Thm_GlobalTheory_CompareInert_norm_l_lt
import Theorems.hex_f3.hex_12.Thm_GlobalTheory_KerStd_CofactorConverse_map_letLog
import Theorems.hex_0d.hex_8f.Thm_GlobalTheory_KerStd_bHyps_of_beStd
import Theorems.hex_68.hex_4b.Thm_GlobalTheory_UnitModel_coeff_fstP
import Theorems.hex_11.hex_14.Thm_GlobalTheory_UnitModel_coeff_sndP
import Theorems.hex_e6.hex_f1.Thm_GlobalTheory_UnitModel_norm_le_one_of_mem_Wp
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
theorem _root_.solution (h5 : 5 ≤ l) {σ : ℂ_[l] →+* ℂ_[l]} (hσ : IsFrob σ) {b0 : MvPowerSeries (Fin 2) ℂ_[l]}
    (hb : IsBe0 σ b0) (d : ℕ) [NeZero d] (hd : Even d) (om om' : Fin (d / 2) → ℂ_[l]) (hD : DualOm σ d om om') :
    ∃ (bv : MvPowerSeries (ZMod d) ℂ_[l]) (t : ZMod d → MvPowerSeries (Fin (d / 2) ⊕ Fin (d / 2)) ℂ_[l])
      (x : Fin (d / 2) ⊕ Fin (d / 2) → MvPowerSeries (ZMod d) ℂ_[l]),
      (Formalism.MainNotions.product_zeroth_first_parts.B1 l d bv ∧ Formalism.MainNotions.product_zeroth_first_parts.B2 l d bv ∧ Formalism.MainNotions.product_zeroth_first_parts.B3 l d bv ∧ Formalism.MainNotions.product_zeroth_first_parts.B4 l d bv) ∧ constantCoeff bv = 0 ∧
      SimeqW (subst (fun s : ZMod d => zOm σ om om' s) bv)
        (∑ r : Fin (d / 2), at2 b0 (lg (Sum.inl r)) (lg (Sum.inr r))) ∧
      (∀ s, constantCoeff (t s) = 0) ∧ (∀ r, IntegralW (x r) ∧ constantCoeff (x r) = 0) ∧
      (∀ s, subst t (laS l d s) = zOm σ om om' s) ∧ ∀ s, subst x (t s) = X s := by
  have hl : 2 ≤ l := by omega
  have h2 : 2 ≤ d := by
    have := NeZero.ne d
    obtain ⟨m, rfl⟩ := hd
    omega
  obtain ⟨τ, hτ, hU⟩ := exists_restrict h5 hσ
  obtain ⟨b, rfl⟩ : ∃ b : MvPowerSeries (Fin 2) (MaximalUnramifiedExtension l), map (MaximalUnramifiedExtension l).subtype b = b0 :=
    ⟨fun n => ⟨coeff n b0, kur_of_inWf (hb.coef n)⟩, by ext n; rfl⟩
  obtain ⟨o, rfl⟩ : ∃ o : Fin (d / 2) → MaximalUnramifiedExtension l, (fun r => (MaximalUnramifiedExtension l).subtype (o r)) = om :=
    ⟨fun r => ⟨om r, Wp_subset_Kur (hD.mem r).1⟩, rfl⟩
  obtain ⟨o', rfl⟩ : ∃ o : Fin (d / 2) → MaximalUnramifiedExtension l, (fun r => (MaximalUnramifiedExtension l).subtype (o r)) = om' :=
    ⟨fun r => ⟨om' r, Wp_subset_Kur (hD.mem r).2⟩, rfl⟩
  have hinj := (MaximalUnramifiedExtension l).subtype.injective
  have hOw : OwOK d τ o o' :=
    ⟨fun r => ⟨GlobalTheory.UnitModel.norm_le_one_of_mem_Wp (hD.mem r).1, GlobalTheory.UnitModel.norm_le_one_of_mem_Wp (hD.mem r).2⟩,
      fun r => ⟨hinj (by rw [map_iterate hτ]; exact (hD.fix r).1), hinj (by rw [map_iterate hτ]; exact (hD.fix r).2)⟩⟩
  have hTr : TrDual d τ o o' := by
    refine ⟨hD.card, fun r r' => hinj ?_⟩
    rw [sum_even d hd (fun n => τ^[n] (o r * o' r')), map_sum]
    simp only [map_iterate hτ, map_mul (MaximalUnramifiedExtension l).subtype]
    rw [hD.dual r r']
    split_ifs <;> simp
  obtain ⟨F, hF⟩ := (Formalism.InvariantFactorPaths.G7.Top.lawExists (MaximalUnramifiedExtension l) l hU.1 hU.2.2.1).1
  obtain ⟨ζ, hζ⟩ := kurRoots l (l ^ d - 1) (by have := Nat.one_lt_pow (NeZero.ne d) (show 1 < l by omega); omega) (by
    intro h
    have h1 : l ∣ l ^ d := dvd_pow_self l (NeZero.ne d)
    have h3 := (Nat.dvd_sub h1 h)
    rw [Nat.sub_sub_self (Nat.one_le_pow _ _ (by omega))] at h3
    have := Nat.le_of_dvd one_pos h3
    omega)
  have hF1 := biadditive_substLogarithmsIntoParameters_of_logExponent hb hF
  have hF2 := adjoint_substLogarithmsIntoParameters_of_logExponent hτ hb
  obtain ⟨T, Xi, hT, hXi, hlog, -, hinv, -, -⟩ := bMinus1 (MaximalUnramifiedExtension l) l d τ hU h2 hd _ o o' hOw hTr
  have hS := (meanSimeq (MaximalUnramifiedExtension l) l d τ hU h2 hd F hF _ hF1 hF2 _ o o' hOw hTr ζ hζ).2
  have hc := Formalism.DworkPowerSeriesWeights.Transfer.cc_of_noLow (biextension_hypotheses_of_level_one (MaximalUnramifiedExtension l) l d τ hU h2 hd F hF _ hF1 _ o o' hOw ζ hζ).2.2.1
  obtain ⟨R, hR⟩ : ∃ R : Bool × Fin (d / 2) → MvPowerSeries (Fin (d / 2) ⊕ Fin (d / 2)) (MaximalUnramifiedExtension l),
      R = fun y => X (toSum _ y) := ⟨_, rfl⟩
  have hR0 : ∀ y, constantCoeff (R y) = 0 := fun y => by rw [hR]; exact constantCoeff_X _
  have hRs : HasSubst R := hasSubst_of_constantCoeff_zero hR0
  have hTs : HasSubst T := hasSubst_of_constantCoeff_zero fun s => (hT s).1
  have hRT0 : ∀ s, constantCoeff (subst R (T s)) = 0 := fun s => constantCoeff_subst_eq_zero hRs hR0 (hT s).1
  have hRT : HasSubst fun s => subst R (T s) := hasSubst_of_constantCoeff_zero hRT0
  have hz0 := TranslateJetMomentLawAnyIdempotentLevel.cc_zXY (d := d) hl τ o o'
  have hzs : HasSubst (zXY (d := d) l τ o o') := hasSubst_of_constantCoeff_zero hz0
  have hRz : HasSubst fun s : ZMod d => subst R (zXY l τ o o' s) :=
    hasSubst_of_constantCoeff_zero fun s => constantCoeff_subst_eq_zero hRs hR0 (hz0 s)
  have hRat : ∀ y, subst R (at1 y (lgF (MaximalUnramifiedExtension l) l)) = at1 (toSum _ y) (lgF (MaximalUnramifiedExtension l) l) := fun y => by
    rw [subst_single_var hRs, hR]
    rfl
  have hz : ∀ s : ZMod d, map (MaximalUnramifiedExtension l).subtype (subst R (zXY l τ o o' s)) =
      zOm σ (fun r => (MaximalUnramifiedExtension l).subtype (o r)) (fun r => (MaximalUnramifiedExtension l).subtype (o' r)) s := fun s => by
    unfold zXY zOm
    by_cases hs : s.val % 2 = 0
    · rw [if_pos hs, if_pos (Nat.even_iff.2 hs), subst_sum hRs, map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [subst_mul hRs, subst_C, hRat, map_mul, map_C, map_lg, map_iterate hτ]
      rfl
    · rw [if_neg hs, if_neg (fun h => hs (Nat.even_iff.1 h)), subst_sum hRs, map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [subst_mul hRs, subst_C, hRat, map_mul, map_C, map_lg, map_iterate hτ]
      rfl
  have hXs : HasSubst fun r => Xi ((toSum (Fin (d / 2))).symm r) := hasSubst_of_constantCoeff_zero fun r => (hXi _).1
  refine ⟨GlobalTheory.KerStd.beOf l d τ (inPar l b) o o' ζ, fun s => map (MaximalUnramifiedExtension l).subtype (subst R (T s)),
    fun r => map (MaximalUnramifiedExtension l).subtype (Xi ((toSum _).symm r)),
    GlobalTheory.KerStd.bHyps_of_beStd l d _ h5 h2 hd ⟨τ, F, _, o, o', ζ, ⟨hU, hF, hF1, hF2, hOw, hTr, hζ⟩, rfl⟩,
    ?_, ?_, fun s => ?_, fun r => ⟨(integralW_map_iff _).2 (hXi _).2, ?_⟩, fun s => ?_, fun s => ?_⟩
  · unfold GlobalTheory.KerStd.beOf
    rw [constantCoeff_map, hc, map_zero]
  · have h := (simeqW_map_iff _ _).2 ((Formalism.InvariantFactorPaths.G7.Top.simeqRules (MaximalUnramifiedExtension l) (Bool × Fin (d / 2))).2.2.2.2 _ _ _ R hR0
      (fun y => by rw [hR]; exact KernelCokernelKilling.integral_X' _) hS)
    rw [subst_comp_subst_apply hzs hRs, map_subst hRz] at h
    simp only [hz] at h
    convert h using 1
    · rfl
    unfold beXY
    rw [subst_sum hRs, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [subst2_comp hRs (constantCoeff_X _) (constantCoeff_X _), subst_X hRs, subst_X hRs, subst_inPar hl b (hR0 _) (hR0 _),
      map_pair b (cc_ps (hR0 _) (cc_lgF hl)) (cc_ps (hR0 _) (cc_lgF hl)), ← map_lg, ← map_lg, hR]
    rfl
  · rw [constantCoeff_map, hRT0, map_zero]
  · rw [constantCoeff_map, (hXi _).1, map_zero]
  · rw [← letLog_eq, ← GlobalTheory.KerStd.CofactorConverse.map_letLog l (MaximalUnramifiedExtension l).subtype, ← map_subst hRT,
      ← subst_comp_subst_apply hTs hRs, hlog, hz]
  · rw [← map_subst hXs, subst_comp_subst_apply hRs hXs]
    have e : (fun y => subst (fun r => Xi ((toSum (Fin (d / 2))).symm r)) (R y)) = Xi := by
      funext y
      rw [hR]
      show subst _ (X _) = _
      rw [subst_X hXs, Equiv.symm_apply_apply]
    rw [e, hinv, map_X]
end GlobalTheory.OnePlace.Unr
