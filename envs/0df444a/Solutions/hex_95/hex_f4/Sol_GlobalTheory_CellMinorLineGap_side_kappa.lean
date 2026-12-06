-- Prove2me | solution 1 for GlobalTheory.CellMinorLineGap.side_kappa
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:20:47.439482+00:00
-- url     : https://prove2.me/submissions/d5577125-dc9a-4fa8-8c20-13505861ead5

import Mathlib
import Definitions.hex_84.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UniqGapOfUniq
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_97.hex_af.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DegVand
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_68.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FirstNormAddSubsetIndicatorLe
import Definitions.hex_d5.hex_88.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_TensorMomentEstimateStatement
import Definitions.hex_b0.hex_4a.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_FamilySetupBesselGrowthStatement
import Definitions.hex_a8.hex_74.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_HaarEqSmul
import Definitions.hex_f6.hex_b1.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_PieriTensorDecompositionStatement
import Definitions.hex_fc.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeEqSmulNormalisedAmplitudeLargeGapStatement
import Definitions.hex_80.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalizedBesselMapsAnyScalePieriConstants
import Definitions.hex_0f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudePieriRelevantCellLargeGapStatement
import Definitions.hex_a6.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DatumDegreeEqMulFormalDegreeGap
import Definitions.hex_76.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsGoodLocalDatumOfNonzeroPeriodsGapStatement
import Definitions.hex_fa.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeLocalDataMomentPieriHypothesesStatement
import Definitions.hex_e8.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselExteriorPowerConstantBoundLargeGapStatement
import Definitions.hex_16.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FamiliesHaveLargeGapOfNumericalHypothesesStatement
import Definitions.hex_e7.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OpenCellAmplitudeNormEqConstDivDegreeLargeGapStatement
import Definitions.hex_3d.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TrivialWedgeDecompositionDiscreteSeriesLargeGapsStatement
import Definitions.hex_d9.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeadingMinorLineUnitAmplitudesLargeGaps
import Theorems.hex_a9.hex_1b.Thm_Formalism_FourierDecayAlt_P_DDSmoothness_smooth_smul
import Theorems.hex_d8.hex_dc.Thm_GlobalTheory_BesselMove_sig_sm
import Theorems.hex_7a.hex_37.Thm_GlobalTheory_CellMinorLine_firstNorm_add_subsetIndicator_le
import Theorems.hex_05.hex_11.Thm_GlobalTheory_CellMinorLine_kappa_move
import Theorems.hex_a5.hex_51.Thm_GlobalTheory_CellMinorLine_kappa_zero
import Theorems.hex_10.hex_d0.Thm_GlobalTheory_CellMinorLine_mass_move
import Theorems.hex_9b.hex_67.Thm_GlobalTheory_CellMinorLine_urep_of_isDS
import Theorems.hex_4d.hex_48.Thm_GlobalTheory_CellMinorLineGap_dg_eq
import Theorems.hex_5c.hex_ac.Thm_GlobalTheory_CellMinorLineGap_setupG_of
import Theorems.hex_82.hex_09.Thm_GlobalTheory_NumFam_num_fam
import Theorems.hex_3a.hex_41.Thm_GlobalTheory_T_besselExteriorPower_constant_bound_largeGap
import Theorems.hex_2a.hex_1f.Thm_GlobalTheory_T_flagWedge_fixed_and_length_eq_prod_distances
import Theorems.hex_63.hex_09.Thm_GlobalTheory_WedgeFRep_isFRep_cmp
import Theorems.hex_b5.hex_ba.Thm_GlobalTheory_quotMeas_ae_mem_and_measurable
import Theorems.hex_30.hex_65.Thm_GlobalTheory_rep_basic_of_isDS
import Theorems.hex_e2.hex_e8.Thm_Gp91_GlobalTheory_BesselDegree_schur_fdeg
import Theorems.hex_9f.hex_03.Thm_Gp91_GlobalTheory_T_bessel_functional_l2_bound_and_isometry
import Theorems.hex_af.hex_e4.Thm_Gp91_GlobalTheory_T_bessel_tensor_projection_scalar_and_adjoint
import Theorems.hex_c7.hex_96.Thm_PI_UnitaryGroupMassFormula_CapelliEig_unitary_Hecke_group
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open BranchingSupport GlobalTheory.CellAmp Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
namespace GlobalTheory.BesselMove
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
end GlobalTheory.BesselMove
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport GlobalTheory.CellAmp GlobalTheory.Amp Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.CellMinorLineGap
open GlobalTheory.CellMinorLine GlobalTheory.BesselMove
variable {k r q0 : ℕ}
variable {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp] [FiniteDimensional ℂ Wp]
  {z : Fin (2 * r + k + 1) → ℂ} {π : MM k r → (Wp →L[ℂ] Wp)} {μW μN μG νq : Measure (Mt k r)} {t : MM k r}
theorem solution (hH : GlobalTheory.GapIn.Hyp) (ht : t ∈ GG k r) {lam u u' b bv ga h F F' l₁ m₁ dg dg'}
    {μN' : Measure (Mt k r)}
    (hS : Setup (k := k) (r := r) lam u b bv ga h q0 z π μW μN' μG
      (νq.map fun x => fun i j => (t⁻¹ * Matrix.of x) i j) F l₁ dg)
    (hS' : Setup (k := k) (r := r) lam u' b bv ga h q0 z π μW μN' μG
      (νq.map fun x => fun i j => (t⁻¹ * Matrix.of x) i j) F' m₁ dg')
    {l : ℕ} (hl : l ≤ r + 1) (hFF : l = 0 ∨ (F' = F ∧ HEq m₁ l₁ ∧ dg' = dg)) {ν} (hν : n1 ν + (r + 1) * (r + 2) ≤ q0)
    {io pr ep} (hT : TensH (cmp l) (cmp l (Hpk k r)) (F ν) (fun I : Sub (2 * r + k + 1) l => F' (ν + eZ I.1)) io pr ep)
    {S : ℂ} (hω : cmp l t⁻¹ *ᵥ (wedge fun a : Fin l => fvec k r z (Fin.castLE hl a)) =
      S • wedge fun a : Fin l => fvec k r z (Fin.castLE hl a))
    (hnz : ∃ v, (F ν).KFin v ∧ l₁ ν ((F ν).σ t⁻¹ v) ≠ 0) (I : Sub (2 * r + k + 1) l) :
    ∃ κ₀ : ℂ, (∀ v ∈ (F ν).sm, m₁ (ν + eZ I.1) ((F' (ν + eZ I.1)).σ t⁻¹
        (∑ c, pr I c (tm (F ν) (wedge fun a : Fin l => fvec k r z (Fin.castLE hl a)) v c))) =
          κ₀ • l₁ ν ((F ν).σ t⁻¹ v)) ∧
      ‖κ₀‖ ^ 2 * dg ν / dg' (ν + eZ I.1) ≤ ‖S‖ ^ 2 * Hsq r (Tz k r z) b ^ l ∧
      (κ₀ ≠ 0 → ∀ v ∈ (F' (ν + eZ I.1)).sm,
        l2SG νq (fun g => m₁ (ν + eZ I.1) ((F' (ν + eZ I.1)).σ t⁻¹ ((F' (ν + eZ I.1)).σ g v))) =
          ENNReal.ofReal (‖v‖ ^ 2 / dg' (ν + eZ I.1))) := by
  have hSG := setupG_of hS
  have hSG' := setupG_of hS'
  have hν0 : n1 ν ≤ q0 := by omega
  have hνl : n1 ν + l ≤ q0 := by nlinarith
  have hR := hS.2.1 ν hν0
  have hRG := hSG.2.1 ν hν0
  have hRIG := fun J : Sub (2 * r + k + 1) l => hSG'.2.1 _ (firstNorm_add_subsetIndicator_le hνl J)
  have hRI := fun J : Sub (2 * r + k + 1) l => hS'.2.1 _ (firstNorm_add_subsetIndicator_le hνl J)
  have hU := urep_of_isDS hR
  have hb := GlobalTheory.rep_basic_of_isDS hH.1.1.2.2.1 k r _ _ _ hR
  have hnz' : NzOn (F ν) (l₁ ν) := by
    obtain ⟨v, hv, hv0⟩ := hnz
    exact ⟨_, sig_sm hU (inv_mem ht) (hb.2.2.2.2.1 v (hb.2.2.2.2.2.2.1 v hv)), hv0⟩
  obtain ⟨⟨κ₁, hκ⟩, hdual⟩ := Gp91.GlobalTheory.T.bessel_tensor_projection_scalar_and_adjoint hH.1 k r _ _ _ _ l _ _ io pr ep _ _ _ Wp z π u μW μN' μG _ _
    (l₁ ν) hRG hRIG (GlobalTheory.WedgeFRep.isFRep_cmp k r l) hT hS.2.2.1 (GlobalTheory.T.flagWedge_fixed_and_length_eq_prod_distances k r l hl z hS.2.2.1.1).1
    (hS.2.2.2 ν hν0).1 hnz' I (m₁ _) (hS'.2.2.2 _ (firstNorm_add_subsetIndicator_le hνl I)).1
  have hnI : κ₁ ≠ 0 → NzOn (F' (ν + eZ I.1)) (m₁ (ν + eZ I.1)) := by
    intro h0
    obtain ⟨v, hv, hv0⟩ := hnz'
    refine ⟨_, ?_, by rw [hκ v hv]; exact smul_ne_zero h0 hv0⟩
    exact Submodule.sum_mem (F' (ν + eZ I.1)).smSub fun c _ =>
      (hT.raw.pr_sm I c).mem _ (Formalism.FourierDecayAlt.P.DDSmoothness.smooth_smul _ hv)
  have hH1 : 0 ≤ Hsq r (Tz k r z) b ^ l := by
    have := (GlobalTheory.NumFam.num_fam k r _ _ _ _ _ _ _ hS.1).1
    have hb0 : 0 ≤ b := by linarith [this.1, this.2.1]
    unfold Hsq
    positivity
  refine ⟨S * κ₁, kappa_move hT.raw hU (inv_mem ht) hω (hS.2.2.2 ν hν0).1.1.2.1 I hκ, ?_, fun h0 v hv => ?_⟩
  · rw [norm_mul, mul_pow, mul_assoc, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    by_cases h0 : κ₁ = 0
    · simpa [h0] using hH1
    rcases hFF with rfl | ⟨rfl, h2, rfl⟩
    · obtain ⟨c, -, hc⟩ := Gp91.GlobalTheory.BesselDegree.schur_fdeg hH.1 k r (PI.BesselPeriodGGP.eps48 k r) μG
        hS.2.2.1.2.2.2.2.2.2.1
      have e : ν + eZ I.1 = ν := by
        rw [Finset.card_eq_zero.1 I.2]; funext a; simp [eZ]
      have e2 : dg' (ν + eZ I.1) = dg ν := by
        rw [e, dg_eq hSG (fun mu R h => (hc mu R h).1) hν0, dg_eq hSG' (fun mu R h => (hc mu R h).1) hν0]
      rw [e2, mul_div_assoc, div_self (hS.2.2.2 ν hν0).2.1.ne', mul_one, pow_zero]
      exact kappa_zero hT _ I hκ (hdual κ₁ hκ) (hnI h0)
    · obtain rfl := eq_of_heq h2
      exact GlobalTheory.T.besselExteriorPower_constant_bound_largeGap hH k r Wp lam u b bv ga h q0 z π μW μN' μG _ _ _ _ hS l hl ν hν io pr ep hT hnz' I κ₁
        (hnI h0) hκ
  · exact mass_move (urep_of_isDS (hRI I)) ht (hS'.2.2.2 _ (firstNorm_add_subsetIndicator_le hνl I)).2.1
      (GlobalTheory.quotMeas_ae_mem_and_measurable hH.1.1.2.2.1 k r _ _ _ Wp z π u μW μN' μG _ hR hS.2.2.1).1
      (((Gp91.GlobalTheory.T.bessel_functional_l2_bound_and_isometry hH.1 k r Wp lam u' b bv ga h q0 z π μW μN' μG _ F' m₁ dg' hSG' _ (firstNorm_add_subsetIndicator_le hνl I)).2
        (hnI (right_ne_zero_of_mul h0))).2 v hv)
