-- Prove2me | solution 1 for GlobalTheory.ConstTermZero.constant_term_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:10:34.579151+00:00
-- url     : https://prove2.me/submissions/d7a6bc16-4dae-4513-9e8a-c903dce00491

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_5b.hex_55.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_HermitianFormUnitaryOneOne
import Definitions.hex_f2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPosOfIsUnit
import Definitions.hex_5c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMeasurableCutoffFibreIntegralOneSubgroupStatement
import Definitions.hex_1c.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FixedVectorDifferentiableStatement
import Definitions.hex_8e.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneParameterConjugationBoundStatement
import Definitions.hex_96.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TorusModulusUnipotentRadicalUnitaryGroupStatement
import Definitions.hex_19.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryRepMatrixCoefficientBoundStatement
import Definitions.hex_19.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoeffEqZeroOfLipschitzUnitaryFlowDecayStatement
import Definitions.hex_cc.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicSplitTorusIwasawaUnitaryGroupStatement
import Definitions.hex_f9.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarSubgroupBiInvariantStatement
import Definitions.hex_b7.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentRadicalVolumeGrowthStatement
import Definitions.hex_1e.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DecayOfMemSpan
import Definitions.hex_4a.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SpanDecay
import Definitions.hex_69.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryRepFormalDegreeBound
import Theorems.hex_a7.hex_22.Thm_GlobalTheory_ConstTermZero_eq_zero_of_cutoff
import Theorems.hex_aa.hex_53.Thm_GlobalTheory_ConstTermZero_inner_move
import Theorems.hex_23.hex_c1.Thm_GlobalTheory_ConstTermZero_act_mul
import Theorems.hex_0d.hex_86.Thm_GlobalTheory_ConstTermZero_decays_orbit
import Theorems.hex_6a.hex_18.Thm_GlobalTheory_ConstTermZero_orbit_stable
import Theorems.hex_e3.hex_73.Thm_GlobalTheory_ConstTermZero_form_zero
import Theorems.hex_f1.hex_26.Thm_GlobalTheory_ConstTermZero_ae_zero_of_nonneg
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c6.hex_a2.Thm_GlobalTheory_Count_Cartan_cartan_distances
import Theorems.hex_e9.hex_8b.Thm_GlobalTheory_Dec_isClosed_NW
import Theorems.hex_f6.hex_81.Thm_GlobalTheory_T_exists_measurable_cutoff_fibre_integral_one_subgroup
import Theorems.hex_a0.hex_f0.Thm_GlobalTheory_T_haar_subgroup_bi_invariant
import Theorems.hex_f6.hex_ec.Thm_GlobalTheory_T_hasDerivAt_orbit_and_decay_of_decay
import Theorems.hex_89.hex_ef.Thm_GlobalTheory_T_isotropic_splitTorus_iwasawa_unitaryGroup
import Theorems.hex_1c.hex_30.Thm_GlobalTheory_T_one_parameter_conjugation_bound
import Theorems.hex_34.hex_e5.Thm_GlobalTheory_T_torus_modulus_unipotentRadical_unitaryGroup
import Theorems.hex_41.hex_b2.Thm_GlobalTheory_T_unipotentRadical_volume_growth
import Theorems.hex_73.hex_df.Thm_GlobalTheory_T_unitary_rep_matrix_coefficient_bound
import Theorems.hex_12.hex_72.Thm_GlobalTheory_TorusLip_inner_move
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.ConstTermZero
namespace GlobalTheory.ConstTermZero
theorem _root_.solution : ∀ (n : ℕ) (ε : Fin n → Bool) (W : Submodule ℂ (Fin n → ℂ)) (ν : Measure (UJ ε)), IsIsoC ε W → IsHaarSub (NW ε W) ν → ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (d c : ℝ) (α : Matrix (Fin n) (Fin n) ℂ → ℂ) (w : H), IsURepOn (UJset ε) σ → IsFdeg (muG ε) σ d → 12 * n * rkR ε < c → ‖w‖ = 1 → SmoothOnG ε α → HasCompactSupport (fun g : UJ ε => α (umat g)) → (∀ u : H, ∫ g : UJ ε, α (umat g) * ⟪u, σ (umat g) w⟫_ℂ ∂(muG ε) = ⟪u, w⟫_ℂ) → (∃ C : ℝ, ∀ g : UJ ε, ‖⟪w, σ (umat g) w⟫_ℂ‖ ≤ C * Real.exp (-(c * dOp (umat g)))) → ∀ x y : UJ ε, ∫ m, ⟪w, σ (umat (x * m * y)) w⟫_ℂ ∂ν = 0 := by
  intro n ε W ν hW hν H _ _ _ σ d c α w hσ hd hc hw hα hαc hfix hdec x y
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exact absurd (Subsingleton.elim _ _) hW.1
    · exact h
  let ρ : UJ ε → (H →L[ℂ] H) := fun g => σ (umat g)
  let D : UJ ε → ℝ := fun g => dOp (umat g)
  have hmem : ∀ g : UJ ε, umat g ∈ UJset ε := fun g => g.2
  have hcu : Continuous fun g : UJ ε => umat g := Units.continuous_val.comp continuous_subtype_val
  have hρ : IsURep ρ := ⟨hσ.1.1, fun a b => hσ.1.2 _ (hmem a) _ (hmem b), fun g => hσ.2.1 _ (hmem g),
    fun v => (hσ.2.2 v).comp_continuous hcu hmem⟩
  have hD : ∀ g g', D (g * g') ≤ D g + D g' := fun g g' =>
    ((GlobalTheory.Count.Cartan.cartan_distances n ε).2.1 g g' hn).2.2.1
  have hDi : ∀ g, D g⁻¹ = D g := fun g => ((GlobalTheory.Count.Cartan.cartan_distances n ε).2.1 g g hn).2.1
  have hq : (0 : ℝ) ≤ n * rkR ε := by positivity
  have hc0 : 0 ≤ c := by linarith
  have hc8 : 8 * (n : ℝ) * rkR ε < c := by linarith
  obtain ⟨β, hβ, hβt, hβ1⟩ := GlobalTheory.T.exists_measurable_cutoff_fibre_integral_one_subgroup (UJ ε) (nwSub ε W) ν (isClosed_NW ε W) hν
  obtain ⟨a, Hm, hHm, haH, ha, ha', -, hiw⟩ := GlobalTheory.T.isotropic_splitTorus_iwasawa_unitaryGroup n ε W hW
  obtain ⟨κ, hκ, hmod⟩ := GlobalTheory.T.torus_modulus_unipotentRadical_unitaryGroup n ε W ν hW hν a Hm hHm haH ha fun s m hm => (ha' s m hm).1
  obtain ⟨L, hL⟩ := GlobalTheory.T.hasDerivAt_orbit_and_decay_of_decay n ε H σ α w hσ hα hαc hfix
  obtain ⟨C₀, hC₀⟩ := GlobalTheory.T.one_parameter_conjugation_bound n ε W ν hW hν β hβ hβt hβ1 a Hm hHm haH hiw κ hmod H σ d c w L hσ hd hc8
    fun X hX => (hL X hX).1
  have hright := (GlobalTheory.T.haar_subgroup_bi_invariant n ε W ν hW hν).1
  have hvol := (GlobalTheory.T.unipotentRadical_volume_growth n ε W ν hW hν).2
  let V : Submodule ℂ H := Submodule.span ℂ (Set.range fun g => ρ g w)
  have hVd : ∀ v ∈ V, ∀ u ∈ V, Decays ρ D c v u := decays_orbit hρ hc0 hD hdec
  have hwV : w ∈ V := Submodule.subset_span ⟨1, by simp [hρ.1]⟩
  have hnorm := fun v (hv : v ∈ V) => GlobalTheory.T.unitary_rep_matrix_coefficient_bound n ε W ν hW hν β hβ hβt hβ1 H σ d c w v v hσ hd hc8
    (hVd v hv w hwV) (hVd v hv w hwV) (hVd v hv v hv)
  have ha0 : a 0 = 1 := by
    refine Subtype.ext (Units.ext ?_)
    have := haH 0
    simpa using this
  have hadd : ∀ s t, a (s + t) = a s * a t := by
    intro s t
    refine Subtype.ext (Units.ext ?_)
    show umat (a (s + t)) = umat (a s) * umat (a t)
    rw [haH, haH, haH, Complex.ofReal_add, add_smul]
    exact Matrix.exp_add_of_commute _ _ (((Commute.refl Hm).smul_left _).smul_right _)
  have hzero := form_zero (μ := muG ε) (ν := ν) (N := NW ε W) (C₀ := C₀) (r := ‖w‖ ^ 2 / d) (τ := 4 * n * rkR ε)
    (κ := κ) (c := c) (D := D) hρ (by linarith) (by linarith) (by rw [hw]; have := hd.1; positivity) (by linarith)
    hν.2.2.1 hD hDi hvol ha0 hadd ha (fun s m hm => (ha' s m hm).2) hmod V (orbit_stable hρ w) hVd hwV β
    (fun v hv => (hnorm v hv).2.2)
    (fun v hv => hC₀ v (hVd v hv w hwV) (hVd v hv v hv) fun X hX => (hL X hX).2 c v hc0 (hVd v hv w hwV))
  have hv : ρ x⁻¹ w ∈ V := Submodule.subset_span ⟨x⁻¹, rfl⟩
  set v := ρ x⁻¹ w with hvdef
  obtain ⟨h1, h2, h3⟩ := hnorm v hv
  have h4 := hzero v hv
  have hF := eq_zero_of_cutoff (muG ε) (NW ε W) ν hν β hβ hβt hβ1 _ h1 ?_ ?_ y
  · rw [← hF]
    refine integral_congr_ae (Filter.Eventually.of_forall fun m => ?_)
    show ⟪w, ρ (x * m * y) w⟫_ℂ = ⟪ρ x⁻¹ w, ρ (m * y) w⟫_ℂ
    rw [inner_move hρ, inv_inv, ← act_mul hρ, mul_assoc]
  · intro m hm g
    have hcf : Continuous fun k : UJ ε => ⟪v, ρ (k * g) w⟫_ℂ :=
      continuous_const.inner ((hρ.2.2.2 w).comp (continuous_mul_const g))
    have := integral_map (μ := ν) (measurable_mul_const m).aemeasurable hcf.aestronglyMeasurable
    rw [hright m hm] at this
    simp only [mul_assoc] at this
    exact this.symm
  · refine ae_zero_of_nonneg h2 (fun g => ?_) ?_
    · exact mul_nonneg (by exact_mod_cast ENNReal.toReal_nonneg) (mul_star_self_nonneg _)
    · rw [h3]
      exact mul_eq_zero_of_left h4 _
end GlobalTheory.ConstTermZero
