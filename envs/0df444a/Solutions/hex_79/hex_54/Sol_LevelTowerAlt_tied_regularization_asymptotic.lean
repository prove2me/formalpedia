-- Prove2me | solution 1 for LevelTowerAlt.tied_regularization_asymptotic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:30:55.251749+00:00
-- url     : https://prove2.me/submissions/7dcb9d12-d071-4113-8471-99ded83f7ffc

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_14.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PBoundedGlue
import Definitions.hex_89.hex_a2.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ContDiffAtSmoothOnProj
import Definitions.hex_83.hex_88.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ContDiffAtLogH
import Definitions.hex_e8.hex_d8.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_TiedRegularizationAsymptotic
import Theorems.hex_66.hex_18.Thm_LevelTowerAlt_eventually_mem
import Theorems.hex_4e.hex_bf.Thm_LevelTowerAlt_levi_chartFun_gen
import Theorems.hex_47.hex_f8.Thm_LevelTowerAlt_exists_deriv_bound
import Theorems.hex_29.hex_7a.Thm_LevelTowerAlt_eventually_closedBall_subset
import Theorems.hex_dd.hex_36.Thm_P2M_GroundTheory_Heights__Heights_ConeTrdeg_proof_69ca55d428ae
import Theorems.hex_82.hex_08.Thm_P2M_GroundTheory_Heights__Heights_CoordConeArithVar_proof_c88814975c4f
import Theorems.hex_8e.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_CoordArithOfFnField_proof_0b345c655c4f
import Theorems.hex_9b.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_G1_proof_dd5ab1a38891
import Theorems.hex_31.hex_93.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_AnalyticImplicitChart_proof_243fc403b1d4
import Theorems.hex_7e.hex_92.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_CriticalFlatNotInjective_proof_f80efec1da54
import Theorems.hex_4d.hex_81.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_GermFiniteProjection_proof_717bd219ddcc
import Theorems.hex_da.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_HolomorphicKernelFibre_proof_df2bd597bf1a
import Theorems.hex_f7.hex_64.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_InjectiveHolomorphicInverse_proof_0b742c511c74
import Theorems.hex_0a.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_InjectiveHolomorphicJacobianNeZero_proof_bcf6e9d8a02c
import Theorems.hex_5e.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_RegularLocusDense_proof_ee86a3a1f765
import Theorems.hex_ff.hex_39.Thm_P2M_GroundTheory_Heights__Heights_InjectiveHolomorphicDerivNeZero_proof_0e516cf86a2c
import Theorems.hex_61.hex_40.Thm_P2M_GroundTheory_Heights__Heights_IntDomainDim_proof_5fd7126bc8a9
import Theorems.hex_6f.hex_23.Thm_P2M_GroundTheory_Heights__Heights_Inter_PFHoriz_proof_6881e5826e1b
import Theorems.hex_b9.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FsPotLaplacian_proof_8f110261dda5
import Theorems.hex_03.hex_90.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_proof_2515a286e059
import Theorems.hex_83.hex_78.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HoloInjDerivInj_proof_d7bf23f101fa
import Theorems.hex_46.hex_90.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_InvDerivDecay_proof_df326dbb8b19
import Theorems.hex_c2.hex_98.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LaplacianDecayZero_proof_0954bde49798
import Theorems.hex_28.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LaplacianLogGrowth_proof_9994d7304fbb
import Theorems.hex_23.hex_ca.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_ProjLineAmple_proof_144eb0aa8e30
import Theorems.hex_a4.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_proof_c2870cc35169
import Theorems.hex_6b.hex_06.Thm_P2M_GroundTheory_Heights__Heights_Regular_BoundedGlue_proof_d6b5ddec5d81
import Theorems.hex_81.hex_54.Thm_P2M_GroundTheory_Heights__Heights_Regular_PotentialCharts_mid_subset_source_96b409876f03
import Theorems.hex_e6.hex_73.Thm_P2M_GroundTheory_Heights__Heights_Regular_RiemannExtensionSlices_proof_5560ddb795d4
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.AnForm (levi)
open LevelTowerAlt
namespace LevelTowerAlt
theorem _root_.solution : ∀ (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (II : IntersectionSystem) (Ψ : Type) [Fintype Ψ] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (W : Ψ → Type) [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)] (D : ComponentData II Ψ K J Ω W) (Hd : HodgeData D) (M : XModel D) (w : ((Σ k, J k) → ℂ) → ℝ) (S' : BoundedRegularisationSetting M D.Xo Hd.aMu w), S'.IsTied → ∀ δ > (0 : ℝ), ∀ᶠ t' in 𝓝[>] (0 : ℝ), ∀ a, ∀ t : Fin D.n → ℂ, ‖t‖ ≤ 1 / 2 → ∀ v, -(δ * ‖v‖ ^ 2) ≤ levi (fun s : Fin D.n → ℂ => Real.log (S'.ref.h ((D.chart a).γ s)) + S'.bregWeight t' (M.proj ((D.chart a).γ s))) t v := by
  intro K _ J _ II Ψ _ Ω _ _ W _ _ D Hd M w S' hT δ hδ
  have hC := fun a => exists_deriv_bound D M S'.B.toPotentialCharts a
  choose C hC using hC
  set C0 : ℝ := ∑ a, |C a| with hC0
  have hC0nn : 0 ≤ C0 := Finset.sum_nonneg fun a _ => abs_nonneg _
  have hCle : ∀ a, C a ≤ C0 := fun a =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun a => |C a|) (fun a _ => abs_nonneg _) (Finset.mem_univ a))
  set Cη : ℝ := max S'.Cη 0 with hCη
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), 4 * Cη * S'.e1 t * C0 ^ 2 < δ := by
    have h0 : Tendsto (fun t => 4 * Cη * S'.e1 t * C0 ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (4 * Cη * 0 * C0 ^ 2)) :=
      ((hT.e1_tendsto_zero.const_mul (4 * Cη)).mul_const (C0 ^ 2))
    rw [mul_zero, zero_mul] at h0
    exact (tendsto_order.1 h0).2 δ hδ
  filter_upwards [self_mem_nhdsWithin, hT.compare, eventually_closedBall_subset D M S'.B.toPotentialCharts, hsmall]
    with t' ht' hcmp hball hsm
  have hε : 0 < S'.e1 t' := lt_of_lt_of_le ht' (S'.e1_ge t' ht')
  obtain ⟨hsmooth, hlev⟩ := GroundTheory.Heights₂.Heights.Regular.BoundedGlue.proof M.Xc D.n M.atlas S'.B S'.ρ S'.η S'.Cη t'
    (S'.e1 t') S'.cutoff ht' hε hball hcmp
  intro a t ht v
  have htb : t ∈ Metric.ball (0 : Fin D.n → ℂ) 1 := by
    rw [mem_ball_zero_iff]
    linarith
  obtain ⟨k, hk, hbd⟩ := hC a t (mem_closedBall_zero_iff.2 ht)
  have hl : levi (fun s : Fin D.n → ℂ => Real.log (S'.ref.h ((D.chart a).γ s)) + S'.bregWeight t' (M.proj ((D.chart a).γ s))) t v =
      levi (S'.B.toPotentialCharts.chartFun (S'.bregWeight t') k) (S'.B.toPotentialCharts.chart k (M.proj ((D.chart a).γ t)))
        (fderiv ℂ (fun s => S'.B.toPotentialCharts.chart k (M.proj ((D.chart a).γ s))) t v) :=
    levi_chartFun_gen D M S'.B.toPotentialCharts S'.ref S'.th_ref hsmooth ((D.chart a).analytic t htb)
      (eventually_mem D a htb) k (GroundTheory.Heights₂.Heights.Regular.PotentialCharts.mid_subset_source _ k hk) v
  rw [hl]
  set X := fderiv ℂ (fun s => S'.B.toPotentialCharts.chart k (M.proj ((D.chart a).γ s))) t v with hX
  have hlow := hlev k _ hk X
  have hXn : ‖X‖ ≤ C0 * ‖v‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hbd.trans (hCle a)) (norm_nonneg _))
  have hX2 : ‖X‖ ^ 2 ≤ C0 ^ 2 * ‖v‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hXn 2
  have hCη1 : S'.Cη ≤ Cη := le_max_left _ _
  have hCη0 : 0 ≤ Cη := le_max_right _ _
  have h1 : 4 * S'.Cη * S'.e1 t' * ‖X‖ ^ 2 ≤ 4 * Cη * S'.e1 t' * ‖X‖ ^ 2 := by
    gcongr
  have h2 : 4 * Cη * S'.e1 t' * ‖X‖ ^ 2 ≤ 4 * Cη * S'.e1 t' * (C0 ^ 2 * ‖v‖ ^ 2) := by
    gcongr
  have h3 : 4 * Cη * S'.e1 t' * (C0 ^ 2 * ‖v‖ ^ 2) ≤ δ * ‖v‖ ^ 2 := by
    rw [← _root_.mul_assoc]
    exact mul_le_mul_of_nonneg_right hsm.le (sq_nonneg _)
  have h4 : -(δ * ‖v‖ ^ 2) ≤ -(4 * S'.Cη * S'.e1 t') * ‖X‖ ^ 2 := by
    nlinarith
  exact h4.trans hlow
end LevelTowerAlt
