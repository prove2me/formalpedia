-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.ProvConj.MUc_h
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:43:14.659085+00:00
-- url     : https://prove2.me/submissions/83a23a35-7355-45cb-81f7-60a39f7fa8c0

import Mathlib
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_e7.hex_38.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PCutoffs
import Definitions.hex_2a.hex_f9.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_ContinuousTmaxShift
import Definitions.hex_29.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTopNPoly
import Definitions.hex_99.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_JointExample
import Definitions.hex_f3.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PLiftGraphPoints
import Definitions.hex_a7.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TailBoundStatementHolds
import Definitions.hex_e8.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ConvergenceStatementHolds
import Definitions.hex_30.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ConvergenceRateStatementHolds
import Definitions.hex_8e.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SignedConvergenceStatementHolds
import Definitions.hex_a8.hex_90.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CompChartEventuallyEq
import Definitions.hex_09.hex_53.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LoglogQuotNonneg
import Definitions.hex_9d.hex_84.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularFamilyC2PullbackOfSection
import Definitions.hex_1c.hex_8d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundA
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_81.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HsLinksOfMoriwaki
import Definitions.hex_4a.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_OfMoriwaki
import Definitions.hex_a0.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_OfMoriwakiFibreNormPullback
import Definitions.hex_58.hex_af.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ExistsRingHomComplex
import Theorems.hex_cb.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_IsGrNorm_pos
import Theorems.hex_35.hex_64.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DegreePositive_pos_40860eca4d99
import Theorems.hex_56.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_ProjDegreePositive_pos_6be530f4ed5d
import Theorems.hex_ef.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_TopNPoly_hermOfFun_h_smul_3dcf06b95a59
import Theorems.hex_84.hex_7e.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_TopNPoly_orbitRep_blocks_88336493fda5
import Theorems.hex_a8.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_exists_eq_smul_orbitRep_d4893c86613a
import Theorems.hex_58.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_prod_norm_zpow_pos_0010832a9c82
import Theorems.hex_3a.hex_51.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_smoothRepConj_h_648a407c6327
import Theorems.hex_fb.hex_32.Thm_P2M_GroundTheory_Heights__Heights_Regular_le_tmax_639e995f5930
import Theorems.hex_b8.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_Regular_tmax_le_5df8adbdca5e
import Theorems.hex_2a.hex_5d.Thm_ReciprocityTheory_AnForm_A_le_tmax
import Theorems.hex_cc.hex_c5.Thm_ReciprocityTheory_AnForm_A_tmax_le
import Theorems.hex_98.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_Geo_mcPts_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ProvConj
open MeasureTheory _root_.Metric Filter Topology
open ReciprocityTheory.AnForm.A ReciprocityTheory.AnForm.M
open GroundTheory.Heights₂.Heights.Regular hiding le_tmax tmax_le
open GroundTheory.Heights₂.Heights.LowerBoundFree ReciprocityTheory.ChartRestriction.G.Geo
open MvPolynomial
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
  {D : ComponentData II Ψ K ι Ω E} {O Lt : Type} [CommRing O] [AddCommGroup Lt] [Module O Lt]
omit [DecidableEq Ψ]
namespace GlobalTheory.CompanionTheory.Ar.ProvConj
theorem _root_.solution {H : HodgeData D} {M : XModel D} {w : ((Σ k, ι k) → ℂ) → ℝ} {z : (Σ k, ι k) → ℂ}
    (hz : z ∈ mcPts (mCoordIdeal D.y)) (hv : ∀ p ∈ D.S, ∀ z ∈ mcPts (mCoordIdeal D.y), 0 < D.vertFactor p z)
    (A : HermLine ι) (B : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ (S : BoundedRegularisationSetting M D.Xo H.aMu w) (t : ℝ), S.ref = A →
      (MUc H S B 1 1 t).h z = c * Real.exp (S.bregWeight t (M.proj z)) := by
  obtain ⟨c, hc, hzc⟩ := exists_eq_smul_orbitRep z
  have hz0 := hz.1
  have hw0 := TopNPoly.orbitRep_blocks hz0
  have hwP : orbitRep z ∈ mcPts (mCoordIdeal D.y) := by
    have h := mcPts_smul D.arith.2.1.2.1 (fun k => (c k)⁻¹) (fun k => inv_ne_zero (hc k)) hz
    convert h using 1
    funext p
    have hp : z p = c p.1 * orbitRep z p := congrFun hzc p
    rw [hp, ← mul_assoc, inv_mul_cancel₀ (hc _), one_mul]
  have hpr : M.proj (orbitRep z) = M.proj z := (M.fibre _ hwP _ hz).2 ⟨c, hc, hzc⟩
  have hvf : 0 < ∏ p' ∈ D.SB B, D.vertFactor p' (orbitRep z) :=
    Finset.prod_pos fun p' hp' => hv p' (Finset.mem_filter.1 hp').1 _ hwP
  have hA := A.pos _ hw0
  have hA' := D.A'.pos _ hw0
  have hP := prod_norm_zpow_pos hc (((1 : ℕ) : ℤ) • muTwDeg H B + ((1 : ℕ) : ℤ) • D.a')
  refine ⟨(∏ k, ‖c k‖ ^ (((1 : ℕ) : ℤ) • muTwDeg H B + ((1 : ℕ) : ℤ) • D.a') k) * A.h (orbitRep z) *
    (∏ p' ∈ D.SB B, D.vertFactor p' (orbitRep z)) * D.A'.h (orbitRep z), by positivity, ?_⟩
  rintro S t rfl
  unfold MUc
  rw [smoothRepConj_h _ hz, TopNPoly.hermOfFun_h_smul hc hzc hz0 (by positivity), hpr]
  ring
end GlobalTheory.CompanionTheory.Ar.ProvConj
