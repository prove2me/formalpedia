-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.PeriodAction.continuousAt_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:52:38.570735+00:00
-- url     : https://prove2.me/submissions/5d0cb74e-aabf-449c-8a37-d4f8b804230b

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_1c.hex_cf.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NineGeoU
import Definitions.hex_8e.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PosSemidefOfIntQuadNonneg
import Definitions.hex_24.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogPeriodsModuleStructure
import Theorems.hex_b7.hex_cd.Thm_GlobalTheory_CompanionTheory_Ar_Flat_PeriodAction_continuousAt_P
import Theorems.hex_01.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Regular_continuous_expCover_267707a2e3fe
import Theorems.hex_8f.hex_68.Thm_P2M_GroundTheory_Heights__Heights_Regular_expCover_mem_ball_a7e28df76d18
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.PeriodAction
open GroundTheory.Heights₂.Heights.Regular
variable {n a g : ℕ} {Λ : Type} [AddCommGroup Λ] (L : Flat.LogPeriods n a g Λ)
namespace GlobalTheory.CompanionTheory.Ar.Flat.PeriodAction
theorem _root_.solution (A : (Fin n → ℂ) → Module.End ℂ (Fin g → ℂ))
    (hA : ∀ x, DifferentiableOn ℂ (fun z => A z x) (Metric.ball 0 1)) (x : Λ)
    {w₀ : Fin n → ℂ} (hw : w₀ ∈ logCover L.a_le) :
    ContinuousAt (fun w => A (expCover a w) (L.P w x)) w₀ := by
  classical
  have hP := continuousAt_P L x hw
  have hexp : ContinuousAt (expCover (n := n) a) w₀ := (continuous_expCover a).continuousAt
  have hAe : ∀ v, ContinuousAt (fun w => A (expCover a w) v) w₀ := fun v =>
    ContinuousAt.comp (f := expCover a) (g := fun z => A z v)
      ((hA v).continuousOn.continuousAt
        (Metric.isOpen_ball.mem_nhds (expCover_mem_ball L.a_le hw))) hexp
  have h1 : (fun w => A (expCover a w) (L.P w x)) = fun w =>
      ∑ i, (L.P w x i) • A (expCover a w) (fun j => if i = j then 1 else 0) := by
    funext w
    exact LinearMap.pi_apply_eq_sum_univ _ _
  rw [h1]
  exact tendsto_finset_sum _ fun i _ =>
    (((continuous_apply i).continuousAt.comp hP).smul (hAe _))
end GlobalTheory.CompanionTheory.Ar.Flat.PeriodAction
