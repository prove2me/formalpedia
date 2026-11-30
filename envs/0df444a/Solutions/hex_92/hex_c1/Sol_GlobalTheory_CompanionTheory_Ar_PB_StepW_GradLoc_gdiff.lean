-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.StepW.GradLoc.gdiff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:14:48.239823+00:00
-- url     : https://prove2.me/submissions/804454e2-e131-451b-9ae3-e6297393fa0b

import Mathlib
import Definitions.hex_3a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HasStepCharts
import Definitions.hex_8e.hex_70.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SelM
import Definitions.hex_94.hex_71.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsClosedSectionBoundary
import Definitions.hex_f3.hex_95.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LinearIndependentMulSelM
import Definitions.hex_c1.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GramMatrixSubScalarPosSemidefStatement
import Definitions.hex_0f.hex_53.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagGapHolomorphicPullbackFourth
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GlobalTheory.CompanionTheory.Ar.PB.StepW.GradLoc
namespace GlobalTheory.CompanionTheory.Ar.PB.StepW.GradLoc
theorem _root_.solution : ∀ (n : ℕ) (Y : Type) [TopologicalSpace Y] (B B' : FinHolAtlas n Y), B.Compatible B' → ∀ (O : Set Y), IsOpen O → ∀ g : Y → ℝ, B.SmoothOn O g → ∀ (k : Fin B'.n) (w : Fin n → ℂ), w ∈ (B'.chart k).target → (B'.chart k).symm w ∈ O → DifferentiableAt ℝ (g ∘ (B'.chart k).symm) w := by
  intro n Y _ B B' hc O hO g hg k w hw hwO
  obtain ⟨j, hj⟩ := B.cover ((B'.chart k).symm w)
  have hτ : AnalyticAt ℂ (B.chart j ∘ (B'.chart k).symm) w := hc.2 k j w ⟨hw, hj⟩
  have hmem : (B.chart j) ((B'.chart k).symm w) ∈ (B.chart j).target ∩ (B.chart j).symm ⁻¹' O :=
    ⟨(B.chart j).map_source hj, by
      show (B.chart j).symm _ ∈ O; rw [(B.chart j).left_inv hj]; exact hwO⟩
  have hcd := (hg j).contDiffAt (((B.chart j).isOpen_inter_preimage_symm hO).mem_nhds hmem)
  have hd : DifferentiableAt ℝ (g ∘ (B.chart j).symm) ((B.chart j ∘ (B'.chart k).symm) w) :=
    hcd.differentiableAt (by simp)
  have hτd : DifferentiableAt ℝ (B.chart j ∘ (B'.chart k).symm) w :=
    hτ.differentiableAt.restrictScalars ℝ
  have hcomp := hd.comp w hτd
  refine hcomp.congr_of_eventuallyEq ?_
  have hev : ∀ᶠ y in nhds w, (B'.chart k).symm y ∈ (B.chart j).source :=
    ((B'.chart k).continuousAt_symm hw).eventually_mem ((B.chart j).open_source.mem_nhds hj)
  filter_upwards [hev] with y hy
  simp only [Function.comp]
  rw [(B.chart j).left_inv hy]
end GlobalTheory.CompanionTheory.Ar.PB.StepW.GradLoc
