-- Prove2me | solution 1 for ReciprocityTheory.L2DbarEstimates.Y.smooth_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T07:25:37.961529+00:00
-- url     : https://prove2.me/submissions/4b7a7f57-9421-458c-ab2f-f2fae65d675f

import Definitions.hex_90.hex_70.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FlatCalc
import Definitions.hex_b9.hex_1b.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FlatLocA
import Definitions.hex_aa.hex_12.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FlatLoc
import Theorems.hex_14.hex_4f.Thm_ReciprocityTheory_L2DbarEstimates_Y_flL_inverse

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y
open MeasureTheory Filter Topology WeightedAtlas
open scoped ContDiff ENNReal Pointwise Matrix
noncomputable section
universe u
namespace ReciprocityTheory.L2DbarEstimates.Y
theorem _root_.solution {n : ℕ} {Y : Type u} [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] {ι : Type*} {La : Type*} [AddCommGroup La] (A : WeightedAtlas n Y ι La) {L : La} {N : ℕ} {w : Fin N → ι → Y → ℂ} {w0 : ι → Y → ℂ} {s : Fin n → ι → Y → ℂ} {De : MvPolynomial (Fin n) ℂ} (hD : A.D0 L w w0 s) (hF : A.Flat w0 s De) (u : Y → ℂ)
    (hu : ∀ x ∈ A.Mset w0 s De, ∃ i, x ∈ (A.chart i).source ∧
      ContDiffAt ℝ ∞ (u ∘ (A.chart i).symm) (A.chart i x)) :
    Smooth n (flatStein A hD hF).z (fun y : A.Mset w0 s De => u y) := by

  intro e he v hv
  obtain ⟨i, hi, hu'⟩ := hu ((e.symm v : A.Mset w0 s De) : Y) (e.symm v).2
  obtain ⟨hG, hsrc, -⟩ := flL_inverse A hD hF e he v hv i hi
  have hc : ContDiffAt ℝ ∞ ((u ∘ (A.chart i).symm) ∘ fun v' => A.chart i (e.symm v' : Y)) v :=
    hu'.comp v (hG.restrict_scalars ℝ)
  refine (hc.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [hsrc] with v' h
  simp [Function.comp_apply, (A.chart i).left_inv h]
end ReciprocityTheory.L2DbarEstimates.Y
