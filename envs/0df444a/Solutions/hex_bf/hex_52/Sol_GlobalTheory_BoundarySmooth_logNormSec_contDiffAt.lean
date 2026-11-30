-- Prove2me | solution 1 for GlobalTheory.BoundarySmooth.logNormSec_contDiffAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:31:55.298978+00:00
-- url     : https://prove2.me/submissions/bed6e699-16ee-47c0-8f2d-b1db5f5a75a8

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_1a.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialBoundarySmooth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
open scoped ENNReal ContDiff Topology
open GlobalTheory GlobalTheory.BoundarySmooth
variable {d : ℕ} {X : Type} [TopologicalSpace X]
namespace GlobalTheory.BoundarySmooth
theorem _root_.solution (A : FinHolAtlas d X) (L : LocPot X) (s : X → X → ℂ)
    (hL : IsPotential A L) (hs : IsSection A L s) (j : Fin A.n) (y : Fin d → ℂ)
    (hy : y ∈ (A.chart j).target) (hne : s ((A.chart j).symm y) ((A.chart j).symm y) ≠ 0) :
    ContDiffAt ℝ ∞ (fun w => logNormSec L s ((A.chart j).symm w)) y := by
  set y0 := (A.chart j).symm y with hy0def
  have hyU : y ∈ (A.chart j).target ∩ (A.chart j).symm ⁻¹' L.U y0 := ⟨hy, L.mem_U y0⟩
  have hopen : IsOpen ((A.chart j).target ∩ (A.chart j).symm ⁻¹' L.U y0) :=
    (A.chart j).isOpen_inter_preimage_symm (L.isOpen_U y0)
  have hΦ : ContDiffAt ℝ ∞ (L.φ y0 ∘ (A.chart j).symm) y :=
    (hL.1 y0 j).contDiffAt (hopen.mem_nhds hyU)
  have hS : ContDiffAt ℝ ∞ (s y0 ∘ (A.chart j).symm) y :=
    ((hs.1 y0 j y hyU).contDiffAt (n := ∞)).restrict_scalars ℝ
  have hSz : (s y0 ∘ (A.chart j).symm) y ≠ 0 := hne
  have hG : ContDiffAt ℝ ∞ (fun w => Real.log
      (‖(s y0 ∘ (A.chart j).symm) w‖ * Real.exp (-((L.φ y0 ∘ (A.chart j).symm) w)))) y := by
    refine ContDiffAt.log ((hS.norm ℝ hSz).mul hΦ.neg.exp) ?_
    have : 0 < ‖(s y0 ∘ (A.chart j).symm) y‖ := norm_pos_iff.mpr hSz
    positivity
  refine hG.congr_of_eventuallyEq ?_
  filter_upwards [hopen.mem_nhds hyU] with w hw
  have hg := hs.2 ((A.chart j).symm w) y0 ((A.chart j).symm w) ⟨L.mem_U _, hw.2⟩
  simp only [Function.comp_apply, logNormSec]
  rw [hg]
end GlobalTheory.BoundarySmooth
