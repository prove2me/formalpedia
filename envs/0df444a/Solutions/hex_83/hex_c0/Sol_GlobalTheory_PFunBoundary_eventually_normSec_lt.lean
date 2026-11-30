-- Prove2me | solution 1 for GlobalTheory.PFunBoundary.eventually_normSec_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:30:42.206818+00:00
-- url     : https://prove2.me/submissions/e8638723-184b-4657-a8d0-afe91963f5ec

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_fa.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySublevelClosureComplement
import Theorems.hex_ce.hex_85.Thm_GlobalTheory_PFunBoundary_continuousAt_of_chart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
open scoped ENNReal
open GlobalTheory GlobalTheory.PFunBoundary
open Filter Topology
namespace GlobalTheory.PFunBoundary
theorem _root_.solution {d : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas d X)
    (L : LocPot X) (s : X → X → ℂ) (hpot : IsPotential A L) (hsec : IsSection A L s) {x0 : X}
    (h0 : s x0 x0 = 0) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ z in 𝓝 x0, normSec L s z < δ := by
  obtain ⟨j, hj⟩ := A.cover x0
  have hU : L.U x0 ∈ 𝓝 x0 := (L.isOpen_U x0).mem_nhds (L.mem_U x0)
  have hmem : A.chart j x0 ∈ (A.chart j).target ∩ (A.chart j).symm ⁻¹' L.U x0 :=
    ⟨(A.chart j).map_source hj, by simp [(A.chart j).left_inv hj, L.mem_U x0]⟩
  have hopen : IsOpen ((A.chart j).target ∩ (A.chart j).symm ⁻¹' L.U x0) :=
    (A.chart j).isOpen_inter_preimage_symm (L.isOpen_U x0)
  have hs : ContinuousAt (s x0) x0 :=
    continuousAt_of_chart (A.chart j) hj _ ((hsec.1 x0 j) _ hmem).continuousAt
  have hφ : ContinuousAt (L.φ x0) x0 :=
    continuousAt_of_chart (A.chart j) hj _
      ((hpot.1 x0 j).continuousOn.continuousAt (hopen.mem_nhds hmem))
  have hF : ContinuousAt (fun z => ‖s x0 z‖ * Real.exp (-L.φ x0 z)) x0 :=
    hs.norm.mul (Real.continuous_exp.continuousAt.comp hφ.neg)
  have hlt : ∀ᶠ z in 𝓝 x0, ‖s x0 z‖ * Real.exp (-L.φ x0 z) < δ :=
    hF.eventually (gt_mem_nhds (by simpa [h0] using hδ))
  filter_upwards [hlt, hU] with z hz hzU
  have hglue := hsec.2 z x0 z ⟨L.mem_U z, hzU⟩
  simp only [normSec]
  rw [hglue]
  exact hz
end GlobalTheory.PFunBoundary
