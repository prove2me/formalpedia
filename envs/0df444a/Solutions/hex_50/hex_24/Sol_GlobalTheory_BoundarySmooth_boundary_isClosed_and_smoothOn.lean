-- Prove2me | solution 1 for GlobalTheory.BoundarySmooth.boundary_isClosed_and_smoothOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:50:33.889196+00:00
-- url     : https://prove2.me/submissions/7dbb8ee4-afb6-4caf-9798-2874527e9e16

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_1a.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialBoundarySmooth
import Theorems.hex_f1.hex_12.Thm_GlobalTheory_BoundarySmooth_sec_eventually_ne
import Theorems.hex_bf.hex_52.Thm_GlobalTheory_BoundarySmooth_logNormSec_contDiffAt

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
theorem _root_.solution :
    ∀ (d : ℕ) (X : Type) [TopologicalSpace X] (A : FinHolAtlas d X) (m : ℕ)
    (Λ : Fin m → LocPot X) (σ : Fin m → X → X → ℂ) (c : ℝ),
    (∀ i, IsPotential A (Λ i) ∧ IsSection A (Λ i) (σ i) ∧ ∀ y, normSec (Λ i) (σ i) y ≤ 1) →
    IsClosed (boundary σ) ∧ A.SmoothOn (boundary σ)ᶜ (fun y => pFun Λ σ c y / 2) := by
  intro d X _ A m Λ σ c h
  have hcl : IsClosed (boundary σ) := by
    refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun y0 hy0 => ?_)
    have hy0' : ∀ i, σ i y0 y0 ≠ 0 := fun i hi => hy0 ⟨i, hi⟩
    have hev : ∀ᶠ z in 𝓝 y0, ∀ i, σ i z z ≠ 0 :=
      Filter.eventually_all.mpr fun i => sec_eventually_ne A (Λ i) (σ i) (h i).2.1 y0 (hy0' i)
    filter_upwards [hev] with z hz
    rintro ⟨i, hi⟩
    exact hz i hi
  refine ⟨hcl, fun j => ?_⟩
  intro y hy
  apply ContDiffAt.contDiffWithinAt
  have hne : ∀ i, σ i ((A.chart j).symm y) ((A.chart j).symm y) ≠ 0 :=
    fun i hi => hy.2 ⟨i, hi⟩
  have hr : ∀ i, ContDiffAt ℝ ∞
      (fun w => Real.log (rFun (Λ i) (σ i) ((A.chart j).symm w))) y := by
    intro i
    have hl := logNormSec_contDiffAt A (Λ i) (σ i) (h i).1 (h i).2.1 j y hy.1 (hne i)
    refine ContDiffAt.log (contDiffAt_const.sub (contDiffAt_const.mul hl)) ?_
    have hle : logNormSec (Λ i) (σ i) ((A.chart j).symm y) ≤ 0 := by
      unfold logNormSec
      exact Real.log_nonpos (by positivity) ((h i).2.2 _)
    have := Real.exp_pos 1
    simp only [rFun]
    linarith
  have hsum : ContDiffAt ℝ ∞
      (fun w => ∑ i, Real.log (rFun (Λ i) (σ i) ((A.chart j).symm w))) y :=
    ContDiffAt.sum fun i _ => hr i
  have := (contDiffAt_const (c := -c)).mul hsum |>.div_const 2
  simpa [Function.comp_def, pFun] using this
end GlobalTheory.BoundarySmooth
