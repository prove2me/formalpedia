-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.MeasOff.sum_contDiffAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:29:28.562413+00:00
-- url     : https://prove2.me/submissions/d804217f-f9f1-4e3b-a5b7-02f39b075175

import Mathlib
import Definitions.hex_fb.hex_a6.Def_ReciprocityTheory_AnalyticForms_LeviForms_ConvExpandStatement
import Definitions.hex_b1.hex_56.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocDensAddOfFunContinuousOn
import Definitions.hex_05.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedDensityNonnegOffNullSet
import Theorems.hex_47.hex_f6.Thm_GlobalTheory_CompanionTheory_Ar_Giv_MeasOff_isOpen_ov
import Theorems.hex_27.hex_68.Thm_ReciprocityTheory_AnForm_M_potSmoothAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open GlobalTheory.CompanionTheory.Ar.Giv.MeasOff
namespace GlobalTheory.CompanionTheory.Ar.Giv.MeasOff
theorem _root_.solution {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) {U : Set X}
    (hU : IsOpen U) {P Θ : LocPot X} {f : X → ℝ} (hP : IsPotential A P) (hΘ : IsPotential A Θ)
    (hf : A.SmoothOn U f) (x : X) (k : Fin A.n) {z : Fin e → ℂ} (hz : z ∈ ov A U k)
    (hzx : (A.chart k).symm z ∈ (P + LocPot.ofFun f + Θ).U x) :
    ContDiffAt ℝ 2 ((P + LocPot.ofFun f + Θ).φ x ∘ (A.chart k).symm) z := by
  have h1 := potSmoothAt A P hP x k ⟨hz.1, hzx.1.1⟩
  have h3 := potSmoothAt A Θ hΘ x k ⟨hz.1, hzx.2⟩
  have h2 : ContDiffAt ℝ 2 (f ∘ (A.chart k).symm) z :=
    ((hf k).contDiffAt ((isOpen_ov A hU k).mem_nhds hz)).of_le (WithTop.coe_le_coe.2 le_top)
  exact (h1.add h2).add h3
end GlobalTheory.CompanionTheory.Ar.Giv.MeasOff
