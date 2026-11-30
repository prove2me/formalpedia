-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.MeasOff.restrict_target_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:15:13.068775+00:00
-- url     : https://prove2.me/submissions/6db31a32-b6ee-4b42-bfdf-8b4ac79e6f49

import Mathlib
import Definitions.hex_fb.hex_a6.Def_ReciprocityTheory_AnalyticForms_LeviForms_ConvExpandStatement
import Definitions.hex_b1.hex_56.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocDensAddOfFunContinuousOn
import Definitions.hex_05.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedDensityNonnegOffNullSet
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open GlobalTheory.CompanionTheory.Ar.Giv.MeasOff
variable {e : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
namespace GlobalTheory.CompanionTheory.Ar.Giv.MeasOff
theorem _root_.solution (A : FinHolAtlas e X) {U : Set X}
    (hnull : ∀ j, volume ((A.chart j).target ∩ (A.chart j).symm ⁻¹' Uᶜ) = 0) (j : Fin A.n) :
    (volume.restrict (A.chart j).target : Measure (Fin e → ℂ)) = volume.restrict (ov A U j) := by
  refine Measure.restrict_congr_set (ae_eq_set.2 ⟨?_, ?_⟩)
  · refine measure_mono_null (fun y hy => ?_) (hnull j)
    exact ⟨hy.1, fun h => hy.2 ⟨hy.1, h⟩⟩
  · have : ov A U j \ (A.chart j).target = ∅ := by
      ext y; simp only [Set.mem_diff, Set.mem_empty_iff_false, iff_false]
      exact fun h => h.2 h.1.1
    rw [this, measure_empty]
end GlobalTheory.CompanionTheory.Ar.Giv.MeasOff
