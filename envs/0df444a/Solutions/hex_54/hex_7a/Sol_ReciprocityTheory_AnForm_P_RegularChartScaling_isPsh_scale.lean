-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.RegularChartScaling.isPsh_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T23:53:11.786871+00:00
-- url     : https://prove2.me/submissions/a88feb43-7ff1-48d3-9377-f1ef200adecd

import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
import Definitions.hex_3e.hex_6c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.P.RegularChartScaling
open MeasureTheory Metric Filter Topology Set
open ReciprocityTheory.AnForm.A
noncomputable section
variable {D : ℕ}
namespace ReciprocityTheory.AnForm.P.RegularChartScaling
theorem _root_.solution {U : Set (Fin D → ℂ)} {φ : (Fin D → ℂ) → ℝ} (h : IsPsh U φ) (c : ℝ) :
    IsPsh {y | c • y ∈ U} (fun y => φ (c • y)) := by
  refine ⟨fun y hy t ht => ?_, fun z w hzw => ?_⟩
  · have hc : ContinuousWithinAt (fun y : Fin D → ℂ => c • y) {y | c • y ∈ U} y :=
      (continuous_const_smul c).continuousWithinAt
    exact (hc.tendsto_nhdsWithin (fun y hy => hy)).eventually (h.1 (c • y) hy t ht)
  · have e : ∀ ζ : ℂ, c • (z + ζ • w) = c • z + ζ • (c • w) := fun ζ => by
      rw [smul_add, smul_comm c ζ w]
    have := h.2 (c • z) (c • w) fun ζ hζ => by
      rw [← e]
      exact hzw ζ hζ
    simp only [e]
    exact this
end ReciprocityTheory.AnForm.P.RegularChartScaling
