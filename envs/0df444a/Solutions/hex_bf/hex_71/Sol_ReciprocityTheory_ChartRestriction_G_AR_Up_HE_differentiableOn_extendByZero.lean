-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.HE.differentiableOn_extendByZero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:01:07.054063+00:00
-- url     : https://prove2.me/submissions/834b0e7a-650a-448e-a3f5-1f85c47bc147

import Definitions.hex_ac.hex_e0.Def_ReciprocityTheory_L2DbarEstimates_NormFibrations_Hormander
import Definitions.hex_05.hex_52.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_ChartSymmEventuallyEq
import Definitions.hex_c1.hex_a3.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_EventuallyDifferentiableAtOfContDiffAt
import Definitions.hex_4b.hex_dc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfC
import Theorems.hex_3e.hex_0b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_val_lh
import Theorems.hex_0c.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_symm_val
import Theorems.hex_32.hex_53.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_eventually_target
import Theorems.hex_fd.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_extendByZeroOnSubset_apply_coe
import Theorems.hex_f6.hex_32.Thm_ReciprocityTheory_L2DbarEstimates_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.HE
open ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal
noncomputable section
variable {n : ℕ} {U : Set (V n)}
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.HE
theorem _root_.solution (hU : IsOpen U) {F : U → ℂ} (hF : Holo n (Subtype.val : U → V n) F) :
    DifferentiableOn ℂ (ext0 F) U := by
  intro y hy
  obtain ⟨e, he, hx⟩ := exists_chart n (Subtype.val : U → V n) (val_lh hU) ⟨y, hy⟩
  have hT : e.target ∈ 𝓝 y := eventually_target hU he hx
  have hd : DifferentiableAt ℂ (F ∘ e.symm) y := (hF e he).differentiableAt hT
  have heq : (F ∘ e.symm) =ᶠ[𝓝 y] ext0 F := by
    refine Filter.eventuallyEq_of_mem hT fun w hw => ?_
    have h1 := extendByZeroOnSubset_apply_coe F (e.symm w)
    rw [symm_val he hw] at h1
    exact h1.symm
  exact (hd.congr_of_eventuallyEq heq.symm).differentiableWithinAt
end ReciprocityTheory.ChartRestriction.G.AR.Up.HE
