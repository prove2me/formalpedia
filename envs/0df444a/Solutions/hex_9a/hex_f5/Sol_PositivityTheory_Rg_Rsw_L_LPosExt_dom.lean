-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LPosExt.dom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:16:39.34544+00:00
-- url     : https://prove2.me/submissions/9f2de9a6-232f-4b21-9f65-7e12eda5c3a2

import Definitions.hex_13.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LPosExtA
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Definitions.hex_3e.hex_9c.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LPosExtC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Set MeasureTheory CompactlySupported
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LPosExt
variable {X : Type} [TopologicalSpace X]
namespace PositivityTheory.Rg.Rsw.L.LPosExt
theorem _root_.solution (A : Submodule ℂ (X → ℂ))
    (hbump : ∀ C, IsCompact C → ∃ f ∈ A, (∀ x, 0 ≤ (f x).re ∧ (f x).im = 0) ∧ ∀ x ∈ C, f x = 1)
    {y : X → ℝ} (hy : Continuous y) (hyc : HasCompactSupport y) :
    ∃ b ∈ A, (∀ x, 0 ≤ (b x).re ∧ (b x).im = 0) ∧ ∃ M : ℝ, 0 ≤ M ∧
      ∀ x, 0 ≤ M * (b x).re + y x ∧ 0 ≤ M * (b x).re - y x := by
  obtain ⟨b, hbA, hb0, hb1⟩ := hbump (tsupport y) hyc
  obtain ⟨C, hC⟩ := hy.bounded_above_of_compact_support hyc
  refine ⟨b, hbA, hb0, max C 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ tsupport y
  · rw [hb1 x hx, Complex.one_re, mul_one]
    have := hC x
    rw [Real.norm_eq_abs] at this
    constructor <;> linarith [abs_le.mp this, le_max_left C 0]
  · rw [image_eq_zero_of_notMem_tsupport hx]
    have := mul_nonneg (le_max_right C 0) (hb0 x).1
    constructor <;> linarith
end PositivityTheory.Rg.Rsw.L.LPosExt
