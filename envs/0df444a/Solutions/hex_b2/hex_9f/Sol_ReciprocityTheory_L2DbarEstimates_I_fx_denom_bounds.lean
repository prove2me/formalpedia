-- Prove2me | solution 1 for ReciprocityTheory.L2DbarEstimates.I.fx_denom_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:26:55.086145+00:00
-- url     : https://prove2.me/submissions/c59fa13f-9571-4d18-a20e-1d9bbf012130

import Definitions.hex_8d.hex_00.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_FixedB
import Definitions.hex_fa.hex_0c.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_FixedC
import Definitions.hex_0d.hex_30.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_FxExpNegWgtLeShell

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.I
open MeasureTheory Metric Filter Topology Set
open scoped ENNReal ContDiff
noncomputable section
namespace ReciprocityTheory.L2DbarEstimates.I
theorem _root_.solution {M : Type*} (n : ℕ) (hB : BasicStatement n M) (g : Fin n → M → ℂ)
    (ph ph2 : M → ℝ) (r : ℝ) (j : ℕ) (ε : ℝ) (hr : 0 < r) (hε : 0 < ε)
    (hbound : ∀ x, (∑ i, ‖g i x‖ ^ 2) * Real.exp (-ph x) ≤ r ^ 2) :
    ∃ Dm > 0, ∀ x, 0 < (xx n g ph r ε x + 1) ^ 2 + eta n g ph r ε x ∧
      (xx n g ph r ε x + 1) ^ 2 + eta n g ph r ε x ≤ Dm := by
  obtain ⟨h1, ⟨Ct, hCt⟩, -, -⟩ := hB g ph ph2 r j ε ε hr hε hbound
  refine ⟨(Real.exp Ct + 1) ^ 2 + Real.exp Ct, by positivity, fun x => ?_⟩
  obtain ⟨hx1, hη1, -, -⟩ := h1 x
  have hlog : Real.log (eta n g ph r ε x) ≤ Ct := by
    have := hCt x
    unfold twist at this
    rw [abs_neg] at this
    exact (le_abs_self _).trans this
  have hηle : eta n g ph r ε x ≤ Real.exp Ct :=
    (Real.log_le_iff_le_exp (by linarith)).mp hlog
  have hxη : xx n g ph r ε x ≤ eta n g ph r ε x := by
    unfold eta
    have := Real.log_nonneg hx1
    linarith
  refine ⟨by positivity, ?_⟩
  have h2 : xx n g ph r ε x + 1 ≤ Real.exp Ct + 1 := by linarith
  have h3 : 0 ≤ xx n g ph r ε x + 1 := by linarith
  nlinarith [mul_le_mul h2 h2 h3 (by positivity)]
end ReciprocityTheory.L2DbarEstimates.I
