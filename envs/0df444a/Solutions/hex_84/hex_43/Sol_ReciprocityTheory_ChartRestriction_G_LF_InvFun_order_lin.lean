-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.LF.InvFun.order_lin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:52:58.937552+00:00
-- url     : https://prove2.me/submissions/511fd7dd-fbc5-44da-bd75-cfa32c2f5dc0

import Mathlib
import Definitions.hex_6c.hex_6a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_LinearFormDegree_InvFun

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.LF ReciprocityTheory.ChartRestriction.G.LF.InvFun
variable {σ R : Type} [CommRing R]
variable [Fintype σ] [DecidableEq σ]
namespace ReciprocityTheory.ChartRestriction.G.LF.InvFun
theorem _root_.solution (A : Matrix σ σ R) (f : σ → MvPowerSeries σ R) (k : ℕ∞) (h : ∀ j, k ≤ (f j).order)
    (i : σ) : k ≤ (lin A f i).order := by
  apply le_order
  intro e he
  rw [lin, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [coeff_C_mul, coeff_of_lt_order (lt_of_lt_of_le he (h j)), mul_zero]
end ReciprocityTheory.ChartRestriction.G.LF.InvFun
