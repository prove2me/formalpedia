-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.LF.InvFun.coeff_it_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:20:55.192908+00:00
-- url     : https://prove2.me/submissions/d8580d92-787c-4151-95a9-38c5eeed290d

import Mathlib
import Definitions.hex_6c.hex_6a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_LinearFormDegree_InvFun
import Theorems.hex_b2.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_LF_InvFun_order_it_step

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
variable [Fintype σ] [DecidableEq σ] (φ : σ → MvPowerSeries σ R) (L M : Matrix σ σ R)
  (hnl : ∀ i, 2 ≤ (nl φ L i).order)
include hnl
namespace ReciprocityTheory.ChartRestriction.G.LF.InvFun
theorem _root_.solution (n m : ℕ) (e : σ →₀ ℕ) (he : e.degree ≤ n) (i : σ) :
    coeff e (it φ L M (n + m) i) = coeff e (it φ L M n i) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← ih, ← sub_eq_zero, ← map_sub, ← add_assoc]
    apply coeff_of_lt_order
    refine lt_of_lt_of_le ?_ (order_it_step φ L M hnl (n + m) i)
    exact_mod_cast (by omega : e.degree < n + m + 1)
end ReciprocityTheory.ChartRestriction.G.LF.InvFun
