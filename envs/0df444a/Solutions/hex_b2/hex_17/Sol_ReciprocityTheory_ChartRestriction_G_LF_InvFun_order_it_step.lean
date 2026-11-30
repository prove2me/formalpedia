-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.LF.InvFun.order_it_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:06:58.162133+00:00
-- url     : https://prove2.me/submissions/cc2b2084-54ef-4a5b-b2a0-6bfb3f55f2f1

import Mathlib
import Definitions.hex_6c.hex_6a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_LinearFormDegree_InvFun
import Theorems.hex_a9.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_LF_InvFun_subst_sub_subst_order
import Theorems.hex_84.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_LF_InvFun_order_lin
import Theorems.hex_5c.hex_ad.Thm_ReciprocityTheory_ChartRestriction_G_LF_InvFun_lin_sub
import Theorems.hex_38.hex_ad.Thm_ReciprocityTheory_ChartRestriction_G_LF_InvFun_constantCoeff_it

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
theorem _root_.solution (n : ℕ) (i : σ) : ((n + 1 : ℕ) : ℕ∞) ≤ (it φ L M (n + 1) i - it φ L M n i).order := by
  induction n generalizing i with
  | zero =>
    simp only [it, Pi.zero_apply, sub_zero]
    exact one_le_order_iff_constCoeff_eq_zero.2 (constantCoeff_it φ L M hnl 1 i)
  | succ n ih =>
    rw [show it φ L M (n + 1 + 1) = lin M (fun j => X j - subst (it φ L M (n + 1)) (nl φ L j)) from rfl,
      show it φ L M (n + 1) = lin M (fun j => X j - subst (it φ L M n) (nl φ L j)) from rfl, lin_sub]
    refine order_lin _ _ _ (fun j => ?_) i
    rw [show X j - subst (lin M (fun j => X j - subst (it φ L M n) (nl φ L j))) (nl φ L j) -
        (X j - subst (it φ L M n) (nl φ L j)) =
        subst (it φ L M n) (nl φ L j) - subst (it φ L M (n + 1)) (nl φ L j) by rw [it]; ring]
    refine subst_sub_subst_order _ _ (constantCoeff_it φ L M hnl n) (constantCoeff_it φ L M hnl (n + 1))
      (n + 1) (fun l => ?_) _ (hnl j)
    rw [← neg_sub, order_neg]
    exact ih l
end ReciprocityTheory.ChartRestriction.G.LF.InvFun
