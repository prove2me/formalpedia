-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.LF.InvFun.coeff_lim_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:07:03.813197+00:00
-- url     : https://prove2.me/submissions/22d9c9a1-c9d7-4c2c-a45f-afcfc1bbd948

import Mathlib
import Definitions.hex_6c.hex_6a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_LinearFormDegree_InvFun
import Theorems.hex_57.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_LF_InvFun_constantCoeff_nl
import Theorems.hex_7b.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_LF_InvFun_coeff_lim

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
theorem _root_.solution (φ : σ → MvPowerSeries σ R) (L M : Matrix σ σ R) (hnl : ∀ i, 2 ≤ (nl φ L i).order)
    (i j : σ) : coeff (Finsupp.single j 1) (lim φ L M i) = M i j := by
  rw [coeff_lim, Finsupp.degree_single]
  change coeff (Finsupp.single j 1) (lin M (fun l => X l - subst (0 : σ → MvPowerSeries σ R) (nl φ L l)) i) = M i j
  simp only [subst_zero_of_constantCoeff_zero (constantCoeff_nl φ L hnl _), sub_zero]
  rw [lin, map_sum]
  simp only [coeff_C_mul, coeff_X]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    rw [if_neg, mul_zero]
    intro hh
    exact hb ((Finsupp.single_left_inj one_ne_zero).mp hh).symm
  · simp
end ReciprocityTheory.ChartRestriction.G.LF.InvFun
