-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.LF.InvFun.two_le_order_nl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:24:00.065798+00:00
-- url     : https://prove2.me/submissions/052a5abb-ae5c-4d5d-b048-c387379172ce

import Mathlib
import Definitions.hex_6c.hex_6a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_LinearFormDegree_InvFun
import Theorems.hex_cb.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_LF_InvFun_eq_single_of_degree_eq_one
import Theorems.hex_19.hex_c2.Thm_ReciprocityTheory_ChartRestriction_G_LF_InvFun_constantCoeff_lin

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
theorem _root_.solution (φ : σ → MvPowerSeries σ R) (L : Matrix σ σ R)
    (h0 : ∀ i, constantCoeff (φ i) = 0) (h1 : ∀ i j, coeff (Finsupp.single j 1) (φ i) = L i j) (i : σ) :
    2 ≤ (nl φ L i).order := by
  apply le_order
  intro e he
  have he' : e.degree < 2 := by exact_mod_cast he
  rcases (by omega : e.degree = 0 ∨ e.degree = 1) with h | h
  · rw [Finsupp.degree_eq_zero_iff] at h
    subst h
    rw [coeff_zero_eq_constantCoeff_apply, nl, map_sub, h0, constantCoeff_lin _ _ (fun j => constantCoeff_X j)]
    simp
  · obtain ⟨j, rfl⟩ := eq_single_of_degree_eq_one h
    rw [nl, map_sub, h1, lin, map_sum]
    simp only [coeff_C_mul, coeff_X]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      rw [if_neg, mul_zero]
      intro hh
      exact hb ((Finsupp.single_left_inj one_ne_zero).mp hh).symm
    · simp
end ReciprocityTheory.ChartRestriction.G.LF.InvFun
