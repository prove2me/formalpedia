-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.LF.InvFun.subst_sub_subst_order
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:53:40.967584+00:00
-- url     : https://prove2.me/submissions/958959f0-f64c-453e-ae73-2c029fb56be8

import Mathlib
import Definitions.hex_6c.hex_6a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_LinearFormDegree_InvFun
import Theorems.hex_89.hex_0b.Thm_ReciprocityTheory_ChartRestriction_G_LF_InvFun_prod_sub_prod_order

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
namespace ReciprocityTheory.ChartRestriction.G.LF.InvFun
theorem _root_.solution [Finite σ] (a b : σ → MvPowerSeries σ R)
    (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0) (k : ℕ)
    (hab : ∀ i, (k : ℕ∞) ≤ (a i - b i).order) (N : MvPowerSeries σ R) (hN : 2 ≤ N.order) :
    ((k + 1 : ℕ) : ℕ∞) ≤ (subst a N - subst b N).order := by
  have hsa : HasSubst a := hasSubst_of_constantCoeff_zero ha
  have hsb : HasSubst b := hasSubst_of_constantCoeff_zero hb
  apply le_order
  intro e he
  have he' : e.degree < k + 1 := by exact_mod_cast he
  rw [map_sub, coeff_subst hsa, coeff_subst hsb,
    ← finsum_sub_distrib (coeff_subst_finite hsa N e) (coeff_subst_finite hsb N e)]
  apply finsum_eq_zero_of_forall_eq_zero
  intro d
  by_cases hd : coeff d N = 0
  · simp [hd]
  rw [← smul_sub, ← map_sub]
  have h2 : (2 : ℕ∞) ≤ (d.degree : ℕ∞) := le_trans hN (order_le hd)
  have h2' : 2 ≤ d.degree := by exact_mod_cast h2
  have hx : ∀ i, 1 ≤ (a i).order := fun i => one_le_order_iff_constCoeff_eq_zero.2 (ha i)
  have hy : ∀ i, 1 ≤ (b i).order := fun i => one_le_order_iff_constCoeff_eq_zero.2 (hb i)
  obtain ⟨-, -, hP⟩ := prod_sub_prod_order a b (fun i => d i) k hab hx hy d.support
  have hdeg : (∑ i ∈ d.support, d i) = d.degree := rfl
  rw [hdeg] at hP
  have hz : coeff e (d.prod (fun s m => a s ^ m) - d.prod (fun s m => b s ^ m)) = 0 := by
    apply coeff_of_lt_order
    change (e.degree : ℕ∞) < (∏ i ∈ d.support, a i ^ d i - ∏ i ∈ d.support, b i ^ d i).order
    by_cases htop : (∏ i ∈ d.support, a i ^ d i - ∏ i ∈ d.support, b i ^ d i).order = ⊤
    · rw [htop]; exact ENat.natCast_lt_top _
    · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp htop
      rw [← hm] at hP ⊢
      have hP' : k + d.degree ≤ m + 1 := by exact_mod_cast hP
      exact_mod_cast (by omega : e.degree < m)
  rw [hz, smul_zero]
end ReciprocityTheory.ChartRestriction.G.LF.InvFun
