-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_bounds_sensitivity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:58:02.887962+00:00
-- url     : https://prove2.me/submissions/3fd5d249-93ee-4636-8e99-605a67811ad7

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_cd.hex_dd.Thm_CarbonPricingTraffic_section_7_robust_price_implementation_error

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : N.Path → ℝ) (m lo hi lo' hi' : ℝ) (x y : N.Flow)
    (hx : x ∈ N.WE1 τ g (min hi (max lo m))) (hy : y ∈ N.WE1 τ g (min hi' (max lo' m))) :
    μ * |N.G1 g y - N.G1 g x| ≤ max |lo' - lo| |hi' - hi| * ∑ ip, g ip ^ 2 ∧
    (lo ≤ lo' → hi ≤ hi' → N.G1 g y ≤ N.G1 g x) := by
  have R := section_7_robust_price_implementation_error N τ μ hμ hsm g _ _ x y hx hy
  have hclamp : |min hi' (max lo' m) - min hi (max lo m)| ≤ max |lo' - lo| |hi' - hi| := by
    have h1 : |max lo' m - max lo m| ≤ |lo' - lo| := by
      have := abs_max_sub_max_le_abs lo' lo m
      exact this
    have h2 := abs_min_sub_min_le_max hi' (max lo' m) hi (max lo m)
    calc _ ≤ max |hi' - hi| |max lo' m - max lo m| := h2
      _ ≤ max |lo' - lo| |hi' - hi| := by
        rw [max_comm]; exact max_le_max h1 le_rfl
  have hg : 0 ≤ ∑ ip, g ip ^ 2 := Finset.sum_nonneg fun ip _ => sq_nonneg _
  refine ⟨R.1.trans (mul_le_mul_of_nonneg_right hclamp hg), fun hlo hhi => R.2.1 ?_⟩
  exact min_le_min hhi (max_le_max hlo le_rfl)
