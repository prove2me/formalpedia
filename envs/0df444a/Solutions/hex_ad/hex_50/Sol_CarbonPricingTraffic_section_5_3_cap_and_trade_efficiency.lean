-- Prove2me | solution 1 for CarbonPricingTraffic.section_5_3_cap_and_trade_efficiency
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T13:10:02.26585+00:00
-- url     : https://prove2.me/submissions/037a17fd-60b8-4171-b9fa-a1acb1fa042b

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness
import Definitions.hex_72.hex_da.Def_CarbonPricingTraffic_CreditScheme
import Theorems.hex_96.hex_d1.Thm_CarbonPricingTraffic_section_7_cost_effective_abatement

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow) (α β : ℝ)
    (hs : IsSmooth N τ α β) (g0 : N.Path → ℝ) (B : ℝ) (x : N.Flow) (t : ℝ)
    (hm : N.IsMarketEquilibrium τ g0 B x t) (y : N.Flow) (hy : y ∈ N.feasible)
    (hyB : N.G1 g0 y ≤ B) :
    ∑ ip, τ x ip * x ip ≤ α / (1 - β) * ∑ ip, τ y ip * y ip := by
  obtain ⟨ht, hx, hxB, hslack⟩ := hm
  have hβ1 : β < 1 := hs.2.2.1
  have h := (section_7_cost_effective_abatement N τ α β hs g0 t x hx y hy).1
  have h2 : t * (N.G1 g0 y - N.G1 g0 x) ≤ 0 := by
    have : t * (N.G1 g0 y - N.G1 g0 x) = t * (N.G1 g0 y - B) := by linear_combination (-1 : ℝ) * hslack
    rw [this]
    exact mul_nonpos_of_nonneg_of_nonpos ht (by linarith)
  have h1b : 0 < 1 - β := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ h1b]
  nlinarith
