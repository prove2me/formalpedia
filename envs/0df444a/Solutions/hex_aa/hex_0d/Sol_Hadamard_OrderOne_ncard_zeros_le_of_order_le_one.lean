-- Prove2me | solution 1 for Hadamard.OrderOne.ncard_zeros_le_of_order_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:46:23.687498+00:00
-- url     : https://prove2.me/submissions/4cf9e12b-a187-4a90-bf1a-3b457ac38956

import Mathlib.Data.Set.Card
import Mathlib.Analysis.Analytic.Order
import Definitions.hex_9e.hex_4c.Def_Hadamard_ZeroCounting
import Definitions.hex_9f.hex_16.Def_Hadamard_ZeroSet
import Definitions.hex_b3.hex_9b.Def_Hadamard_OrderOne_ZeroCountingBounds
import Theorems.hex_e6.hex_c3.Thm_Hadamard_OrderOne_mem_divisor_support_of_simple_zero
import Theorems.hex_70.hex_91.Thm_Hadamard_ZeroCounting_card_zeros_le_of_max_one_maxModulus
import Theorems.hex_40.hex_31.Thm_Hadamard_ZeroCounting_maxModulus_le_exp_rpow_of_order_le_one
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero



set_option autoImplicit false
open scoped BigOperators
open Hadamard
open Complex Real Filter Metric MeromorphicOn
open Hadamard.OrderOne
namespace Hadamard.OrderOne
theorem _root_.solution
    {f : ℂ → ℂ} (hf_entire : Differentiable ℂ f)
    (hf_finite : hasFiniteOrder f) (hf_order_le : order f ≤ 1)
    (Z : ZeroSet f) [Countable Z.Zero]
    (h_zeros_only : ∀ s : ℂ, f s = 0 ↔ ∃ ρ : Z.Zero, s = Z.z ρ)
    (h_inj : Function.Injective Z.z)
    (h_z_ne_zero : ∀ ρ : Z.Zero, Z.z ρ ≠ 0)
    (h_simple : ∀ ρ : Z.Zero, deriv f (Z.z ρ) ≠ 0) :
    ∀ ε : ℝ, 0 < ε →
      ∃ R₀ : ℝ, ∀ r : ℝ, R₀ ≤ r →
        (({ρ : Z.Zero | ‖Z.z ρ‖ ≤ r} : Set Z.Zero).ncard : ℝ) ≤
          ((2 * r) ^ ((1 : ℝ) + ε) - Real.log ‖f 0‖) / Real.log 2 := by
  intro ε hε
  -- `f 0 ≠ 0` since all zeros are nonzero and `Z` enumerates all zeros.
  have hf0 : f 0 ≠ 0 := by
    intro hf0
    rcases (h_zeros_only 0).1 hf0 with ⟨ρ, hρ⟩
    exact (h_z_ne_zero ρ) (by simp [hρ])
  -- Growth bound on `maxModulus f R` from `order f ≤ 1`.
  obtain ⟨R₁, hmax⟩ :=
    Hadamard.ZeroCounting.maxModulus_le_exp_rpow_of_order_le_one f hf_finite hf_order_le ε hε
  refine ⟨max R₁ 1, ?_⟩
  intro r hr
  have hr_ge_R1 : R₁ ≤ 2 * r := by
    have hR1_le : R₁ ≤ r := le_trans (le_max_left _ _) hr
    have hr_pos : 0 < r :=
      lt_of_lt_of_le
        (by norm_num : (0 : ℝ) < 1)
        (le_trans (le_max_right R₁ 1) hr)
    calc
      R₁ ≤ r := hR1_le
      _ ≤ 2 * r := by nlinarith
  have hRpos : 0 < 2 * r := by
    have : (0 : ℝ) < r := lt_of_lt_of_le (by norm_num) (le_trans (le_max_right R₁ 1) hr)
    linarith
  -- Apply Jensen zero-counting at radius `R = 2r`.
  have hdiv_bound :
      (({u : ℂ |
            u ∈ (MeromorphicOn.divisor f (closedBall (0 : ℂ) |(2 * r)|)).support ∧
              ‖u‖ ≤ (2 * r) / 2} : Set ℂ).ncard : ℝ)
        ≤ (Real.log (max 1 (maxModulus f (2 * r))) - Real.log ‖f 0‖) / Real.log 2 := by
    -- Use the unconditional Jensen bound.
    simpa using
      Hadamard.ZeroCounting.card_zeros_le_of_max_one_maxModulus (f := f) (R := (2 * r))
        (by exact hRpos) hf_entire hf0
  -- Relate the divisor-support counting set to `{ρ | ‖Z.z ρ‖ ≤ r}`
  -- via `h_zeros_only` and injectivity.
  have himage :
      (Z.z '' ({ρ : Z.Zero | ‖Z.z ρ‖ ≤ r} : Set Z.Zero)) =
        {u : ℂ | f u = 0 ∧ ‖u‖ ≤ r} := by
    ext u
    constructor
    · rintro ⟨ρ, hρ, rfl⟩
      refine ⟨Z.isZero ρ, ?_⟩
      simpa [Set.mem_ofPred_eq] using hρ
    · rintro ⟨hu0, hur⟩
      rcases (h_zeros_only u).1 hu0 with ⟨ρ, rfl⟩
      refine ⟨ρ, ?_, rfl⟩
      simpa [Set.mem_ofPred_eq] using hur
  -- Every zero `u` with `‖u‖ ≤ r` lies in the divisor-support counting set for radius `2r`.
  have hzeros_subset :
      {u : ℂ | f u = 0 ∧ ‖u‖ ≤ r}
        ⊆ {u : ℂ |
            u ∈ (MeromorphicOn.divisor f (closedBall (0 : ℂ) |(2 * r)|)).support ∧
              ‖u‖ ≤ (2 * r) / 2} := by
    intro u hu
    have hu0' : f u = 0 := hu.1
    have hur : ‖u‖ ≤ r := hu.2
    have hu_mem : u ∈ closedBall (0 : ℂ) |(2 * r)| := by
      have : ‖u‖ ≤ 2 * r := le_trans hur (by linarith)
      -- `‖u‖ ≤ 2r` implies membership in the closed ball.
      simpa [Metric.mem_closedBall, dist_eq_norm, abs_of_pos hRpos] using this
    -- Use `h_simple` via the `ZeroSet` witness.
    rcases (h_zeros_only u).1 hu0' with ⟨ρ, rfl⟩
    refine ⟨?_, ?_⟩
    · exact mem_divisor_support_of_simple_zero hf_entire hRpos hu_mem (Z.isZero ρ) (h_simple ρ)
    · simpa using hur
  have hfinite_div :
      ({u : ℂ |
            u ∈ (MeromorphicOn.divisor f (closedBall (0 : ℂ) |(2 * r)|)).support ∧
              ‖u‖ ≤ (2 * r) / 2} : Set ℂ).Finite := by
    -- Support of the divisor on a compact set is finite.
    have hD :
        ((MeromorphicOn.divisor f (closedBall (0 : ℂ) |(2 * r)|)).support : Set ℂ).Finite :=
      (MeromorphicOn.divisor f (closedBall (0 : ℂ) |(2 * r)|)).finiteSupport
        (isCompact_closedBall (0 : ℂ) |(2 * r)|)
    exact hD.subset (by intro u hu; exact hu.1)
  have hcard_zeros_le :
      (({u : ℂ | f u = 0 ∧ ‖u‖ ≤ r} : Set ℂ).ncard : ℝ)
        ≤ (({u : ℂ |
              u ∈ (MeromorphicOn.divisor f (closedBall (0 : ℂ) |(2 * r)|)).support ∧
                ‖u‖ ≤ (2 * r) / 2} : Set ℂ).ncard : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard hzeros_subset hfinite_div
  have hcardZ :
      (({ρ : Z.Zero | ‖Z.z ρ‖ ≤ r} : Set Z.Zero).ncard : ℝ)
        = (({u : ℂ | f u = 0 ∧ ‖u‖ ≤ r} : Set ℂ).ncard : ℝ) := by
    -- `Z.z` is injective and identifies the two sets.
    have h :=
      Set.ncard_image_of_injective ({ρ : Z.Zero | ‖Z.z ρ‖ ≤ r} : Set Z.Zero) h_inj
    -- `h : (Z.z '' S).ncard = S.ncard`.
    -- Rewrite using `himage` and cast to `ℝ`.
    have : (({ρ : Z.Zero | ‖Z.z ρ‖ ≤ r} : Set Z.Zero).ncard : ℝ)
        = ((Z.z '' ({ρ : Z.Zero | ‖Z.z ρ‖ ≤ r} : Set Z.Zero)).ncard : ℝ) := by
      exact_mod_cast h.symm
    simpa [himage] using this
  -- Combine.
  have hbound1 :
      (({ρ : Z.Zero | ‖Z.z ρ‖ ≤ r} : Set Z.Zero).ncard : ℝ)
        ≤ (Real.log (max 1 (maxModulus f (2 * r))) - Real.log ‖f 0‖) / Real.log 2 := by
    -- Use the chain: Z-card = zero-card ≤ divisor-card ≤ Jensen bound.
    have := le_trans (le_trans (le_of_eq hcardZ) hcard_zeros_le) hdiv_bound
    exact this
  -- Replace `log (max 1 (maxModulus f (2r)))` using the max-modulus growth bound.
  have hM_le : maxModulus f (2 * r) ≤ Real.exp ((2 * r) ^ ((1 : ℝ) + ε)) :=
    hmax (2 * r) hr_ge_R1
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp ((2 * r) ^ ((1 : ℝ) + ε)) := by
    have : 0 ≤ (2 * r) ^ ((1 : ℝ) + ε) := Real.rpow_nonneg (le_of_lt hRpos) _
    simpa using Real.one_le_exp this
  have hmax1_le : max 1 (maxModulus f (2 * r)) ≤ Real.exp ((2 * r) ^ ((1 : ℝ) + ε)) :=
    max_le hexp_ge1 hM_le
  have hlog_le : Real.log (max 1 (maxModulus f (2 * r))) ≤ (2 * r) ^ ((1 : ℝ) + ε) := by
    have hpos : 0 < max 1 (maxModulus f (2 * r)) := by
      have : (0 : ℝ) < (1 : ℝ) := by norm_num
      exact lt_of_lt_of_le this (le_max_left _ _)
    have := Real.log_le_log hpos hmax1_le
    simpa [Real.log_exp] using this
  have hnum :
      Real.log (max 1 (maxModulus f (2 * r))) - Real.log ‖f 0‖
        ≤ (2 * r) ^ ((1 : ℝ) + ε) - Real.log ‖f 0‖ :=
    sub_le_sub_right hlog_le _
  have hden : 0 ≤ Real.log 2 := by
    exact le_of_lt (by simpa using Real.log_pos (by norm_num : (1 : ℝ) < 2))
  have hfrac :
      (Real.log (max 1 (maxModulus f (2 * r))) - Real.log ‖f 0‖) / Real.log 2
        ≤ ((2 * r) ^ ((1 : ℝ) + ε) - Real.log ‖f 0‖) / Real.log 2 :=
    div_le_div_of_nonneg_right hnum hden
  exact le_trans hbound1 hfrac
end Hadamard.OrderOne
