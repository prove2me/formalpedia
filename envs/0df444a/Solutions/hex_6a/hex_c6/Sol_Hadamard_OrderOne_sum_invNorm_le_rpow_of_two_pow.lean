-- Prove2me | solution 1 for Hadamard.OrderOne.sum_invNorm_le_rpow_of_two_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:12:51.858803+00:00
-- url     : https://prove2.me/submissions/41a380b9-1368-4971-90f4-4a3e949c983c

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Definitions.hex_d6.hex_2d.Def_Hadamard_OrderOne_CofiniteControl
import Definitions.hex_b3.hex_9b.Def_Hadamard_OrderOne_ZeroCountingBounds
import Definitions.hex_c3.hex_7d.Def_Hadamard_OrderOne_TailEstimates
import Theorems.hex_38.hex_38.Thm_Hadamard_OrderOne_mem_zerosBallFinset_iff
import Theorems.hex_83.hex_ee.Thm_Hadamard_OrderOne_card_zerosBallFinset
import Theorems.hex_9b.hex_16.Thm_Hadamard_OrderOne_ncard_zeros_le_rpow
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero


attribute [local simp] Hadamard.OrderOne.mem_zerosBallFinset_iff
attribute [local simp] Hadamard.OrderOne.card_zerosBallFinset

set_option autoImplicit false
open scoped BigOperators
set_option linter.style.longFile 1700
open Hadamard
open Hadamard.OrderOne
open Real
namespace Hadamard.OrderOne
theorem _root_.solution
    {f : ℂ → ℂ} (hf_entire : Differentiable ℂ f)
    (hf_finite : hasFiniteOrder f) (hf_order_le : order f ≤ 1)
    (Z : ZeroSet f) [Countable Z.Zero]
    (h_zeros_only : ∀ s : ℂ, f s = 0 ↔ ∃ ρ : Z.Zero, s = Z.z ρ)
    (h_inj : Function.Injective Z.z)
    (h_z_ne_zero : ∀ ρ : Z.Zero, Z.z ρ ≠ 0)
    (h_simple : ∀ ρ : Z.Zero, deriv f (Z.z ρ) ≠ 0)
    (h_summable : Summable (fun ρ : Z.Zero => (1 : ℝ) / ‖Z.z ρ‖ ^ 2)) :
    ∀ ε : ℝ, 0 < ε →
      ∃ n₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ n : ℕ, n₀ ≤ n →
          (∑ ρ ∈ zerosBallFinset Z h_z_ne_zero h_summable n, (1 : ℝ) / ‖Z.z ρ‖)
            ≤ C * ((2 : ℝ) ^ n) ^ ε := by
  classical
  intro ε hε
  -- Zero-counting bound `N(r) = O(r^(1+ε))`.
  obtain ⟨Rcount, Ccount, hCcount_nonneg, hN_le⟩ :=
    ncard_zeros_le_rpow (f := f) hf_entire hf_finite hf_order_le Z h_zeros_only h_inj h_z_ne_zero
      h_simple ε hε
  -- Choose `n₀` so that `max Rcount 1 ≤ 2^n₀`.
  let R0 : ℝ := max Rcount 1
  have hR0_le : ∃ n₀ : ℕ, R0 ≤ (2 : ℝ) ^ n₀ := by
    have h : ∃ n : ℕ, R0 < (2 : ℝ) ^ n := by
      simpa using (pow_unbounded_of_one_lt R0 (by norm_num : (1 : ℝ) < 2))
    refine ⟨Nat.find h, le_of_lt (Nat.find_spec h)⟩
  obtain ⟨n₀, hn₀⟩ := hR0_le
  have hRcount_le : Rcount ≤ (2 : ℝ) ^ n₀ := le_trans (le_max_left _ _) hn₀
  have hone_le : (1 : ℝ) ≤ (2 : ℝ) ^ n₀ := le_trans (le_max_right _ _) hn₀
  -- Define the constant `C`.
  let smallSum : ℝ := ∑ ρ ∈ zerosBallFinset Z h_z_ne_zero h_summable n₀, (1 : ℝ) / ‖Z.z ρ‖
  have hsmallSum_nonneg : 0 ≤ smallSum := by
    refine Finset.sum_nonneg ?_
    intro ρ hρ
    positivity
  let q : ℝ := (2 : ℝ) ^ ε
  have hq_pos : 0 < q := by
    simpa [q] using (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ε)
  have hq_gt1 : 1 < q := by
    simpa [q] using (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hε)
  have hq_sub_pos : 0 < q - 1 := sub_pos.mpr hq_gt1
  have hq_sub_ne : q - 1 ≠ 0 := ne_of_gt hq_sub_pos
  let Ctail : ℝ := (2 * Ccount) * q / (q - 1)
  let C : ℝ := smallSum + Ctail
  have hC_nonneg : 0 ≤ C := by
    have hCtail_nonneg : 0 ≤ Ctail := by
      have : 0 ≤ (2 * Ccount) * q := by
        have : 0 ≤ (2 : ℝ) * Ccount := mul_nonneg (by norm_num) hCcount_nonneg
        exact mul_nonneg this (le_of_lt hq_pos)
      exact div_nonneg this (le_of_lt hq_sub_pos)
    exact add_nonneg hsmallSum_nonneg hCtail_nonneg
  refine ⟨n₀, C, hC_nonneg, ?_⟩
  intro n hn
  have hn_eq : n₀ + (n - n₀) = n := Nat.add_sub_of_le hn
  -- Induction on the offset `m = n - n₀`.
  have hmain :
      ∀ m : ℕ,
        (∑ ρ ∈ zerosBallFinset Z h_z_ne_zero h_summable (n₀ + m), (1 : ℝ) / ‖Z.z ρ‖)
          ≤ C * ((2 : ℝ) ^ (n₀ + m)) ^ ε := by
    intro m
    induction m with
    | zero =>
        -- Base case: `n = n₀`.
        have hpow_ge1 : (1 : ℝ) ≤ ((2 : ℝ) ^ n₀) ^ ε :=
          Real.one_le_rpow hone_le (le_of_lt hε)
        have hsmall_le_C : smallSum ≤ C := by
          have : 0 ≤ Ctail := by
            have : 0 ≤ (2 * Ccount) * q := by
              have : 0 ≤ (2 : ℝ) * Ccount := mul_nonneg (by norm_num) hCcount_nonneg
              exact mul_nonneg this (le_of_lt hq_pos)
            exact div_nonneg this (le_of_lt hq_sub_pos)
          simpa [C] using (le_add_of_nonneg_right (a := smallSum) (b := Ctail) this)
        -- `smallSum = sum over the ball at radius 2^n₀`.
        have hsmall_eq :
            (∑ ρ ∈ zerosBallFinset Z h_z_ne_zero h_summable n₀, ‖Z.z ρ‖⁻¹) = smallSum := by
          simp [smallSum, one_div]
        -- Conclude by `smallSum ≤ C * ((2^n₀)^ε)` since `((2^n₀)^ε) ≥ 1`.
        have : smallSum ≤ C * ((2 : ℝ) ^ n₀) ^ ε := by
          have : smallSum ≤ C := hsmall_le_C
          have : C ≤ C * ((2 : ℝ) ^ n₀) ^ ε := by
            exact le_mul_of_one_le_right hC_nonneg hpow_ge1
          exact le_trans hsmall_le_C this
        simpa [hsmall_eq] using this
    | succ m ih =>
        -- Step: `n := n₀ + m`.
        set k : ℕ := n₀ + m
        have hk_ge : n₀ ≤ k := Nat.le_add_right n₀ m
        let ball : ℕ → Finset Z.Zero := fun t => zerosBallFinset Z h_z_ne_zero h_summable t
        let fterm : Z.Zero → ℝ := fun ρ => (1 : ℝ) / ‖Z.z ρ‖
        have hsub : ball k ⊆ ball (k + 1) := by
          intro ρ hρ
          have hnorm : ‖Z.z ρ‖ ≤ (2 : ℝ) ^ k :=
            (mem_zerosBallFinset_iff Z h_z_ne_zero h_summable k ρ).1 hρ
          have hk_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) :=
            pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ k)
          exact
            (mem_zerosBallFinset_iff Z h_z_ne_zero h_summable (k + 1) ρ).2
              (le_trans hnorm hk_le)
        have hdecomp :
            (∑ ρ ∈ ball (k + 1), fterm ρ) =
              (∑ ρ ∈ ball (k + 1) \ ball k, fterm ρ) + (∑ ρ ∈ ball k, fterm ρ) := by
          simpa [ball, fterm] using
            (Finset.sum_sdiff (s₁ := ball k) (s₂ := ball (k + 1)) (f := fterm) hsub).symm
        -- Bound the increment `ball (k+1) \ ball k`.
        have hdiff :
            (∑ ρ ∈ ball (k + 1) \ ball k, fterm ρ)
              ≤ (2 * Ccount) * ((2 : ℝ) ^ (k + 1)) ^ ε := by
          let diff : Finset Z.Zero := ball (k + 1) \ ball k
          have hterm_le : ∀ ρ, ρ ∈ diff → fterm ρ ≤ (1 : ℝ) / (2 : ℝ) ^ k := by
            intro ρ hρ
            have hρ' : ρ ∈ ball (k + 1) ∧ ρ ∉ ball k := by
              simpa [diff] using (Finset.mem_sdiff.1 hρ)
            have hnot : ¬ ‖Z.z ρ‖ ≤ (2 : ℝ) ^ k := by
              intro hle
              have : ρ ∈ ball k := (mem_zerosBallFinset_iff Z h_z_ne_zero h_summable k ρ).2 hle
              exact hρ'.2 this
            have hk_pos : 0 < (2 : ℝ) ^ k := by positivity
            have hk_le_norm : (2 : ℝ) ^ k ≤ ‖Z.z ρ‖ := le_of_lt (lt_of_not_ge hnot)
            have := one_div_le_one_div_of_le hk_pos hk_le_norm
            simpa [fterm] using this
          have hsum_le_card :
              (∑ ρ ∈ diff, fterm ρ) ≤ (diff.card : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ k) := by
            have hsum_le : (∑ ρ ∈ diff, fterm ρ) ≤ ∑ ρ ∈ diff, (1 : ℝ) / (2 : ℝ) ^ k :=
              Finset.sum_le_sum hterm_le
            calc
              (∑ ρ ∈ diff, fterm ρ) ≤ ∑ ρ ∈ diff, (1 : ℝ) / (2 : ℝ) ^ k := hsum_le
              _ = (diff.card : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ k) := by
                    simp
          have hball_card : ((ball (k + 1)).card : ℝ) =
              (({ρ : Z.Zero | ‖Z.z ρ‖ ≤ (2 : ℝ) ^ (k + 1)} : Set Z.Zero).ncard : ℝ) := by
            exact_mod_cast (card_zerosBallFinset Z h_z_ne_zero h_summable (n := k + 1))
          have hRcount_le' : Rcount ≤ (2 : ℝ) ^ (k + 1) := by
            have hpow : (2 : ℝ) ^ n₀ ≤ (2 : ℝ) ^ (k + 1) :=
              pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_trans hk_ge (Nat.le_succ _))
            exact le_trans hRcount_le hpow
          have hcount_ball :
              (({ρ : Z.Zero | ‖Z.z ρ‖ ≤ (2 : ℝ) ^ (k + 1)} : Set Z.Zero).ncard : ℝ)
                ≤ Ccount * ((2 : ℝ) ^ (k + 1)) ^ ((1 : ℝ) + ε) :=
            hN_le ((2 : ℝ) ^ (k + 1)) hRcount_le'
          have hdiff_card_le :
              (diff.card : ℝ) ≤ Ccount * ((2 : ℝ) ^ (k + 1)) ^ ((1 : ℝ) + ε) := by
            have hcard_le_ball : (diff.card : ℝ) ≤ ((ball (k + 1)).card : ℝ) := by
              exact_mod_cast
                (Finset.card_le_card (show diff ⊆ ball (k + 1) from Finset.sdiff_subset))
            have hball_le :
                ((ball (k + 1)).card : ℝ) ≤ Ccount * ((2 : ℝ) ^ (k + 1)) ^ ((1 : ℝ) + ε) := by
              simpa [hball_card] using hcount_ball
            exact le_trans hcard_le_ball hball_le
          have hk_nonneg : 0 ≤ (1 : ℝ) / (2 : ℝ) ^ k := by positivity
          have hk_ne : (2 : ℝ) ^ k ≠ 0 := by
            have : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
            exact ne_of_gt this
          have hk1_pos : 0 < (2 : ℝ) ^ (k + 1) := by positivity
          have hrewrite :
              Ccount * ((2 : ℝ) ^ (k + 1)) ^ ((1 : ℝ) + ε) * ((1 : ℝ) / (2 : ℝ) ^ k)
                = (2 * Ccount) * ((2 : ℝ) ^ (k + 1)) ^ ε := by
            -- Expand `r^(1+ε)` and cancel `2^k`.
            calc
              Ccount * ((2 : ℝ) ^ (k + 1)) ^ ((1 : ℝ) + ε) * ((1 : ℝ) / (2 : ℝ) ^ k)
                  =
                    Ccount * (((2 : ℝ) ^ (k + 1)) * ((2 : ℝ) ^ (k + 1)) ^ ε) *
                      ((1 : ℝ) / (2 : ℝ) ^ k) := by
                      simp [Real.rpow_add hk1_pos, Real.rpow_one, mul_assoc]
              _ = Ccount * ((2 : ℝ) ^ (k + 1)) ^ ε * (((2 : ℝ) ^ (k + 1)) / ((2 : ℝ) ^ k)) := by
                      field_simp [hk_ne]
              _ = Ccount * ((2 : ℝ) ^ (k + 1)) ^ ε * (2 : ℝ) := by
                      have : ((2 : ℝ) ^ (k + 1)) / ((2 : ℝ) ^ k) = (2 : ℝ) := by
                        field_simp [hk_ne]
                        simp [pow_succ]
                      simp [this]
              _ = (2 * Ccount) * ((2 : ℝ) ^ (k + 1)) ^ ε := by ring
          -- Assemble.
          have hcalc :
              (∑ ρ ∈ diff, fterm ρ) ≤ (2 * Ccount) * ((2 : ℝ) ^ (k + 1)) ^ ε := by
            calc
              (∑ ρ ∈ diff, fterm ρ) ≤ (diff.card : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ k) := hsum_le_card
              _ ≤ (Ccount * ((2 : ℝ) ^ (k + 1)) ^ ((1 : ℝ) + ε)) * ((1 : ℝ) / (2 : ℝ) ^ k) := by
                    exact mul_le_mul_of_nonneg_right hdiff_card_le hk_nonneg
              _ = (2 * Ccount) * ((2 : ℝ) ^ (k + 1)) ^ ε := hrewrite
          simpa [diff] using hcalc
        -- Inductive inequality.
        have ih' : (∑ ρ ∈ ball k, fterm ρ) ≤ C * ((2 : ℝ) ^ k) ^ ε := by
          simpa [ball, fterm, k] using ih
        have hk_rpow : ((2 : ℝ) ^ (k + 1)) ^ ε = q * ((2 : ℝ) ^ k) ^ ε := by
          have hpos : 0 ≤ (2 : ℝ) ^ k := by positivity
          have : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ k * (2 : ℝ) := by
            simp [pow_succ]
          simpa [q, this, mul_assoc, mul_left_comm, mul_comm] using
            (Real.mul_rpow
              (x := (2 : ℝ) ^ k) (y := (2 : ℝ))
              hpos (by positivity : 0 ≤ (2 : ℝ)) (z := ε))
        have hC_rec : (2 * Ccount) * q + C ≤ C * q := by
          have hCtail_le_C : Ctail ≤ C := by
            simpa [C] using (le_add_of_nonneg_left (a := Ctail) (b := smallSum) hsmallSum_nonneg)
          have hmul_le : Ctail * (q - 1) ≤ C * (q - 1) :=
            mul_le_mul_of_nonneg_right hCtail_le_C (le_of_lt hq_sub_pos)
          have hmul_eq : Ctail * (q - 1) = (2 * Ccount) * q := by
            dsimp [Ctail]
            field_simp [hq_sub_ne]
          have hmain : (2 * Ccount) * q ≤ C * (q - 1) := by
            simpa [hmul_eq] using hmul_le
          have hmain_add : (2 * Ccount) * q + C ≤ C * (q - 1) + C := by
            simpa [add_comm, add_left_comm, add_assoc] using add_le_add_right hmain C
          calc
            (2 * Ccount) * q + C ≤ C * (q - 1) + C := hmain_add
            _ = C * q := by ring
        -- Finish the step.
        calc
          (∑ ρ ∈ ball (k + 1), fterm ρ)
              = (∑ ρ ∈ ball (k + 1) \ ball k, fterm ρ) + (∑ ρ ∈ ball k, fterm ρ) := hdecomp
          _ ≤ (2 * Ccount) * ((2 : ℝ) ^ (k + 1)) ^ ε + C * ((2 : ℝ) ^ k) ^ ε := by
                gcongr
          _ = ((2 * Ccount) * q + C) * ((2 : ℝ) ^ k) ^ ε := by
                simp [hk_rpow, mul_add, mul_assoc, mul_comm]
          _ ≤ (C * q) * ((2 : ℝ) ^ k) ^ ε := by
                gcongr
          _ = C * ((2 : ℝ) ^ (k + 1)) ^ ε := by
                simp [hk_rpow, mul_assoc]
  -- Specialize to `m = n - n₀`.
  simpa [hn_eq] using hmain (n - n₀)
end Hadamard.OrderOne
