-- Prove2me | solution 1 for RamanujanNested.deficitS_quadratic_lower_odd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:07:09.8558+00:00
-- url     : https://prove2.me/submissions/4d988e62-7f53-4bbd-adb4-d6e55a314dde

module
public import Mathlib
public import Definitions.hex_91.hex_80.Def_RamanujanNested_IdentityChainNthRoot
public import Theorems.hex_f8.hex_93.Thm_RamanujanNested_deficitS_growth_odd
section
namespace RamanujanNested
open Finset
open Filter Topology
private theorem shrinkFactor_nonneg {n : ℕ} (hn : 2 ≤ n) {N : ℝ} (hN : 2 ≤ N) :
    0 ≤ shrinkFactor n N := by
  unfold shrinkFactor
  have hNnpos : (0 : ℝ) < N ^ n + 1 := by positivity
  rw [le_sub_iff_add_le, zero_add, div_le_one hNnpos]
  have h2 : (2 : ℝ) ≤ N ^ n := by
    have h4 : (4 : ℝ) ≤ N ^ 2 := by nlinarith
    have hNn2 : N ^ 2 ≤ N ^ n := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ N) hn
    linarith
  linarith
private theorem quadS_step_odd {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) {N₀ M P : ℝ}
    (hN₀ : 2 ≤ N₀) (hM : 2 ≤ M)
    (ih : deficitS n N₀ * (M * (M - 1)) / (N₀ * (N₀ - 1)) * P ≤ deficitS n M) :
    deficitS n N₀ * ((M + 1) * M) / (N₀ * (N₀ - 1)) * (P * shrinkFactor n M) ≤
      deficitS n (M + 1) := by
  have hMpos : (0 : ℝ) < M - 1 := by linarith
  have hN0pos : (0 : ℝ) < N₀ * (N₀ - 1) := by nlinarith
  have hshrink_nonneg := shrinkFactor_nonneg hn hM
  have hratio_nonneg : (0 : ℝ) ≤ (M + 1) / (M - 1) * shrinkFactor n M :=
    mul_nonneg (by positivity) hshrink_nonneg
  have hgrow := deficitS_growth_odd hn hodd hM
  have hgrow' : deficitS n M * ((M + 1) / (M - 1) * shrinkFactor n M) ≤ deficitS n (M + 1) := by
    have heq : deficitS n M * ((M + 1) / (M - 1) * shrinkFactor n M) =
        (deficitS n M * (M + 1) * shrinkFactor n M) / (M - 1) := by
      have hMne : (M - 1 : ℝ) ≠ 0 := ne_of_gt hMpos
      field_simp
    rw [heq, div_le_iff₀ hMpos]
    exact hgrow
  have step : deficitS n N₀ * (M * (M - 1)) / (N₀ * (N₀ - 1)) * P *
      ((M + 1) / (M - 1) * shrinkFactor n M) ≤
      deficitS n M * ((M + 1) / (M - 1) * shrinkFactor n M) :=
    mul_le_mul_of_nonneg_right ih hratio_nonneg
  have eq1 : deficitS n N₀ * (M * (M - 1)) / (N₀ * (N₀ - 1)) * P *
      ((M + 1) / (M - 1) * shrinkFactor n M) =
      deficitS n N₀ * ((M + 1) * M) / (N₀ * (N₀ - 1)) * (P * shrinkFactor n M) := by
    have hMne : (M - 1 : ℝ) ≠ 0 := ne_of_gt hMpos
    have hN0ne : (N₀ * (N₀ - 1) : ℝ) ≠ 0 := ne_of_gt hN0pos
    field_simp
  rw [eq1] at step
  exact le_trans step hgrow'
end RamanujanNested
end

set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Finset
open Filter Topology
namespace RamanujanNested
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) {N₀ : ℝ}
    (hN₀ : 2 ≤ N₀) :
    ∀ j : ℕ, deficitS n N₀ * ((N₀ + (j : ℝ)) * (N₀ + (j : ℝ) - 1)) / (N₀ * (N₀ - 1)) *
        (∏ i ∈ range j, shrinkFactor n (N₀ + (i : ℝ))) ≤ deficitS n (N₀ + (j : ℝ)) := by
  have hC0pos : (0 : ℝ) < N₀ * (N₀ - 1) := by nlinarith
  intro j
  induction j with
  | zero =>
    simp only [Nat.cast_zero, add_zero, range_zero, Finset.prod_empty, mul_one]
    rw [mul_div_assoc, div_self (ne_of_gt hC0pos), mul_one]
  | succ m ih =>
    have hmnn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hNm : (2 : ℝ) ≤ N₀ + (m : ℝ) := by linarith
    have hstep := quadS_step_odd hn hodd hN₀ hNm ih
    have hcast : (N₀ + ((m + 1 : ℕ) : ℝ)) = (N₀ + (m : ℝ)) + 1 := by push_cast; ring
    have hprod_succ : ∏ i ∈ range (m + 1), shrinkFactor n (N₀ + (i : ℝ)) =
        (∏ i ∈ range m, shrinkFactor n (N₀ + (i : ℝ))) * shrinkFactor n (N₀ + (m : ℝ)) :=
      Finset.prod_range_succ _ m
    rw [hcast, hprod_succ]
    have hsimp : (N₀ + (m : ℝ)) + 1 - 1 = N₀ + (m : ℝ) := by ring
    rw [hsimp]
    exact hstep
end RamanujanNested
