-- Prove2me | solution 1 for Besicovitch.Example.tendsto_zero_of_recursive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:15:27.493163+00:00
-- url     : https://prove2.me/submissions/9fc50b8b-af99-4b13-9924-cae00518ffb3

module
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SumOverResidueClass
public import Definitions.hex_eb.hex_07.Def_Besicovitch_Example_Recursion
public import Theorems.hex_84.hex_91.Thm_Besicovitch_Example_le_prod_mul_add_sum_of_recursive
public import Theorems.hex_27.hex_49.Thm_Besicovitch_Example_prod_one_sub_le_exp_neg_sum
public import Theorems.hex_31.hex_30.Thm_Besicovitch_Example_tendsto_sum_Ioc_atTop

set_option autoImplicit false
@[expose] public section
public section
open Filter Finset Topology
open Besicovitch Besicovitch.Example
variable {u a e : ℕ → ℝ}
namespace Besicovitch.Example
theorem _root_.solution (hu : ∀ n, 0 ≤ u n) (ha : ∀ n, 0 ≤ a n)
    (ha1 : ∀ n, a n ≤ 1)
    (he : ∀ n, 0 ≤ e n) (hasum : Tendsto (fun n ↦ ∑ k ∈ range n, a k) atTop atTop)
    (hesum : Summable e)
    (h : ∀ n, u (n + 1) ≤ (1 - a (n + 1)) * u n + e (n + 1)) :
    Tendsto u atTop (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun b hb ↦ Eventually.of_forall fun n ↦ hb.trans_le (hu n), fun ε hε ↦ ?_⟩
  -- choose `N` with the tail of `e` from `N` on at most `ε / 2`
  obtain ⟨N, hN⟩ : ∃ N, ∑' k, e (k + N) ≤ ε / 2 :=
    ((tendsto_sum_nat_add e).eventually (ge_mem_nhds (half_pos hε))).exists
  -- the product from `N` on decays to zero
  have hprod : Tendsto (fun n ↦ ∏ k ∈ Ioc N n, (1 - a k)) atTop (𝓝 0) := by
    have hexp : Tendsto (fun n ↦ Real.exp (-∑ k ∈ Ioc N n, a k)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_sum_Ioc_atTop ha hasum N))
    exact squeeze_zero (fun n ↦ prod_nonneg fun k _ ↦ by linarith [ha1 k])
      (fun n ↦ prod_one_sub_le_exp_neg_sum ha1 _) hexp
  -- the tail of `e` over `Ioc N n` is at most the tail sum from `N`
  have htail : ∀ n, ∑ k ∈ Ioc N n, e k ≤ ∑' k, e (k + N) := by
    intro n
    have hsub : Ioc N n ⊆ (range (n + 1)).image (· + N) := by
      intro k hk
      rw [Finset.mem_Ioc] at hk
      exact Finset.mem_image.mpr ⟨k - N, Finset.mem_range.mpr (by omega), by omega⟩
    calc ∑ k ∈ Ioc N n, e k ≤ ∑ k ∈ (range (n + 1)).image (· + N), e k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ he k
      _ = ∑ k ∈ range (n + 1), e (k + N) :=
          Finset.sum_image fun _ _ _ _ hxy ↦ by omega
      _ ≤ ∑' k, e (k + N) :=
          Summable.sum_le_tsum _ (fun k _ ↦ he _) ((summable_nat_add_iff N).mpr hesum)
  -- combine
  have hbound := le_prod_mul_add_sum_of_recursive hu ha ha1 he h N
  have hsmall : ∀ᶠ n in atTop, (∏ k ∈ Ioc N n, (1 - a k)) * u N < ε / 2 := by
    rcases (hu N).eq_or_lt with hN0 | hN0
    · exact Eventually.of_forall fun n ↦ by rw [← hN0, mul_zero]; exact half_pos hε
    · have := hprod.eventually (gt_mem_nhds (div_pos (half_pos hε) hN0))
      exact this.mono fun n hn ↦ by rwa [lt_div_iff₀ hN0] at hn
  filter_upwards [hsmall, eventually_ge_atTop N] with n hn hNn
  calc u n ≤ (∏ k ∈ Ioc N n, (1 - a k)) * u N + ∑ k ∈ Ioc N n, e k := hbound n hNn
    _ < ε / 2 + ε / 2 := by linarith [htail n]
    _ = ε := by ring
end Besicovitch.Example
