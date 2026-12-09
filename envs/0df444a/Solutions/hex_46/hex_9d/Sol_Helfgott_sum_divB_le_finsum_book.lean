-- Prove2me | solution 1 for Helfgott.sum_divB_le_finsum_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-09T09:15:03.542022+00:00
-- url     : https://prove2.me/submissions/685ae856-077c-4047-ae6b-9976338f100d

import Mathlib
import Definitions.hex_5a.hex_59.Def_Helfgott_ZeroRect
import Theorems.hex_da.hex_be.Thm_Helfgott_divB_eq_of_mem_book
open Complex Metric

open Helfgott in
theorem solution {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c c' : ℂ} {R r' : ℝ}
    (S : Finset ℂ) (hS : ∀ u ∈ S, u ∈ Metric.closedBall c R ∧ u ∈ Metric.closedBall c' |r'|) :
    ((∑ u ∈ S, (divB f c R u).toNat : ℕ) : ℝ) ≤
      ((∑ᶠ u, MeromorphicOn.divisor f (Metric.closedBall c' |r'|) u : ℤ) : ℝ) := by
  set D := MeromorphicOn.divisor f (Metric.closedBall c' |r'|)
  have hfa : AnalyticOnNhd ℂ f (Metric.closedBall c' |r'|) := fun z _ => hf.analyticAt z
  have hDnn : ∀ u, 0 ≤ D u := fun u => (MeromorphicOn.AnalyticOnNhd.divisor_nonneg hfa) u
  have hfin : D.support.Finite := D.finiteSupport (isCompact_closedBall c' |r'|)
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) (by simp)]
  push_cast
  have e : ∀ u ∈ S, ((divB f c R u).toNat : ℝ) = (D u : ℝ) := by
    intro u hu
    rw [Helfgott.divB_eq_of_mem_book hf (hS u hu).1 (hS u hu).2]
    exact_mod_cast Int.toNat_of_nonneg (hDnn u)
  rw [Finset.sum_congr rfl e]
  have h1 : ∑ u ∈ S, (D u : ℝ) = ∑ u ∈ S.filter (fun u => D u ≠ 0), (D u : ℝ) := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun u _ => by split_ifs with h <;> simp_all
  rw [h1]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) fun u _ _ => by exact_mod_cast hDnn u
  rw [Finset.mem_filter] at hu
  rw [Set.Finite.mem_toFinset, Function.mem_support]; exact hu.2
