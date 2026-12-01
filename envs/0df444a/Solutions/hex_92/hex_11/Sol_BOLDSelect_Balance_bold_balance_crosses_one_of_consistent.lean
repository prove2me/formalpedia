-- Prove2me | solution 1 for BOLDSelect.Balance.bold_balance_crosses_one_of_consistent
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T23:51:25.538318+00:00
-- url     : https://prove2.me/submissions/f44de878-604f-436d-96c9-21d1229940ab

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions
import Theorems.hex_f0.hex_c6.Thm_BOLDSelect_Balance_sampleMean_tendsto
import Theorems.hex_ac.hex_94.Thm_BOLDSelect_Balance_argmaxSet_eventually_singleton

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
open BOLDSelect.Balance

theorem solution
    {M : ℕ} (hM : 2 < M)
    (Fam : Fin M → ℝ → Measure ℝ) (μ : Fin M → ℝ)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (w : Fin M → ℕ → ℝ)
    (hLLN : ∀ x, Tendsto (fun k : ℕ => (∑ j ∈ Finset.range k, w x j) / (k : ℝ)) atTop
      (𝓝 (μ x)))
    (θ0 : Fin M → ℝ) (xs : ℕ → Fin M)
    (hxs : IsBOLD Fam θ0 w xs)
    (hcons : ∀ x : Fin M, Tendsto (fun n => sampleCount xs n x) atTop atTop) :
    (∃ᶠ n in atTop, xs n = xstar ∧
        1 < balanceSum Fam (sampleCount xs n) (sampleMean θ0 w xs n) xstar) ∧
      ∃ᶠ n in atTop, xs n ≠ xstar ∧
        ¬ 1 < balanceSum Fam (sampleCount xs n) (sampleMean θ0 w xs n) xstar := by
  have hlim : ∀ x, Tendsto (fun n => sampleMean θ0 w xs n x) atTop (𝓝 (μ x)) := fun x =>
    sampleMean_tendsto θ0 w xs x (μ x) (hLLN x) (hcons x)
  have harg := argmaxSet_eventually_singleton (fun n => sampleMean θ0 w xs n) μ hlim xstar hxstar
  have hsucc : ∀ n x, sampleCount xs (n + 1) x =
      sampleCount xs n x + if xs n = x then 1 else 0 := by
    intro n x
    unfold sampleCount
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp)]
    · simp
  -- an alternative whose sample size diverges is sampled infinitely often
  have hfreq : ∀ x, ∃ᶠ n in atTop, xs n = x := by
    intro x
    by_contra h
    rw [not_frequently] at h
    obtain ⟨n0, hn0⟩ := eventually_atTop.1 h
    have hconst : ∀ n ≥ n0, sampleCount xs n x ≤ sampleCount xs n0 x := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact le_rfl
      | succ n hn ih => rw [hsucc, if_neg (hn0 n hn)]; simpa using ih
    obtain ⟨n, hn⟩ := eventually_atTop.1 ((hcons x).eventually_gt_atTop (sampleCount xs n0 x))
    exact absurd (hconst (max n n0) (le_max_right _ _)) (not_le.2 (hn _ (le_max_left _ _)))
  obtain ⟨y, hy⟩ : ∃ y : Fin M, y ≠ xstar := by
    by_cases h : xstar = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by rw [h]; simp [Fin.ext_iff]⟩
    · exact ⟨⟨0, by omega⟩, fun h' => h h'.symm⟩
  constructor
  · refine ((hfreq xstar).and_eventually harg).mono fun n ⟨hx, ha⟩ => ⟨hx, ?_⟩
    by_contra hb
    exact (((hxs n).2 xstar ha).2 hb).1 hx
  · refine ((hfreq y).and_eventually harg).mono fun n ⟨hx, ha⟩ => ⟨hx ▸ hy, ?_⟩
    intro hb
    exact hy (hx ▸ ((hxs n).2 xstar ha).1 hb)

