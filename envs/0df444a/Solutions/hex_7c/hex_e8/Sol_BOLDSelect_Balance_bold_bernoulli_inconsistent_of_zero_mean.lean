-- Prove2me | solution 1 for BOLDSelect.Balance.bold_bernoulli_inconsistent_of_zero_mean
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T19:17:23.200084+00:00
-- url     : https://prove2.me/submissions/e565270f-f9a5-461a-a44f-dc8666b730c1

import Theorems.hex_91.hex_73.Thm_BOLDSelect_Balance_bold_bernoulli_never_resamples_zero_mean

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

lemma bz_sampleCount_succ {M : ℕ} (xs : ℕ → Fin M) (n : ℕ) (x : Fin M) :
    sampleCount xs (n + 1) x = sampleCount xs n x + if xs n = x then 1 else 0 := by
  unfold sampleCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

lemma bz_sampleMean_eq {M : ℕ} (θ0 : Fin M → ℝ) (w : Fin M → ℕ → ℝ) (xs : ℕ → Fin M)
    (n m : ℕ) (z : Fin M) (h : sampleCount xs n z = sampleCount xs m z) :
    sampleMean θ0 w xs n z = sampleMean θ0 w xs m z := by
  unfold sampleMean; rw [h]

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ}
    (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (θ0 : Fin M → ℝ) (w : Fin M → ℕ → ℝ) (xs : ℕ → Fin M) (hxs : IsBOLD Fam θ0 w xs)
    (z : Fin M) (n0 : ℕ) (hNz : 0 < sampleCount xs n0 z) (hθz : sampleMean θ0 w xs n0 z = 0)
    (hrest : ∀ n, n0 ≤ n → ∃ b : Fin M, argmaxSet (sampleMean θ0 w xs n) = {b} ∧
      (0 < sampleMean θ0 w xs n b ∧ sampleMean θ0 w xs n b < 1) ∧ ∃ y : Fin M, y ≠ b ∧
        gammaRate Fam (sampleCount xs n) (sampleMean θ0 w xs n) b y ≠ ⊤) :
    (∀ n, n0 ≤ n → sampleCount xs n z = sampleCount xs n0 z) ∧
      ¬ Tendsto (fun n => sampleCount xs n z) atTop atTop := by
  have hfreeze : ∀ n, n0 ≤ n → sampleCount xs n z = sampleCount xs n0 z := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      obtain ⟨b, hb, hθb, y, hyb, hy⟩ := hrest n hn
      have hθzn : sampleMean θ0 w xs n z = 0 := by
        rw [bz_sampleMean_eq θ0 w xs n n0 z ih]; exact hθz
      have hzb : z ≠ b := by
        rintro rfl; rw [hθzn] at hθb; exact lt_irrefl _ hθb.1
      have hne := bold_bernoulli_never_resamples_zero_mean Fam hFam (sampleCount xs n)
        (sampleMean θ0 w xs n) b z y hb hθb hzb hθzn (by rw [ih]; exact hNz) hyb hy (xs n) (hxs n)
      rw [bz_sampleCount_succ, if_neg hne, add_zero, ih]
  refine ⟨hfreeze, fun ht => ?_⟩
  obtain ⟨n, hn⟩ := eventually_atTop.1 (ht.eventually_gt_atTop (sampleCount xs n0 z))
  have h1 := hn (max n n0) (le_max_left _ _)
  rw [hfreeze _ (le_max_right _ _)] at h1
  exact lt_irrefl _ h1


