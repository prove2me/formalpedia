-- Prove2me | solution 1 for SymBreakQGT.lemma_J_6
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-14T06:03:07.079417+00:00
-- url     : https://prove2.me/submissions/02f9ee2f-0209-4586-923d-4b9da15f7b79

import Mathlib

set_option linter.unusedVariables false in
theorem solution (m : ℕ) (μ y : Fin m → ℝ) (hμ : Antitone μ) (hy : Antitone y)
    (hsum : ∑ i, y i = ∑ i, μ i)
    (hpart : ∀ s : ℕ, 1 ≤ s → s < m →
      ∑ i ∈ Finset.univ.filter (fun i : Fin m => (i : ℕ) < s), y i ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin m => (i : ℕ) < s), μ i) :
    let μbar : ℝ := (∑ i, μ i) / m
    ∀ i, |y i - μbar| ≤ ⨆ j, |μ j - μbar| := by
  -- Only the order of y is needed for the two endpoint comparisons.
  intro b i
  have hm0 : 0 < m := Nat.zero_lt_of_lt i.isLt
  let lo : Fin m := ⟨0, by omega⟩
  let hi : Fin m := ⟨m-1, by omega⟩
  have hmax : y i ≤ μ lo := by
    apply (hy (show lo ≤ i by exact Nat.zero_le _)).trans
    by_cases hm : m = 1
    · subst m
      simpa [lo] using hsum.le
    have hf : Finset.univ.filter (fun i : Fin m => (i : ℕ) < 1) = {lo} := by
      ext j
      simp [lo, Fin.ext_iff]
    have h := hpart 1 le_rfl (by omega)
    simpa only [hf, Finset.sum_singleton] using h
  have hmin : μ hi ≤ y i := by
    apply le_trans _ (hy (show i ≤ hi by change i.val ≤ m-1; omega))
    by_cases hm : m = 1
    · subst m
      simpa [hi] using hsum.ge
    have hf : Finset.univ.filter (fun i : Fin m => (i : ℕ) < m-1) = Finset.univ.erase hi := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true,
        ne_eq, Fin.ext_iff, hi]
      omega
    have h := hpart (m-1) (by omega) (by omega)
    rw [hf, Finset.sum_erase_eq_sub (Finset.mem_univ hi),
      Finset.sum_erase_eq_sub (Finset.mem_univ hi), hsum] at h
    exact (sub_le_sub_iff_left _).mp h
  have hbound (j : Fin m) : |μ j - b| ≤ ⨆ k, |μ k - b| :=
    le_ciSup (Set.finite_range (fun k => |μ k - b|)).bddAbove j
  exact abs_le.mpr ⟨by linarith [(abs_le.mp (hbound hi)).1],
    by linarith [(abs_le.mp (hbound lo)).2]⟩
