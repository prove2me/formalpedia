-- Prove2me | solution 1 for HKOT23.GKKT.pls_threshold_le_error
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T10:19:33.018164+00:00
-- url     : https://prove2.me/submissions/7bf5a388-c26b-4e8d-869a-a97f5f5d5696

import Mathlib
set_option autoImplicit false
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT

theorem solution {I : Type*} [Fintype I]
    (eigenvalues diagonal : I → ℝ) (x η : ℝ)
    (hdiag : ∀ i, 0 ≤ diagonal i) (htrace : ∑ i, diagonal i=1)
    (hroot : ∑ i, max 0 (eigenvalues i-x)=1)
    (herror : ∀ i, eigenvalues i-diagonal i ≤ η) : x ≤ η := by
  classical
  by_contra h
  have hηx : η < x := lt_of_not_ge h
  have hex : ∃ i, 0 < max 0 (eigenvalues i-x) := by
    by_contra hall
    push Not at hall
    have he := Finset.sum_nonpos (s := Finset.univ) (fun i _ => hall i)
    rw [hroot] at he
    norm_num at he
  obtain ⟨i,hi⟩ := hex
  have hsum : (∑ j, max 0 (eigenvalues j-x)) < ∑ j, diagonal j := by
    apply Finset.sum_lt_sum
    · intro j _
      apply max_le (hdiag j)
      linarith [herror j]
    · refine ⟨i,Finset.mem_univ i,?_⟩
      have hipos : 0 < eigenvalues i-x := by
        simpa only [lt_max_iff,lt_self_iff_false,false_or] using hi
      rw [max_eq_right hipos.le]
      linarith [herror i]
  rw [hroot,htrace] at hsum
  exact lt_irrefl _ hsum
