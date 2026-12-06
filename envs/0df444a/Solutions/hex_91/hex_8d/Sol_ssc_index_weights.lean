-- Prove2me | solution 1 for ssc_index_weights
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:49.417894+00:00
-- url     : https://prove2.me/submissions/5f795a36-e4a6-4710-ad5a-914ed91e07d3

import Definitions.hex_9e.hex_cb.Def_SscFamilies
import Mathlib.Combinatorics.Colex
private def revIndex {m : ℕ} (i : Fin m) : ℕ := m - 1 - i.val

private theorem revIndex_inj {m : ℕ} : Function.Injective (@revIndex m) := by
  intro i j h
  apply Fin.ext
  unfold revIndex at h
  omega

private def digits {m : ℕ} (S : Finset (Fin m)) := S.image revIndex

private theorem bitsSum {m : ℕ} (S : Finset (Fin m)) :
    (digits S).sum (fun j => 2^j) = S.sum (fun i => 2^(revIndex i)) := by
  exact Finset.sum_image (fun _ _ _ _ h => revIndex_inj h)

private theorem bitsSmall {m : ℕ} (S : Finset (Fin m)) :
    (digits S).sum (fun j => 2^j) < 2^m := by
  apply Nat.geomSum_lt (by decide : 2 ≤ 2)
  intro j hj
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
  have := i.isLt
  unfold revIndex
  omega

private theorem splitWeight {m : ℕ} (S : Finset (Fin m)) :
    S.sum Ssc.indexWeight + (digits S).sum (fun j => 2^j) = S.card * 2^m := by
  rw [bitsSum, ← Finset.sum_add_distrib]
  calc
    _ = S.sum (fun _ => 2 ^ m) := by
      apply Finset.sum_congr rfl
      intro i _
      exact Nat.sub_add_cancel (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show revIndex i ≤ m from by unfold revIndex; omega))
    _ = _ := by simp

private theorem lighterOfSmaller {m : ℕ} {S T : Finset (Fin m)} (h : S.card < T.card) :
    S.sum Ssc.indexWeight < T.sum Ssc.indexWeight := by
  have lower := Nat.mul_le_mul_right (2^m) (show S.card+1 ≤ T.card from h)
  rw [Nat.add_mul, one_mul] at lower
  have := splitWeight S
  have := splitWeight T
  have := bitsSmall T
  omega

theorem solution (m : ℕ) :
    Function.Injective (fun S : Finset (Fin m) => S.sum Ssc.indexWeight) ∧
    ∀ S T : Finset (Fin m), S.card < T.card → S.sum Ssc.indexWeight < T.sum Ssc.indexWeight := by
  refine ⟨?_, fun _ _ h => lighterOfSmaller h⟩
  intro S T heq
  change S.sum Ssc.indexWeight = T.sum Ssc.indexWeight at heq
  have hcard : S.card = T.card := by
    rcases lt_trichotomy S.card T.card with h | h | h
    · exact (ne_of_lt (lighterOfSmaller h) heq).elim
    · exact h
    · exact (ne_of_lt (lighterOfSmaller h) heq.symm).elim
  have hs := splitWeight S
  have ht := splitWeight T
  rw [heq, hcard] at hs
  have hdigits : digits S = digits T := Finset.geomSum_injective (by decide : 2 ≤ 2)
    (Nat.add_left_cancel (hs.trans ht.symm))
  exact (Finset.image_injective revIndex_inj) hdigits
