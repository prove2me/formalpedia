-- Prove2me | solution 1 for SpectralRankLambda2.schur_zero_turan_even_odd_all_k
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:14:26.878462+00:00
-- url     : https://prove2.me/submissions/0bfe3dd2-6281-495c-8968-0a6df0343b8f

import Definitions.hex_46.hex_16.Def_SpectralRankLambda2Sharp_9EFB35

open SpectralRankLambda2

theorem solution (k a m : Nat) (hk : 2 ≤ k) :
    let nEven := 2 * k * a + 1
    let lEven := (k - 1) * a
    let nOdd := k * (k * m) + (k + 1) * ((k - 1) * m) + 1
    let lOdd := k * (k - 1) * m
    2 * k * lEven = (k - 1) * (nEven - 1) ∧
    (k - 1) * (k * m) = k * ((k - 1) * m) ∧
    nOdd - 1 = (2 * k * k - 1) * m ∧
    (2 * k * k - 1) * lOdd = k * (k - 1) * (nOdd - 1) := by
  intro nEven lEven nOdd lOdd
  have hk1 : k = (k - 1) + 1 := by omega
  have hk2' : k + 1 = (k - 1) + 2 := by omega
  have hOddN : k * (k * m) + (k + 1) * ((k - 1) * m) = (2 * k * k - 1) * m := by
    have hdiff : (k + 1) * (k - 1) + 1 = k * k := by
      calc
        (k + 1) * (k - 1) + 1
            = ((k - 1) + 2) * (k - 1) + 1 := by rw [hk2']
        _ = (k - 1) * (k - 1) + 2 * (k - 1) + 1 := by rw [Nat.add_mul]
        _ = ((k - 1) + 1) * ((k - 1) + 1) := by
              simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
              omega
        _ = k * k := by rw [← hk1]
    have hk2 : 1 ≤ k * k := Nat.mul_pos (by omega) (by omega)
    have hsum : k * k + (k + 1) * (k - 1) = 2 * k * k - 1 := by
      have : 2 * k * k = k * k + k * k := by
        calc 2 * k * k = (1 + 1) * (k * k) := by ac_rfl
          _ = k * k + k * k := by rw [Nat.add_mul, Nat.one_mul]
      omega
    calc
      k * (k * m) + (k + 1) * ((k - 1) * m)
          = (k * k) * m + ((k + 1) * (k - 1)) * m := by ac_rfl
      _ = (k * k + (k + 1) * (k - 1)) * m := (Nat.add_mul _ _ _).symm
      _ = (2 * k * k - 1) * m := by rw [hsum]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show 2 * k * ((k - 1) * a) = (k - 1) * (2 * k * a + 1 - 1)
    simp only [Nat.add_sub_cancel]; ac_rfl
  · ac_rfl
  · show k * (k * m) + (k + 1) * ((k - 1) * m) + 1 - 1 = (2 * k * k - 1) * m
    simp only [Nat.add_sub_cancel]; exact hOddN
  · show (2 * k * k - 1) * (k * (k - 1) * m) = k * (k - 1) * (nOdd - 1)
    have hn : nOdd - 1 = (2 * k * k - 1) * m := by
      show k * (k * m) + (k + 1) * ((k - 1) * m) + 1 - 1 = (2 * k * k - 1) * m
      simp only [Nat.add_sub_cancel]; exact hOddN
    rw [hn]; ac_rfl
