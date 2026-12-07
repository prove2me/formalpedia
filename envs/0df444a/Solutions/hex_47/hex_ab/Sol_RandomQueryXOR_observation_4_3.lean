-- Prove2me | solution 1 for RandomQueryXOR.observation_4_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T16:27:19.239881+00:00
-- url     : https://prove2.me/submissions/08150126-c71f-44fa-8f1c-415b5771bf5c

import Mathlib
import Definitions.hex_3b.hex_e8.Def_RandomQueryXOR_sens
import Definitions.hex_13.hex_f5.Def_RandomQueryXOR_xorLift
import Definitions.hex_ff.hex_24.Def_RandomQueryXOR_hardDist

set_option synthInstance.maxSize 2048

open WildeQIT RandomQueryXOR

theorem obs43_pairs {n : ℕ} (f : (Fin n → Bool) → Bool) (xs u : Fin n → Bool) (i : Fin n) :
    xor (hardY f xs u (pairFst i)) (hardY f xs u (pairSnd i)) = xs i := by
  have h1 : (⟨(pairFst i).val / 2, by omega⟩ : Fin n) = i := by
    ext; simp [pairFst]
  have h2 : (⟨(pairSnd i).val / 2, by omega⟩ : Fin n) = i := by
    ext; simp only [pairSnd]; omega
  unfold hardY
  rw [h1, h2]
  by_cases hi : i ∈ sensZeros f xs
  · have : xs i = false := (Finset.mem_filter.mp hi).2.1
    simp [hi, this]
  · have e1 : (pairFst i).val % 2 = 0 := by simp [pairFst]
    have e2 : (pairSnd i).val % 2 = 1 := by simp only [pairSnd]; omega
    simp [hi, e1, e2]

theorem obs43_flip {n : ℕ} (f : (Fin n → Bool) → Bool) (xs u : Fin n → Bool) (i : Fin n)
    (hi : i ∈ sensZeros f xs) (j : Fin (2 * n)) (hj : j = pairFst i ∨ j = pairSnd i) :
    xorLift f (flip (hardY f xs u) j) = !f xs := by
  have hsz := (Finset.mem_filter.mp hi).2
  have hfx : f (flip xs i) = !f xs := by
    cases h : f xs <;> cases h' : f (flip xs i) <;> simp_all
  rw [← hfx]
  unfold xorLift
  congr 1
  funext k
  have hfs : pairFst i ≠ pairSnd i := by
    intro h; have := congrArg Fin.val h; simp [pairFst, pairSnd] at this
  by_cases hk : k = i
  · subst hk
    have := obs43_pairs f xs u k
    rcases hj with rfl | rfl
    · simp [RandomQueryXOR.flip, Function.update_of_ne hfs.symm, hsz.1] at this ⊢
      revert this; cases hardY f xs u (pairFst k) <;> cases hardY f xs u (pairSnd k) <;> simp
    · simp [RandomQueryXOR.flip, Function.update_of_ne hfs, hsz.1] at this ⊢
      revert this; cases hardY f xs u (pairFst k) <;> cases hardY f xs u (pairSnd k) <;> simp
  · have hne1 : pairFst k ≠ j := by
      rcases hj with rfl | rfl <;> intro h <;> have := congrArg Fin.val h <;>
        simp [pairFst, pairSnd] at this <;> exact hk (Fin.ext (by omega))
    have hne2 : pairSnd k ≠ j := by
      rcases hj with rfl | rfl <;> intro h <;> have := congrArg Fin.val h <;>
        simp [pairFst, pairSnd] at this <;> exact hk (Fin.ext (by omega))
    simp only [RandomQueryXOR.flip, Function.update_of_ne hne1, Function.update_of_ne hne2,
      Function.update_of_ne hk]
    exact obs43_pairs f xs u k

theorem solution {n : ℕ} (f : (Fin n → Bool) → Bool) (xs : Fin n → Bool)
    (y : Fin (2 * n) → Bool) (hy : 0 < (hardDist f xs).prob y) :
    xorLift f y = f xs ∧
      ∀ i ∈ sensZeros f xs,
        xorLift f (flip y (pairSnd i)) = !f xs ∧ xorLift f (flip y (pairFst i)) = !f xs := by
  obtain ⟨u, hu, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hy)
  have hu' : hardY f xs u = y := (Finset.mem_filter.mp hu).2
  subst hu'
  refine ⟨?_, fun i hi => ⟨obs43_flip f xs u i hi _ (Or.inr rfl), obs43_flip f xs u i hi _ (Or.inl rfl)⟩⟩
  unfold xorLift
  congr 1
  funext i
  exact obs43_pairs f xs u i
