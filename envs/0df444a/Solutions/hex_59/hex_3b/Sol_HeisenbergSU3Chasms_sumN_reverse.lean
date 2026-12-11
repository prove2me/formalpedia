-- Prove2me | solution 1 for HeisenbergSU3Chasms.sumN_reverse
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T09:02:28.551952+00:00
-- url     : https://prove2.me/submissions/872a8196-2a13-4366-becf-6c59d0463e16

import Mathlib
import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6

open HeisenbergSU3Chasms

theorem solution (m : Nat) (f : Nat → Rat) :
    sumN m (fun i => f (m - 1 - i)) = sumN m f := by
  have front : ∀ (k : Nat) (f : Nat → Rat), sumN (k + 1) f = f 0 + sumN k (fun i => f (i + 1)) := by
    intro k f
    induction k with
    | zero => simp [sumN]
    | succ k ih => rw [sumN, ih]; simp only [sumN]; ring
  have gen : ∀ (m : Nat) (f : Nat → Rat), sumN m (fun i => f (m - 1 - i)) = sumN m f := by
    intro m
    induction m with
    | zero => intro f; simp [sumN]
    | succ k ih =>
      intro f
      rw [front k]
      have h := ih (fun i => f (i))
      have e : sumN (k+1) f = sumN k f + f k := rfl
      rw [e]
      have : sumN k (fun i => f (k + 1 - 1 - (i + 1) + 1 - 1 + 0)) = sumN k (fun i => f (k - 1 - i)) := by
        congr 1; funext i; congr 1; omega
      have h2 : f (k + 1 - 1 - 0) = f k := by simp
      simp only [h2]
      have h3 : sumN k (fun i => f (k + 1 - 1 - (i + 1))) = sumN k (fun i => f (k - 1 - i)) := by
        congr 1; funext i; congr 1; omega
      rw [h3, h]; ring
  exact gen m f
