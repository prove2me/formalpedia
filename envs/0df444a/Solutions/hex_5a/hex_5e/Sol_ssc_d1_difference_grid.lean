-- Prove2me | solution 1 for ssc_d1_difference_grid
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:34.707853+00:00
-- url     : https://prove2.me/submissions/2fad3986-aaf3-4662-9ea9-d45e1a112a2c

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic


theorem solution {R : Type} [CommMonoid R] (a : ℕ) (t : ZMod (2^(a+1)))
    (weight : ZMod (2^(a+1)) → R) :
    (Finset.univ.erase t).prod (fun q => weight (t-q)) = (Finset.univ.erase 0).prod weight := by
  classical
  apply Finset.prod_bij (fun q _ => t-q)
  · intro q hq
    exact Finset.mem_erase.mpr ⟨sub_ne_zero.mpr (Finset.mem_erase.mp hq).1.symm, Finset.mem_univ _⟩
  · intro q hq r hr eq
    exact sub_right_inj.mp eq
  · intro r hr
    refine ⟨t-r, Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩, by simp⟩
    have : r ≠ 0 := (Finset.mem_erase.mp hr).1
    exact fun eq => this ((sub_eq_self.mp eq))
  · intros
    rfl
