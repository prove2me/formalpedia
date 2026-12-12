-- Prove2me | solution 1 for UnconditionalPebbling.natSum_le_of_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:58:02.311371+00:00
-- url     : https://prove2.me/submissions/680516ed-9dbd-475b-8ea9-3df6c2c8376f

import Definitions.hex_c1.hex_db.Def_UnconditionalPebblingCore_8EJRFV

open UnconditionalPebbling

theorem solution {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i ≤ g i) :
    natSum n f ≤ natSum n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [natSum]
    exact Nat.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))
