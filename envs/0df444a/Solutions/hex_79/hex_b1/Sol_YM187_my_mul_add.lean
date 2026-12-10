-- Prove2me | solution 1 for YM187.my_mul_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:30:36.148777+00:00
-- url     : https://prove2.me/submissions/b140a71b-7c9d-4e46-be6e-105ee9cbb54b

import Theorems.hex_7a.hex_46.Thm_YM187_my_add_assoc

open YM187

theorem solution : ∀ a b c : Nat, a * (b + c) = a * b + a * c
  | _, _, 0 => rfl
  | a, b, c + 1 =>
    Eq.trans (congrArg (· + a) (solution a b c))
      (my_add_assoc (a * b) (a * c) a)
