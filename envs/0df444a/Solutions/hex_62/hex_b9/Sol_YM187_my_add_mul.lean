-- Prove2me | solution 1 for YM187.my_add_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:30:19.55447+00:00
-- url     : https://prove2.me/submissions/3c827b5d-6f5d-4a73-8b81-62b47e74cc56

import Theorems.hex_7a.hex_46.Thm_YM187_my_add_assoc
import Theorems.hex_4b.hex_95.Thm_YM187_my_add_comm

open YM187

theorem solution : ∀ a b c : Nat, (a + b) * c = a * c + b * c
  | _, _, 0 => rfl
  | a, b, c + 1 =>
    Eq.trans (congrArg (· + (a + b)) (solution a b c))
      (Eq.trans (my_add_assoc (a * c) (b * c) (a + b))
        (Eq.trans (congrArg (a * c + ·)
          (Eq.trans (Eq.symm (my_add_assoc (b * c) a b))
            (Eq.trans (congrArg (· + b) (my_add_comm (b * c) a))
              (my_add_assoc a (b * c) b))))
          (Eq.symm (my_add_assoc (a * c) a (b * c + b)))))
