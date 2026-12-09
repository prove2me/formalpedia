-- Prove2me | solution 1 for YM197.succ_mul_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:54:33.327456+00:00
-- url     : https://prove2.me/submissions/821053d4-e0f2-4132-9936-9b9cfcf79066

import Theorems.hex_38.hex_5e.Thm_YM197_add_assoc_z
import Theorems.hex_51.hex_70.Thm_YM197_add_comm_z
import Theorems.hex_27.hex_06.Thm_YM197_add_succ_z

open YM197

theorem solution : (a b : Nat) -> Nat.succ a * b = a * b + b
  | _, 0 => rfl
  | a, Nat.succ b =>
      Eq.trans
        (congrArg (fun x => x + Nat.succ a) (solution a b))
        (Eq.trans
          (add_succ_z (a * b + b) a)
          (Eq.trans
            (congrArg Nat.succ
              (Eq.trans (add_assoc_z (a * b) b a)
                (Eq.trans (congrArg (fun x => a * b + x) (add_comm_z b a))
                  (Eq.symm (add_assoc_z (a * b) a b)))))
            (Eq.symm (add_succ_z (a * b + a) b))))
