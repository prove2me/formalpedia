-- Prove2me | solution 1 for YM228.succ_mul_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:19:56.153373+00:00
-- url     : https://prove2.me/submissions/5327ee05-4e78-4d63-9a4e-b368ac24e898

import Theorems.hex_cc.hex_a6.Thm_YM228_add_assoc_z
import Theorems.hex_5f.hex_81.Thm_YM228_add_comm_z

open YM228

theorem solution (a : Nat) : ∀ b : Nat, (a + 1) * b = a * b + b
  | 0 => rfl
  | b + 1 => by
    have ih := solution a b
    have h1 : (a + 1) * (b + 1) = (a + 1) * b + (a + 1) := rfl
    have h2 : a * (b + 1) + (b + 1) = (a * b + a) + (b + 1) := rfl
    have h3 : (a * b + b) + (a + 1) = ((a * b + b) + a) + 1 := (add_assoc_z (a * b + b) a 1).symm
    have h4 : (a * b + b) + a = (a * b + a) + b :=
      Eq.trans (add_assoc_z (a * b) b a)
        (Eq.trans (congrArg (a * b + ·) (add_comm_z b a)) (add_assoc_z (a * b) a b).symm)
    have h5 : ((a * b + a) + b) + 1 = (a * b + a) + (b + 1) := add_assoc_z (a * b + a) b 1
    exact Eq.trans h1 (Eq.trans (congrArg (· + (a + 1)) ih) (Eq.trans h3 (Eq.trans (congrArg (· + 1) h4) (Eq.trans h5 h2.symm))))
