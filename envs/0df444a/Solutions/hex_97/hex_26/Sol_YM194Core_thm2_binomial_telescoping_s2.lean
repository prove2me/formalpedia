-- Prove2me | solution 1 for YM194Core.thm2_binomial_telescoping_s2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:59:22.683984+00:00
-- url     : https://prove2.me/submissions/2637e9b0-4f6d-4105-97b1-f0d4de3d6cba

import Theorems.hex_3d.hex_0e.Thm_YM194Core_add_assoc_c
import Theorems.hex_c4.hex_54.Thm_YM194Core_add_comm_c
import Theorems.hex_f5.hex_2d.Thm_YM194Core_left_distrib_c
import Theorems.hex_cc.hex_e5.Thm_YM194Core_mul_comm_c
import Theorems.hex_25.hex_9a.Thm_YM194Core_mul_two_c
import Theorems.hex_da.hex_d1.Thm_YM194Core_right_distrib_c

open YM194Core

theorem solution (l d : Nat) :
    let r := l + d
    r * r + d * d = l * l + 2 * (r * d) := by
  intro r
  have hrr : r * r = (l * l + l * d) + (l * d + d * d) :=
    calc (l + d) * (l + d)
      _ = (l + d) * l + (l + d) * d := left_distrib_c (l + d) l d
      _ = (l * l + d * l) + (l * d + d * d) :=
          Eq.trans (congrArg (· + (l + d) * d) (right_distrib_c l d l))
                   (congrArg ((l * l + d * l) + ·) (right_distrib_c l d d))
      _ = (l * l + l * d) + (l * d + d * d) :=
          congrArg (fun x => (l * l + x) + (l * d + d * d)) (mul_comm_c d l)
  have h2rd : 2 * (r * d) = (l * d + d * d) + (l * d + d * d) :=
    calc 2 * ((l + d) * d)
      _ = (l + d) * d + (l + d) * d := mul_two_c ((l + d) * d)
      _ = (l * d + d * d) + (l * d + d * d) :=
          Eq.trans (congrArg (· + (l + d) * d) (right_distrib_c l d d))
                   (congrArg ((l * d + d * d) + ·) (right_distrib_c l d d))
  calc r * r + d * d
    _ = ((l * l + l * d) + (l * d + d * d)) + d * d := congrArg (· + d * d) hrr
    _ = (l * l + l * d) + ((l * d + d * d) + d * d) := add_assoc_c (l * l + l * d) (l * d + d * d) (d * d)
    _ = l * l + (l * d + ((l * d + d * d) + d * d)) := add_assoc_c (l * l) (l * d) ((l * d + d * d) + d * d)
    _ = l * l + (l * d + (d * d + (l * d + d * d))) :=
        congrArg (fun x => l * l + (l * d + x)) (add_comm_c (l * d + d * d) (d * d))
    _ = l * l + ((l * d + d * d) + (l * d + d * d)) :=
        congrArg (l * l + ·) (add_assoc_c (l * d) (d * d) (l * d + d * d)).symm
    _ = l * l + 2 * (r * d) := congrArg (l * l + ·) h2rd.symm
