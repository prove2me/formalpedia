-- Prove2me | solution 1 for BesselWronskianParity.edgewise_cubic_telescoping_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T17:00:08.747482+00:00
-- url     : https://prove2.me/submissions/e4d5a78a-54d0-4621-a60b-bbdb25e75712

import Definitions.hex_8e.hex_85.Def_BesselWronskianParity_9X38F6
import Theorems.hex_bb.hex_f2.Thm_BesselWronskianParity_altSign_succ

open BesselWronskianParity

theorem solution (w : Nat → Int) (N : Nat) :
    - sumOneTo
        (fun m => altSign m * (m : Int) * (m : Int) * (m : Int) *
          (w m * (((m - 1 : Nat) : Int) * w (m - 1) + ((m + 1 : Nat) : Int) * w (m + 1))))
        (N + 1)
    = sumOneTo
        (fun m => altSign m * (m : Int) * ((m + 1 : Nat) : Int) * (2 * (m : Int) + 1)
          * w m * w (m + 1))
        N
      - altSign (N + 1) * ((N + 1 : Nat) : Int) * ((N + 1 : Nat) : Int) * ((N + 1 : Nat) : Int)
        * ((N + 2 : Nat) : Int) * w (N + 1) * w (N + 2) := by
  induction N with
  | zero =>
    simp only [sumOneTo, Int.zero_add]
    have h0 : ((1 - 1 : Nat) : Int) = 0 := by decide
    simp only [h0, Int.zero_mul, Int.zero_add]
    grind
  | succ k ih =>
    have hstep :
        sumOneTo
          (fun m => altSign m * (m : Int) * (m : Int) * (m : Int) *
            (w m * (((m - 1 : Nat) : Int) * w (m - 1) + ((m + 1 : Nat) : Int) * w (m + 1))))
          (k + 2)
        = sumOneTo
            (fun m => altSign m * (m : Int) * (m : Int) * (m : Int) *
              (w m * (((m - 1 : Nat) : Int) * w (m - 1) + ((m + 1 : Nat) : Int) * w (m + 1))))
            (k + 1)
          + altSign (k + 2) * ((k + 2 : Nat) : Int) * ((k + 2 : Nat) : Int) * ((k + 2 : Nat) : Int) *
            (w (k + 2) * (((k + 1 : Nat) : Int) * w (k + 1) + ((k + 3 : Nat) : Int) * w (k + 3))) := by
      rfl
    have hstepR :
        sumOneTo
          (fun m => altSign m * (m : Int) * ((m + 1 : Nat) : Int) * (2 * (m : Int) + 1)
            * w m * w (m + 1))
          (k + 1)
        = sumOneTo
            (fun m => altSign m * (m : Int) * ((m + 1 : Nat) : Int) * (2 * (m : Int) + 1)
              * w m * w (m + 1))
            k
          + altSign (k + 1) * ((k + 1 : Nat) : Int) * ((k + 2 : Nat) : Int) * (2 * ((k + 1 : Nat) : Int) + 1)
            * w (k + 1) * w (k + 2) := by
      rfl
    rw [hstep, Int.neg_add, ih, hstepR, altSign_succ (k + 1)]
    have hm1 : ((k + 2 : Nat) : Int) = ((k + 1 : Nat) : Int) + 1 := by omega
    rw [hm1]
    grind
