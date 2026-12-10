-- Prove2me | solution 1 for YM188.wv16_21_star_exact_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:43:34.837652+00:00
-- url     : https://prove2.me/submissions/086bc06d-ef90-477d-b164-b5f6c8ff4c35

import Theorems.hex_17.hex_89.Thm_YM188_my_add_add_add_comm
import Theorems.hex_a9.hex_c2.Thm_YM188_my_add_assoc
import Theorems.hex_87.hex_76.Thm_YM188_my_add_mul

open YM188

theorem solution (cs cd : Nat) :
    ((3 * cs + 25 * cd) + (7 * cs + 3 * cd) = 6 * cs + (4 * cs + 28 * cd)) ∧
    ((4 * cs + 28 * cd + 56 * cd) + (4 * cs + 28 * cd) = 8 * cs + 112 * cd) := by
  have h_cs1 : 3 * cs + 7 * cs = 10 * cs := Eq.symm (my_add_mul 3 7 cs)
  have h_cs2 : 6 * cs + 4 * cs = 10 * cs := Eq.symm (my_add_mul 6 4 cs)
  have h_cd1 : 25 * cd + 3 * cd = 28 * cd := Eq.symm (my_add_mul 25 3 cd)
  have hA : (3 * cs + 25 * cd) + (7 * cs + 3 * cd) = 6 * cs + (4 * cs + 28 * cd) :=
    Eq.trans (my_add_add_add_comm (3 * cs) (25 * cd) (7 * cs) (3 * cd))
      (Eq.trans (congrArg (fun x => x + (25 * cd + 3 * cd)) (Eq.trans h_cs1 (Eq.symm h_cs2)))
        (Eq.trans (congrArg (fun x => (6 * cs + 4 * cs) + x) h_cd1)
          (my_add_assoc (6 * cs) (4 * cs) (28 * cd))))
  have h_cd2 : 28 * cd + 56 * cd = 84 * cd := Eq.symm (my_add_mul 28 56 cd)
  have h_cd3 : 84 * cd + 28 * cd = 112 * cd := Eq.symm (my_add_mul 84 28 cd)
  have h_cs3 : 4 * cs + 4 * cs = 8 * cs := Eq.symm (my_add_mul 4 4 cs)
  have hB1 : 4 * cs + 28 * cd + 56 * cd = 4 * cs + 84 * cd :=
    Eq.trans (my_add_assoc (4 * cs) (28 * cd) (56 * cd))
      (congrArg (fun x => 4 * cs + x) h_cd2)
  have hB : (4 * cs + 28 * cd + 56 * cd) + (4 * cs + 28 * cd) = 8 * cs + 112 * cd :=
    Eq.trans (congrArg (fun x => x + (4 * cs + 28 * cd)) hB1)
      (Eq.trans (my_add_add_add_comm (4 * cs) (84 * cd) (4 * cs) (28 * cd))
        (Eq.trans (congrArg (fun x => x + (84 * cd + 28 * cd)) h_cs3)
          (congrArg (fun x => 8 * cs + x) h_cd3)))
  exact And.intro hA hB
