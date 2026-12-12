-- Prove2me | solution 1 for HeilmannLiebCommutators.evalMP_mulTermMP
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:06:52.471053+00:00
-- url     : https://prove2.me/submissions/5bf0edf4-5401-4139-b0b6-56858a34b8c7

import Definitions.hex_15.hex_74.Def_HeilmannLiebCommutators_991A0V
import Theorems.hex_60.hex_49.Thm_HeilmannLiebCommutators_evalMP_insertTerm
import Theorems.hex_2c.hex_d3.Thm_HeilmannLiebCommutators_evalMon_merge

open HeilmannLiebCommutators

theorem solution (env : Nat → Int) (c : Int) (m : List Nat) (p : List (Int × List Nat)) :
    evalMP env (mulTermMP c m p) = (c * evalMon env m) * evalMP env p := by
  induction p with
  | nil => simp [mulTermMP, evalMP]
  | cons tm ts ih =>
    rcases tm with ⟨c', m'⟩
    simp only [mulTermMP, evalMP, evalMP_insertTerm, evalMon_merge, ih]
    rw [Int.mul_add]
    have h1 : c * c' * (evalMon env m * evalMon env m') = c * evalMon env m * (c' * evalMon env m') := by
      rw [Int.mul_assoc, ← Int.mul_assoc c' (evalMon env m), Int.mul_comm c' (evalMon env m),
          Int.mul_assoc, ← Int.mul_assoc c (evalMon env m)]
    omega
