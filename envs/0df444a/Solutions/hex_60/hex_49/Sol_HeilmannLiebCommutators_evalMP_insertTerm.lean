-- Prove2me | solution 1 for HeilmannLiebCommutators.evalMP_insertTerm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:06:08.064028+00:00
-- url     : https://prove2.me/submissions/f6e82684-2003-4a7d-957d-b73679252f32

import Definitions.hex_15.hex_74.Def_HeilmannLiebCommutators_991A0V
import Theorems.hex_20.hex_73.Thm_HeilmannLiebCommutators_cmpMon_eq
import Theorems.hex_1b.hex_69.Thm_HeilmannLiebCommutators_intEq_sound

open HeilmannLiebCommutators

theorem solution (env : Nat → Int) (c : Int) (m : List Nat) (p : List (Int × List Nat)) :
    evalMP env (insertTerm c m p) = c * evalMon env m + evalMP env p := by
  induction p with
  | nil =>
    simp only [insertTerm]
    cases hc : intEq c 0 with
    | true =>
      have hc0 : c = 0 := intEq_sound hc
      subst hc0; simp [evalMP]
    | false => simp [evalMP]
  | cons tm ts ih =>
    rcases tm with ⟨c', m'⟩
    cases hc : cmpMon m m' with
    | lt =>
      simp only [insertTerm, hc]
      cases h0 : intEq c 0 with
      | true =>
        have hc0 : c = 0 := intEq_sound h0
        subst hc0; simp [evalMP]
      | false => simp [evalMP]
    | eq =>
      simp only [insertTerm, hc]
      have hmm := cmpMon_eq hc
      subst hmm
      cases hs : intEq (c + c') 0 with
      | true =>
        have hs0 : c + c' = 0 := intEq_sound hs
        simp only [evalMP]
        have hadd : c * evalMon env m + c' * evalMon env m = (c + c') * evalMon env m :=
          (Int.add_mul c c' (evalMon env m)).symm
        rw [hs0, Int.zero_mul] at hadd
        omega
      | false =>
        simp only [evalMP, Int.add_mul]
        omega
    | gt =>
      simp only [insertTerm, hc, evalMP, ih]
      omega
