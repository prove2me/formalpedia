-- Prove2me | solution 1 for TrifferentV2.countP_inBox_allWords
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:29:55.474341+00:00
-- url     : https://prove2.me/submissions/ec2cdf27-c11a-4db0-b64f-d29979e1afc4

import Definitions.hex_75.hex_a9.Def_TrifferentV2_9S3TDX
import Theorems.hex_db.hex_03.Thm_TrifferentV2_fin3_elim

open TrifferentV2 TrifferentV2.F9

theorem solution (n : Nat) (x : Word) (hx : x.length = n) :
    (allWords n).countP (fun b => inBox x b) = 2 ^ n := by
  induction n generalizing x with
  | zero =>
    cases x with
    | nil => rfl
    | cons _ _ => simp at hx
  | succ n ih =>
    cases x with
    | nil => simp at hx
    | cons a xs =>
      simp only [List.length_cons, Nat.succ.injEq] at hx
      have ihxs := ih xs hx
      have hstep : ∀ a' : Sym,
          ((allWords n).map (fun b => (0 : Sym) :: b)).countP (fun b => inBox (a' :: xs) b) +
          ((allWords n).map (fun b => (1 : Sym) :: b)).countP (fun b => inBox (a' :: xs) b) +
          ((allWords n).map (fun b => (2 : Sym) :: b)).countP (fun b => inBox (a' :: xs) b) =
          2 ^ (n + 1) := by
        apply fin3_elim
        · simp [List.countP_map, Function.comp_def, inBox, ihxs, Nat.pow_succ]; omega
        · simp [List.countP_map, Function.comp_def, inBox, ihxs, Nat.pow_succ]; omega
        · simp [List.countP_map, Function.comp_def, inBox, ihxs, Nat.pow_succ]; omega
      simp only [allWords, List.countP_append]
      exact hstep a
