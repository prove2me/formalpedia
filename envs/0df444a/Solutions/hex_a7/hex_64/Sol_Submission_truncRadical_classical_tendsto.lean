-- Prove2me | solution 1 for Submission.truncRadical_classical_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:00:49.395083+00:00
-- url     : https://prove2.me/submissions/bd12de3c-2107-4756-927a-a13242db5018

module
public import Definitions.hex_2f.hex_e3.Def_RamanujanNested
public import Definitions.hex_86.hex_ae.Def_RamanujanNested_Solution
public import Theorems.hex_03.hex_f0.Thm_Submission_rollUp_succ
public import Theorems.hex_8e.hex_9a.Thm_RamanujanNested_limitVal_eq_self
public import Theorems.hex_91.hex_1c.Thm_RamanujanNested_limitVal_tendsto
public import Theorems.hex_bc.hex_36.Thm_RamanujanNested_rollUp_succ

section
private theorem rollUp_eq (a : ℕ → ℝ) (T : ℝ) (d : ℕ) :
    Submission.rollUp a T d = RamanujanNested.rollUp a T d := by
  induction d generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [Submission.rollUp_succ, RamanujanNested.rollUp_succ, ih]
private theorem truncRadical_eq (a : ℕ → ℝ) :
    Submission.truncRadical a = RamanujanNested.truncRadical a := by
  funext N
  exact rollUp_eq a 1 N
private theorem classicalCoeff_eq :
    Submission.classicalCoeff = RamanujanNested.classicalCoeff := rfl
end

set_option autoImplicit true
@[expose] public section

namespace Submission
theorem _root_.solution {N : ℝ} (hN : 2 ≤ N) :
    Filter.Tendsto (Submission.truncRadical (Submission.classicalCoeff N)) Filter.atTop
      (nhds N) := by
  rw [truncRadical_eq, classicalCoeff_eq]
  have h := RamanujanNested.limitVal_tendsto hN
  rw [RamanujanNested.limitVal_eq_self hN] at h
  exact h
end Submission
