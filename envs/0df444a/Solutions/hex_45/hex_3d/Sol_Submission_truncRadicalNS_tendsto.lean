-- Prove2me | solution 1 for Submission.truncRadicalNS_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T08:39:26.0165+00:00
-- url     : https://prove2.me/submissions/27f750a8-8cb8-4194-8ecb-642a39563fbf

module
public import Definitions.hex_2f.hex_e3.Def_RamanujanNested
public import Definitions.hex_86.hex_ae.Def_RamanujanNested_Solution
public import Theorems.hex_cf.hex_b9.Thm_Submission_rollUpNS_succ
public import Theorems.hex_c3.hex_bf.Thm_RamanujanNested_limitValNS_eq_self_even
public import Theorems.hex_97.hex_1d.Thm_RamanujanNested_limitValNS_eq_self_odd
public import Theorems.hex_1e.hex_f3.Thm_RamanujanNested_limitValNS_tendsto
public import Theorems.hex_35.hex_71.Thm_RamanujanNested_rollUpNS_succ

section
private theorem rollUpNS_eq (n : ℕ) (a : ℕ → ℝ) (T : ℝ) (d : ℕ) :
    Submission.rollUpNS n a T d = RamanujanNested.rollUpNS n a T d := by
  induction d generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [Submission.rollUpNS_succ, RamanujanNested.rollUpNS_succ, ih]
private theorem truncRadicalNS_eq (n : ℕ) (N : ℝ) :
    Submission.truncRadicalNS n N = RamanujanNested.truncRadicalNS n N := by
  funext d
  exact rollUpNS_eq n (Submission.altCoeffR n N) 1 d
end

set_option autoImplicit true
@[expose] public section

namespace Submission
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) {N : ℝ} (hN : 2 ≤ N) :
    Filter.Tendsto (Submission.truncRadicalNS n N) Filter.atTop (nhds N) := by
  rw [truncRadicalNS_eq]
  have h := RamanujanNested.limitValNS_tendsto hn hN
  rcases Nat.even_or_odd n with he | ho
  · rw [RamanujanNested.limitValNS_eq_self_even hn he hN] at h
    exact h
  · rw [RamanujanNested.limitValNS_eq_self_odd hn ho hN] at h
    exact h
end Submission
