-- Prove2me | solution 1 for Submission.rollUpN_profile_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T08:43:30.966307+00:00
-- url     : https://prove2.me/submissions/88b7272a-7ef8-4c32-a14e-e11386abe2e4

module
public import Definitions.hex_2f.hex_e3.Def_RamanujanNested
public import Definitions.hex_86.hex_ae.Def_RamanujanNested_Solution
public import Theorems.hex_a6.hex_cc.Thm_Submission_rollUpN_succ
public import Theorems.hex_d2.hex_d0.Thm_RamanujanNested_rollUpN_profile_tendsto
public import Theorems.hex_f8.hex_be.Thm_RamanujanNested_rollUpN_succ

section
private theorem rollUpN_eq (n : ℕ) (a : ℕ → ℝ) (T : ℝ) (d : ℕ) :
    Submission.rollUpN n a T d = RamanujanNested.rollUpN n a T d := by
  induction d generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [Submission.rollUpN_succ, RamanujanNested.rollUpN_succ, ih]
end

set_option autoImplicit true
@[expose] public section

namespace Submission
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) (a R : ℕ → ℝ)
    (hR : ∀ k, 1 ≤ R (k + 1))
    (ha : ∀ k, R (k + 1) ^ n = 1 + a (k + 1) * R (k + 2))
    (hdiv : ¬ Summable (fun k => 1 / R (k + 1))) :
    Filter.Tendsto (fun d => Submission.rollUpN n a 1 d) Filter.atTop (nhds (R 1)) := by
  simp only [rollUpN_eq]
  exact RamanujanNested.rollUpN_profile_tendsto (by omega) a R hR ha hdiv
end Submission
