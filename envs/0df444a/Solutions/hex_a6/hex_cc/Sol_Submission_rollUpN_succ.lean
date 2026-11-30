-- Prove2me | solution 1 for Submission.rollUpN_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T08:18:14.921877+00:00
-- url     : https://prove2.me/submissions/3ff37fba-c4f2-4970-9b3c-60f0cd933915

module
public import Definitions.hex_2f.hex_e3.Def_RamanujanNested
public import Definitions.hex_86.hex_ae.Def_RamanujanNested_Solution

set_option autoImplicit true
@[expose] public section

namespace Submission
theorem _root_.solution (n : ℕ) (a : ℕ → ℝ) (T : ℝ) (k : ℕ) :
    Submission.rollUpN n a T (k + 1) =
      (1 + a 1 * Submission.rollUpN n (fun j => a (j + 1)) T k) ^ (1 / (n : ℝ)) := rfl
end Submission
