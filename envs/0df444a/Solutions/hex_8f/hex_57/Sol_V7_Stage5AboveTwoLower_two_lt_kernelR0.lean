-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.two_lt_kernelR0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:38:58.769475+00:00
-- url     : https://prove2.me/submissions/372d4c03-c327-460c-b0c4-c77449d3f9cf

import Definitions.hex_8d.hex_89.Def_V7_LowerBoundStatements
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_b5.hex_c9.Def_V7_Proofs_Stage5AboveTwoLower_Parameters
import Theorems.hex_e3.hex_a4.Thm_V7_Stage5AboveTwoLower_two_lt_three_mul_log_nat

set_option autoImplicit true
open V7 V7.Stage5AboveTwoLower
namespace V7.Stage5AboveTwoLower
theorem _root_.solution {p : ℝ} {d : ℕ} (hp : 2 < p) (hd : 2 ≤ d) :
    2 < kernelR0 p d := by
  rw [kernelR0, lt_min_iff]
  exact ⟨hp, two_lt_three_mul_log_nat hd⟩
end V7.Stage5AboveTwoLower
