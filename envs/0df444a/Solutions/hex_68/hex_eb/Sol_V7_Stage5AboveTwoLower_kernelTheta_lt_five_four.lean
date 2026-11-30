-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.kernelTheta_lt_five_four
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:40:51.908621+00:00
-- url     : https://prove2.me/submissions/3ad35a48-177d-4358-80b5-f22af0afce64

import Definitions.hex_8d.hex_89.Def_V7_LowerBoundStatements
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_b5.hex_c9.Def_V7_Proofs_Stage5AboveTwoLower_Parameters
import Theorems.hex_8f.hex_57.Thm_V7_Stage5AboveTwoLower_two_lt_kernelR0

set_option autoImplicit true
open V7 V7.Stage5AboveTwoLower
namespace V7.Stage5AboveTwoLower
theorem _root_.solution {p : ℝ} {d : ℕ}
    (hp : 2 < p) (hd : 2 ≤ d) :
    kernelTheta p d < 5 / 4 := by
  unfold kernelTheta
  have hr0 := two_lt_kernelR0 hp hd
  have hden : 0 < 4 * kernelR0 p d := by positivity
  have hfrac : (kernelR0 p d - 2) / (4 * kernelR0 p d) < 1 / 4 := by
    rw [div_lt_iff₀ hden]
    nlinarith
  linarith
end V7.Stage5AboveTwoLower
