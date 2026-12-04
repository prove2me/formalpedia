-- Prove2me | solution 2 for UpperTheory.N.Num.eL_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:38:23.052964+00:00
-- url     : https://prove2.me/submissions/2b16eec0-1fb4-43d4-bc3e-632ca24002dc

import Definitions.hex_9f.hex_9d.Def_Development_AutomorphicArithmetic_ResidueCharacters_InvariantsKilledOverCyclotomicAlt
import Definitions.hex_d5.hex_cf.Def_Development_AutomorphicArithmetic_ResidueCharacters_NumBounds
import Definitions.hex_46.hex_f0.Def_Development_AutomorphicArithmetic_ResidueCharacters_CyclotomicWeightExponentLe
import Theorems.hex_6a.hex_38.Thm_UpperTheory_N_Num_one_le_sN
import Theorems.hex_e7.hex_ab.Thm_UpperTheory_N_Num_lamN_le
import Theorems.hex_ea.hex_f8.Thm_UpperTheory_N_Num_lam_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.N UpperTheory.N.Num
variable {l N h : ℕ} {y : ℝ}
namespace UpperTheory.N.Num
theorem _root_.solution (hl : 2 ≤ l) (hy : 1 ≤ y) (hh : (h : ℝ) ≤ 4 * y) (hN : (N : ℝ) ≤ 8 * y) :
    (eL l N h : ℝ) ≤ 1000 * y * sN l N := by
  have h1 := lamN_le hl hy hh hN
  have h2 := lam_le hl (one_le_sN l N) hy
  have hs : (1 : ℝ) ≤ sN l N := by exact_mod_cast one_le_sN l N
  have h3 : (h : ℝ) * sN l N ≤ 4 * y * sN l N := mul_le_mul_of_nonneg_right hh (by linarith)
  have h4 : 1 ≤ y * sN l N := by nlinarith
  unfold eL
  push_cast
  nlinarith
end UpperTheory.N.Num
