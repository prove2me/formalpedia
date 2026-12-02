-- Prove2me | solution 2 for UpperTheory.N.Num.natLog_le_lam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:06:24.517911+00:00
-- url     : https://prove2.me/submissions/f0b22622-0be0-40bb-950f-0e05a7f0b9be

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_d5.hex_cf.Def_Development_AutomorphicArithmetic_ResidueCharacters_NumBounds
import Theorems.hex_4a.hex_e3.Thm_UpperTheory_N_Num_natLog_le_logb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions
open UpperTheory UpperTheory.N UpperTheory.N.Num
variable {l s : ℕ} {h : ℝ}
namespace UpperTheory.N.Num
theorem _root_.solution (hl : 2 ≤ l) (hs : 1 ≤ s) (hh : 1 ≤ h) {n : ℕ} (hn : (n : ℝ) ≤ 8 * h) :
    (Nat.log l n : ℝ) ≤ lam l s h := by
  have hl1 : (1 : ℝ) < l := by exact_mod_cast (by omega : 1 < l)
  have h1 := natLog_le_logb hl (y := 4 * (2 * h)) (by linarith) (by linarith)
  rw [Real.logb_mul (by norm_num) (by linarith)] at h1
  have h2 : Real.logb l 4 ≤ 2 := by
    rw [Real.logb_le_iff_le_rpow hl1 (by norm_num)]
    have : (2 : ℝ) ≤ l := by exact_mod_cast hl
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    nlinarith
  have : (1 : ℝ) ≤ s := by exact_mod_cast hs
  unfold lam; linarith
end UpperTheory.N.Num
