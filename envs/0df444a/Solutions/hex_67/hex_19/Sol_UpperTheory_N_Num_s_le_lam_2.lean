-- Prove2me | solution 2 for UpperTheory.N.Num.s_le_lam
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T21:31:41.396198+00:00
-- url     : https://prove2.me/submissions/4f00c3cb-f1a3-493c-abad-36824b0ecc44

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_d5.hex_cf.Def_Development_AutomorphicArithmetic_ResidueCharacters_NumBounds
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
theorem solution (hl : 2 ≤ l) (hh : 1 ≤ h) : (s : ℝ) + 1 ≤ lam l s h := by
  unfold lam
  have h1 : (1 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have : 0 ≤ Real.logb l (2 * h) := Real.logb_nonneg h1 (by linarith)
  linarith
