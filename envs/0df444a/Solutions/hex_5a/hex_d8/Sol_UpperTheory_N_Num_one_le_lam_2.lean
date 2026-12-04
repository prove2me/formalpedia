-- Prove2me | solution 2 for UpperTheory.N.Num.one_le_lam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:13:27.399964+00:00
-- url     : https://prove2.me/submissions/b8dea021-435b-4b71-866b-121add90860e

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_d5.hex_cf.Def_Development_AutomorphicArithmetic_ResidueCharacters_NumBounds
import Theorems.hex_67.hex_19.Thm_UpperTheory_N_Num_s_le_lam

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
theorem _root_.solution (hl : 2 ≤ l) (hh : 1 ≤ h) : 1 ≤ lam l s h := by
  have := s_le_lam (s := s) hl hh
  have : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  linarith
end UpperTheory.N.Num
