-- Prove2me | solution 1 for N4Code.universalBetter_of_equivalent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:11:19.692692+00:00
-- url     : https://prove2.me/submissions/6e4d73ca-eb88-4bc4-9d79-33c540410319

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_13.hex_68.Thm_N4Code_lambda_equiv


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C₁ C₁' C₂ C₂' : Code n)
    (h1 : Equivalent C₁ C₁') (h2 : Equivalent C₂ C₂') (h : UniversalBetter C₁' C₂') :
    UniversalBetter C₁ C₂ := by
  intro ε hε0 hε1
  have hge := h ε hε0 hε1
  have heq1 := lambda_equiv C₁ C₁' h1 ε
  have heq2 := lambda_equiv C₂ C₂' h2 ε
  linarith
end N4Code
