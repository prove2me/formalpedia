-- Prove2me | solution 1 for P2M_N4Code_universalEqual_of_equivalent__e4715f2b7b61
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:47:12.013088+00:00
-- url     : https://prove2.me/submissions/acc0d4fb-4f53-44db-b2d7-3bc98575c203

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
    (h1 : Equivalent C₁ C₁') (h2 : Equivalent C₂ C₂') (h : UniversalEqual C₁' C₂') :
    UniversalEqual C₁ C₂ := by
  intro ε hε0 hε1
  have heq := h ε hε0 hε1
  have heq1 := lambda_equiv C₁ C₁' h1 ε
  have heq2 := lambda_equiv C₂ C₂' h2 ε
  linarith
end N4Code
