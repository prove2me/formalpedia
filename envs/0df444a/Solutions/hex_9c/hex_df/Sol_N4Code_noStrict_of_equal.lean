-- Prove2me | solution 1 for N4Code.noStrict_of_equal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:56:46.696593+00:00
-- url     : https://prove2.me/submissions/38fc32d9-ec9b-4d8f-ac0e-ad2d054ee3a7

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} {D C : Code n} (hEq : UniversalEqual D C)
    (hno : ∀ E : Code n, UniversalStrictBetter E C → False) :
    ∀ E : Code n, UniversalStrictBetter E D → False := by
  intro E hE
  apply hno E
  intro ε h0 h1
  have hl : lambda D ε = lambda C ε := hEq ε h0 h1
  rw [← hl]
  exact hE ε h0 h1
end N4Code
