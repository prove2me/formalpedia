-- Prove2me | solution 1 for N4Code.universal_strict_better_of_not_linear
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:49:35.093248+00:00
-- url     : https://prove2.me/submissions/c29ea5f5-ad9a-4c56-ae7d-23fc86e4051a

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Theorems.hex_8f.hex_0d.Thm_N4Code_equivalent_linear_of_no_universal_strict_better

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution (n : ℕ) (hn : n > 3)
    (hcond : ∀ C : Code n, ClassI C → count C 1 ≥ 3 →
      ∀ t : Fin n, C t = col1 →
        UniversalBetter (replaceColumn C t (argminType C)) C) :
    ∀ C : Code n,
      (∀ C' : Code n, Equivalent C C' → ¬ IsLinear C') →
        ∃ D : Code n, UniversalStrictBetter D C := by
  intro C hnotLinear
  by_contra hnone
  rcases equivalent_linear_of_no_universal_strict_better n hn hcond C (by
    intro D hD
    exact hnone ⟨D, hD⟩) with ⟨C', hEq, hlin⟩
  exact hnotLinear C' hEq hlin
end N4Code
