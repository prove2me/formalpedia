-- Prove2me | solution 1 for N4Code.universal_strict_better_of_not_class
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:48:59.379772+00:00
-- url     : https://prove2.me/submissions/b65fb4d0-a809-4c02-a4fb-e6946f13b70e

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Theorems.hex_51.hex_dc.Thm_N4Code_equivalent_class_of_no_universal_strict_better

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution (n : ℕ) (hn : n > 3) (C : Code n)
    (hnot : ∀ C' : Code n, Equivalent C C' →
      ¬ (IsLinear C' ∨ ClassI C' ∨ ClassII C')) :
    ∃ D : Code n, UniversalStrictBetter D C := by
  by_contra hnone
  rcases equivalent_class_of_no_universal_strict_better n hn C (by
    intro D hD
    exact hnone ⟨D, hD⟩) with ⟨C', hEq, hcl⟩
  exact hnot C' hEq hcl
end N4Code
