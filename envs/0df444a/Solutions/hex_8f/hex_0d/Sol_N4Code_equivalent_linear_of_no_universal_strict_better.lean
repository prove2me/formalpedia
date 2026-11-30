-- Prove2me | solution 1 for N4Code.equivalent_linear_of_no_universal_strict_better
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:48:58.936533+00:00
-- url     : https://prove2.me/submissions/12f743f0-c9ab-44ca-9649-2653931227ac

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Theorems.hex_9c.hex_df.Thm_N4Code_noStrict_of_equal
import Theorems.hex_74.hex_23.Thm_N4Code_classI_not_optimal_under_cond
import Theorems.hex_51.hex_dc.Thm_N4Code_equivalent_class_of_no_universal_strict_better
import Theorems.hex_b6.hex_75.Thm_N4Code_class2_to_class1
import Theorems.hex_fe.hex_18.Thm_N4Code_noStrict_of_equiv


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution (n : ℕ) (hn : n > 3)
    (hcond : ∀ C : Code n, ClassI C → count C 1 ≥ 3 →
      ∀ t : Fin n, C t = col1 →
        UniversalBetter (replaceColumn C t (argminType C)) C)
    (C : Code n)
    (hnoStrict : ∀ D : Code n, UniversalStrictBetter D C → False) :
    ∃ C' : Code n, Equivalent C C' ∧ IsLinear C' := by
  rcases equivalent_class_of_no_universal_strict_better n hn C hnoStrict with ⟨C', hEq, hcl⟩
  rcases hcl with hlin | hci | hcii
  · exact ⟨C', hEq, hlin⟩
  · exfalso
    have hnoStrictC' : ∀ D : Code n, UniversalStrictBetter D C' → False :=
      noStrict_of_equiv hnoStrict hEq
    exact classI_not_optimal_under_cond hn hcond hci hnoStrictC'
  · exfalso
    have hnoStrictC' : ∀ D : Code n, UniversalStrictBetter D C' → False :=
      noStrict_of_equiv hnoStrict hEq
    rcases class2_to_class1 C' hcii with ⟨C'', hCI, hEq'', _hc1''⟩
    have hnoStrictC'' : ∀ D : Code n, UniversalStrictBetter D C'' → False :=
      noStrict_of_equal hEq'' hnoStrictC'
    exact classI_not_optimal_under_cond hn hcond hCI hnoStrictC''
end N4Code
