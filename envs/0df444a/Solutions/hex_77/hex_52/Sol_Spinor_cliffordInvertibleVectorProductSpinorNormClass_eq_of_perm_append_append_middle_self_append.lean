-- Prove2me | solution 1 for Spinor.cliffordInvertibleVectorProductSpinorNormClass_eq_of_perm_append_append_middle_self_append
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:27:02.605402+00:00
-- url     : https://prove2.me/submissions/f5d2fce6-fa77-43da-b345-282862556b8c

import Definitions.hex_4c.hex_af.Def_Spinor_Mathlib
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_aa.hex_06.Def_Spinor_CliffordNorm
import Theorems.hex_b6.hex_95.Thm_Spinor_cliffordInvertibleVectorProductSpinorNormClass_perm
import Theorems.hex_c2.hex_b1.Thm_Spinor_cliffordInvertibleVectorProductSpinorNormClass_append_append_middle_self_append
attribute [local simp] Spinor.cliffordInvertibleVectorProductSpinorNormClass_append_append_middle_self_append

set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
namespace Spinor
theorem _root_.solution
    (Q : QuadraticForm R M) {l' : List (InvertibleQuadraticVector Q)}
    (l₁ l l₂ l₃ : List (InvertibleQuadraticVector Q))
    (h : l'.Perm (l₁ ++ l ++ l₂ ++ l ++ l₃)) :
    cliffordInvertibleVectorProductSpinorNormClass Q l' =
      cliffordInvertibleVectorProductSpinorNormClass Q (l₁ ++ l₂ ++ l₃) := by
  calc
    cliffordInvertibleVectorProductSpinorNormClass Q l' =
        cliffordInvertibleVectorProductSpinorNormClass Q (l₁ ++ l ++ l₂ ++ l ++ l₃) := by
          exact cliffordInvertibleVectorProductSpinorNormClass_perm Q h
    _ = cliffordInvertibleVectorProductSpinorNormClass Q (l₁ ++ l₂ ++ l₃) := by
          exact
            cliffordInvertibleVectorProductSpinorNormClass_append_append_middle_self_append
              Q l₁ l l₂ l₃
end Spinor
