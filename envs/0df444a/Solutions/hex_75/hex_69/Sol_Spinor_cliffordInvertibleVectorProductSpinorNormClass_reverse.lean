-- Prove2me | solution 1 for Spinor.cliffordInvertibleVectorProductSpinorNormClass_reverse
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:01:50.842649+00:00
-- url     : https://prove2.me/submissions/19878620-2bda-4264-93df-cc2a004271cb

import Definitions.hex_4c.hex_af.Def_Spinor_Mathlib
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_aa.hex_06.Def_Spinor_CliffordNorm
import Theorems.hex_b6.hex_95.Thm_Spinor_cliffordInvertibleVectorProductSpinorNormClass_perm

set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
namespace Spinor
theorem _root_.solution (Q : QuadraticForm R M)
    (l : List (InvertibleQuadraticVector Q)) :
    cliffordInvertibleVectorProductSpinorNormClass Q l.reverse =
      cliffordInvertibleVectorProductSpinorNormClass Q l :=
  cliffordInvertibleVectorProductSpinorNormClass_perm Q l.reverse_perm
end Spinor
