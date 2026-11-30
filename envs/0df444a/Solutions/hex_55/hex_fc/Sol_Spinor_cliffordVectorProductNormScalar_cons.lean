-- Prove2me | solution 1 for Spinor.cliffordVectorProductNormScalar_cons
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T05:54:43.07137+00:00
-- url     : https://prove2.me/submissions/c4d2ef3b-b4ec-406e-b25a-9cb33d9bd3ce

import Definitions.hex_4c.hex_af.Def_Spinor_Mathlib
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_aa.hex_06.Def_Spinor_CliffordNorm

set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
namespace Spinor
theorem _root_.solution (Q : QuadraticForm R M) (m : M) (l : List M) :
    cliffordVectorProductNormScalar Q (m :: l) =
      (-Q m) * cliffordVectorProductNormScalar Q l := rfl
end Spinor
