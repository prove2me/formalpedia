-- Prove2me | solution 1 for Spinor.cliffordInvertibleVectorProductNormUnit_reverse
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T05:59:08.260425+00:00
-- url     : https://prove2.me/submissions/ca5fed2f-582a-4bf0-89b2-ea3dcedd314f

import Definitions.hex_4c.hex_af.Def_Spinor_Mathlib
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_aa.hex_06.Def_Spinor_CliffordNorm
import Theorems.hex_ac.hex_7c.Thm_Spinor_cliffordInvertibleVectorProductNormUnit_perm

set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
namespace Spinor
theorem _root_.solution (Q : QuadraticForm R M)
    (l : List (InvertibleQuadraticVector Q)) :
    cliffordInvertibleVectorProductNormUnit Q l.reverse =
      cliffordInvertibleVectorProductNormUnit Q l :=
  cliffordInvertibleVectorProductNormUnit_perm Q l.reverse_perm
end Spinor
