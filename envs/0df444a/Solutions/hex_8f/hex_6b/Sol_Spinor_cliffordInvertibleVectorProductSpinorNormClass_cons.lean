-- Prove2me | solution 1 for Spinor.cliffordInvertibleVectorProductSpinorNormClass_cons
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T05:55:15.356825+00:00
-- url     : https://prove2.me/submissions/92ec39ab-3b37-4d79-94a4-0fa23122c1ca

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
theorem _root_.solution (Q : QuadraticForm R M)
    (m : InvertibleQuadraticVector Q) (l : List (InvertibleQuadraticVector Q)) :
    cliffordInvertibleVectorProductSpinorNormClass Q (m :: l) =
      (cliffordInvertibleVectorNormUnit Q m :
        Rˣ ⧸ MonoidHom.range (powMonoidHom (α := Rˣ) 2)) *
        cliffordInvertibleVectorProductSpinorNormClass Q l := by
  rfl
end Spinor
