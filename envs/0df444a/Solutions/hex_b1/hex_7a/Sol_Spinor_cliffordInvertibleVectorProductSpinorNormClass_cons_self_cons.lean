-- Prove2me | solution 1 for Spinor.cliffordInvertibleVectorProductSpinorNormClass_cons_self_cons
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T05:56:20.890149+00:00
-- url     : https://prove2.me/submissions/98e15b4c-26c6-4ff1-a451-c1e39c475ec3

import Definitions.hex_4c.hex_af.Def_Spinor_Mathlib
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_aa.hex_06.Def_Spinor_CliffordNorm
import Theorems.hex_8f.hex_6b.Thm_Spinor_cliffordInvertibleVectorProductSpinorNormClass_cons
import Theorems.hex_f0.hex_2b.Thm_Spinor_cliffordInvertibleVectorNormUnit_sq_spinorNormClass_eq_one
attribute [local simp] Spinor.cliffordInvertibleVectorProductSpinorNormClass_cons

set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
namespace Spinor
theorem _root_.solution
    (Q : QuadraticForm R M) (m : InvertibleQuadraticVector Q)
    (l : List (InvertibleQuadraticVector Q)) :
    cliffordInvertibleVectorProductSpinorNormClass Q (m :: m :: l) =
      cliffordInvertibleVectorProductSpinorNormClass Q l := by
  rw [cliffordInvertibleVectorProductSpinorNormClass_cons,
    cliffordInvertibleVectorProductSpinorNormClass_cons]
  let u := cliffordInvertibleVectorNormUnit Q m
  rw [← mul_assoc]
  change ((u * u : Rˣ) :
      Rˣ ⧸ MonoidHom.range (powMonoidHom (α := Rˣ) 2)) *
        cliffordInvertibleVectorProductSpinorNormClass Q l =
      cliffordInvertibleVectorProductSpinorNormClass Q l
  rw [show u * u = u ^ 2 by rw [pow_two],
    cliffordInvertibleVectorNormUnit_sq_spinorNormClass_eq_one]
  exact one_mul (cliffordInvertibleVectorProductSpinorNormClass Q l)
end Spinor
