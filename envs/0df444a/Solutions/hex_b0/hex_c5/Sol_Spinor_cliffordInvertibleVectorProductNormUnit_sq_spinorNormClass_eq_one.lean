-- Prove2me | solution 1 for Spinor.cliffordInvertibleVectorProductNormUnit_sq_spinorNormClass_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T05:55:55.76173+00:00
-- url     : https://prove2.me/submissions/6e2acc5d-586c-4412-a3b7-3700072c1679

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
theorem _root_.solution
    (Q : QuadraticForm R M) (l : List (InvertibleQuadraticVector Q)) :
    ((cliffordInvertibleVectorProductNormUnit Q l ^ 2 : Rˣ) :
      Rˣ ⧸ MonoidHom.range (powMonoidHom (α := Rˣ) 2)) = 1 := by
  rw [QuotientGroup.eq_one_iff]
  exact ⟨cliffordInvertibleVectorProductNormUnit Q l, rfl⟩
end Spinor
