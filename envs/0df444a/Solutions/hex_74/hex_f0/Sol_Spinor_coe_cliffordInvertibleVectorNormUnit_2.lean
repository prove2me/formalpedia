-- Prove2me | solution 2 for Spinor.coe_cliffordInvertibleVectorNormUnit
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:06:08.340299+00:00
-- url     : https://prove2.me/submissions/52441982-b857-4085-bcaa-2140ab3e66f8

import Definitions.hex_4c.hex_af.Def_Spinor_Mathlib
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_aa.hex_06.Def_Spinor_CliffordNorm
set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
theorem solution (Q : QuadraticForm R M)
    (m : InvertibleQuadraticVector Q) :
    (cliffordInvertibleVectorNormUnit Q m : R) = -Q m.1 := by 
  rfl
