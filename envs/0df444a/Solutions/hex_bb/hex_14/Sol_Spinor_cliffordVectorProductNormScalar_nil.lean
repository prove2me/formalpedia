-- Prove2me | solution 1 for Spinor.cliffordVectorProductNormScalar_nil
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T05:54:42.502747+00:00
-- url     : https://prove2.me/submissions/970c0ffd-a250-478b-9720-dffb0b65737d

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
theorem _root_.solution (Q : QuadraticForm R M) :
    cliffordVectorProductNormScalar Q [] = 1 := rfl
end Spinor
