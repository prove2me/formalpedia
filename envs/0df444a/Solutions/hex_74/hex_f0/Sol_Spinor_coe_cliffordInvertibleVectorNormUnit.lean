-- Prove2me | solution 1 for Spinor.coe_cliffordInvertibleVectorNormUnit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T05:57:28.508646+00:00
-- url     : https://prove2.me/submissions/5a7b9ec8-c751-4309-bead-9447cde19ca2

import Definitions.hex_4c.hex_af.Def_Spinor_Mathlib
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_aa.hex_06.Def_Spinor_CliffordNorm
import Theorems.hex_3f.hex_ba.Thm_Spinor_cliffordVectorProduct_nil
import Theorems.hex_c5.hex_91.Thm_Spinor_cliffordVectorProduct_cons
import Theorems.hex_fd.hex_d6.Thm_Spinor_cliffordVectorProduct_append
import Theorems.hex_bb.hex_14.Thm_Spinor_cliffordVectorProductNormScalar_nil
import Theorems.hex_55.hex_fc.Thm_Spinor_cliffordVectorProductNormScalar_cons
import Theorems.hex_52.hex_2f.Thm_Spinor_cliffordVectorProductNormScalar_append
import Theorems.hex_2f.hex_cc.Thm_Spinor_cliffordVectorProductNormScalar_reverse
attribute [local simp] Spinor.cliffordVectorProduct_nil
attribute [local simp] Spinor.cliffordVectorProduct_cons
attribute [local simp] Spinor.cliffordVectorProduct_append
attribute [local simp] Spinor.cliffordVectorProductNormScalar_nil
attribute [local simp] Spinor.cliffordVectorProductNormScalar_cons
attribute [local simp] Spinor.cliffordVectorProductNormScalar_append
attribute [local simp] Spinor.cliffordVectorProductNormScalar_reverse

set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
namespace Spinor
theorem _root_.solution (Q : QuadraticForm R M)
    (m : InvertibleQuadraticVector Q) :
    (cliffordInvertibleVectorNormUnit Q m : R) = -Q m.1 := by
  simp [cliffordInvertibleVectorNormUnit, IsUnit.unit_spec]
end Spinor
