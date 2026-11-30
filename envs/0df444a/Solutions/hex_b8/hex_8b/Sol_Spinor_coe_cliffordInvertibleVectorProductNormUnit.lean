-- Prove2me | solution 1 for Spinor.coe_cliffordInvertibleVectorProductNormUnit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T05:59:43.349574+00:00
-- url     : https://prove2.me/submissions/c9cd5c0e-48e3-456f-9a82-48a7f6bfbd90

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
import Theorems.hex_74.hex_f0.Thm_Spinor_coe_cliffordInvertibleVectorNormUnit
import Theorems.hex_cc.hex_9b.Thm_Spinor_cliffordInvertibleVectorProductNormUnit_nil
import Theorems.hex_17.hex_aa.Thm_Spinor_cliffordInvertibleVectorProductNormUnit_cons
import Theorems.hex_1f.hex_9e.Thm_Spinor_cliffordInvertibleVectorProductNormUnit_append
import Theorems.hex_b4.hex_6f.Thm_Spinor_cliffordInvertibleVectorProductNormUnit_reverse
attribute [local simp] Spinor.cliffordVectorProduct_nil
attribute [local simp] Spinor.cliffordVectorProduct_cons
attribute [local simp] Spinor.cliffordVectorProduct_append
attribute [local simp] Spinor.cliffordVectorProductNormScalar_nil
attribute [local simp] Spinor.cliffordVectorProductNormScalar_cons
attribute [local simp] Spinor.cliffordVectorProductNormScalar_append
attribute [local simp] Spinor.cliffordVectorProductNormScalar_reverse
attribute [local simp] Spinor.coe_cliffordInvertibleVectorNormUnit
attribute [local simp] Spinor.cliffordInvertibleVectorProductNormUnit_nil
attribute [local simp] Spinor.cliffordInvertibleVectorProductNormUnit_cons
attribute [local simp] Spinor.cliffordInvertibleVectorProductNormUnit_append
attribute [local simp] Spinor.cliffordInvertibleVectorProductNormUnit_reverse

set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
namespace Spinor
theorem _root_.solution (Q : QuadraticForm R M)
    (l : List (InvertibleQuadraticVector Q)) :
    (cliffordInvertibleVectorProductNormUnit Q l : R) =
      cliffordVectorProductNormScalar Q (l.map Subtype.val) := by
  induction l with
  | nil =>
      simp [cliffordInvertibleVectorProductNormUnit, cliffordVectorProductNormScalar]
  | cons m l ih =>
      change
        ((cliffordInvertibleVectorNormUnit Q m *
            cliffordInvertibleVectorProductNormUnit Q l : Rˣ) : R) =
          (-Q m.1) * cliffordVectorProductNormScalar Q (l.map Subtype.val)
      rw [Units.val_mul, coe_cliffordInvertibleVectorNormUnit, ih]
end Spinor
