-- Prove2me | solution 1 for Spinor.cliffordMap_mem_evenOdd_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:25:01.466904+00:00
-- url     : https://prove2.me/submissions/9e692faf-5529-4462-85fa-74f2332d7723

import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Theorems.hex_3e.hex_30.Thm_QuadraticForm_IsMaximalTotallyIsotropic_map
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
import Theorems.hex_1b.hex_84.Thm_Spinor_coe_basisTransvectionSpinOfDistinctAux
import Theorems.hex_88.hex_52.Thm_Spinor_evenSplitSpin_smul_def
import Theorems.hex_40.hex_d9.Thm_Spinor_oddSplitSpin_smul_def
import Theorems.hex_d4.hex_d5.Thm_Spinor_spinRepresentation_apply
import Theorems.hex_20.hex_1e.Thm_Spinor_spinRepresentation_eq_one_iff
attribute [local simp] QuadraticForm.isTotallyIsotropic_bot
attribute [local simp] Spinor.coe_basisTransvectionSpinOfDistinctAux
attribute [local simp] Spinor.evenSplitSpin_smul_def
attribute [local simp] Spinor.oddSplitSpin_smul_def
attribute [local simp] Spinor.spinRepresentation_apply
attribute [local simp] Spinor.spinRepresentation_eq_one_iff



set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable {V₂ : Type*} [AddCommGroup V₂] [Module K V₂]
variable {Q₁ : QuadraticForm K V} {Q₂ : QuadraticForm K V₂}
namespace Spinor
theorem _root_.solution
    (e : Q₁.IsometryEquiv Q₂)
    {a : CliffordAlgebra Q₁} (ha : a ∈ CliffordAlgebra.evenOdd Q₁ 1) :
    CliffordAlgebra.map e.toIsometry a ∈ CliffordAlgebra.evenOdd Q₂ 1 := by
  refine CliffordAlgebra.odd_induction (Q := Q₁) ?_ ?_ ?_ a ha
  · intro v
    simpa [CliffordAlgebra.map_apply_ι] using
      (CliffordAlgebra.ι_mem_evenOdd_one (Q := Q₂) (e v))
  · intro x y hx hy ihx ihy
    simpa [map_add] using Submodule.add_mem _ ihx ihy
  · intro m₁ m₂ x hx ih
    simpa [map_mul, CliffordAlgebra.map_apply_ι, mul_assoc] using
      SetLike.mul_mem_graded
        (CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero (Q := Q₂) (e m₁) (e m₂))
        ih
end Spinor
