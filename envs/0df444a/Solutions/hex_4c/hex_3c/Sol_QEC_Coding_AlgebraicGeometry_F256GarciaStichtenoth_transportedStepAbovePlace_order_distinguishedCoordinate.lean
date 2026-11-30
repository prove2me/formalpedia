-- Prove2me | solution 1 for QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.transportedStepAbovePlace_order_distinguishedCoordinate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T21:32:10.980198+00:00
-- url     : https://prove2.me/submissions/72434a38-4e5c-4e30-8b0b-9636c6435b41

import Definitions.hex_4a.hex_94.Def_QEC_Coding_AlgebraicGeometry_Towers_Recursion
import Definitions.hex_d3.hex_9a.Def_QEC_Coding_AlgebraicGeometry_Towers_StepTransport
import Definitions.hex_4b.hex_c9.Def_QEC_Coding_AlgebraicGeometry_Towers_StepPlaceTransport
import Theorems.hex_c7.hex_44.Thm_QEC_Coding_AlgebraicGeometry_GlobalPlace_comapAlgEquiv_order
import Theorems.hex_32.hex_3a.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_algebraMap_reciprocalUniformizer
import Theorems.hex_a5.hex_eb.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_coe_stepIntegralRoot
import Theorems.hex_ec.hex_23.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_coe_stepIntegralUniformizer
import Theorems.hex_95.hex_3c.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_stepAbovePlace_order_stepDistinguishedCoordinate
import Theorems.hex_05.hex_8e.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_stepFieldEquiv_stepAuxiliaryCoordinate
import Theorems.hex_38.hex_bb.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_stepFieldEquiv_stepDistinguishedCoordinate
import Theorems.hex_c5.hex_fb.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_stepFieldEquiv_stepFieldEmbedding
import Theorems.hex_41.hex_3c.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_stepFieldEquiv_stepReciprocalRoot
import Theorems.hex_66.hex_43.Thm_QEC_Coding_AlgebraicGeometry_GlobalPlace_coe_constantsToValuationRing
import Theorems.hex_63.hex_f7.Thm_QEC_Coding_AlgebraicGeometry_RatFuncDerivation_rationalDerivationEquiv_apply
import Theorems.hex_a6.hex_dd.Thm_QEC_Coding_AlgebraicGeometry_RatFuncDerivation_rationalDerivationEquiv_symm_apply
attribute [local simp] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.algebraMap_reciprocalUniformizer
attribute [local simp] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.coe_stepIntegralRoot
attribute [local simp] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.coe_stepIntegralUniformizer
attribute [local simp] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.stepFieldEquiv_stepAuxiliaryCoordinate
attribute [local simp] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.stepFieldEquiv_stepDistinguishedCoordinate
attribute [local simp] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.stepFieldEquiv_stepFieldEmbedding
attribute [local simp] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.stepFieldEquiv_stepReciprocalRoot
attribute [local simp] QEC.Coding.AlgebraicGeometry.GlobalPlace.coe_constantsToValuationRing
attribute [local simp] QEC.Coding.AlgebraicGeometry.RatFuncDerivation.rationalDerivationEquiv_apply
attribute [local simp] QEC.Coding.AlgebraicGeometry.RatFuncDerivation.rationalDerivationEquiv_symm_apply


attribute [local simp] QEC.Coding.AlgebraicGeometry.GlobalPlace.comapAlgEquiv_order

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry
noncomputable section
open QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth
namespace QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth
theorem _root_.solution
    (i : ℕ) (P : GlobalPlace F256 (Field i))
    (hP : P.order (distinguishedCoordinate i) = -1) :
    (transportedStepAbovePlace i P hP).order
        (distinguishedCoordinate (i + 1)) = -1 := by
  erw [transportedStepAbovePlace, GlobalPlace.comapAlgEquiv_order]
  change
    (stepAbovePlace P (distinguishedCoordinate i) hP).order
      (stepFieldEquiv (distinguishedPlace i) P
        (distinguishedCoordinate i) (distinguishedCoordinate_order i) hP
        (stepDistinguishedCoordinate (distinguishedPlace i)
          (distinguishedCoordinate i) (distinguishedCoordinate_order i))) = -1
  rw [stepFieldEquiv_stepDistinguishedCoordinate,
    stepAbovePlace_order_stepDistinguishedCoordinate]
end QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth
