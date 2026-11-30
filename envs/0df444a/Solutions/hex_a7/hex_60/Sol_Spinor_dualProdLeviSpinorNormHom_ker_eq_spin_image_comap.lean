-- Prove2me | solution 1 for Spinor.dualProdLeviSpinorNormHom_ker_eq_spin_image_comap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:25:54.195936+00:00
-- url     : https://prove2.me/submissions/41b1a32d-429e-4da7-9d0a-fe0f064bc292

import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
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
variable [Invertible (2 : K)]
variable {Q : QuadraticForm K V} {W : Submodule K V}
variable [FiniteDimensional K V]
variable {U : Submodule K V}
namespace Spinor
theorem _root_.solution
    {W : Submodule K V} [FiniteDimensional K W]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K W) (i : ι) :
    MonoidHom.ker (dualProdLeviSpinorNormHom (K := K) (W := W)) =
      Subgroup.comap (dualProdLeviSubgroup (K := K) (W := W)).subtype
        (MonoidHom.range
          (spinSpecialOrthogonalRepresentationFiniteDimensional
            (Q := QuadraticForm.dualProd K W))) := by
  simpa [dualProdLeviSpinorNormHom] using
    dualProdLeviDetSquareClassHom_ker_eq_spin_image_comap (K := K) (V := V) b i
end Spinor
