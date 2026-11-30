-- Prove2me | solution 1 for Spinor.splitCliffordAction_mul_eq_smul_exteriorMap_mul_of_eq_smul_exteriorMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:22:57.955278+00:00
-- url     : https://prove2.me/submissions/985035cf-54a3-44f5-a547-90e8a050bf95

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
variable [Invertible (2 : K)]
variable {Q : QuadraticForm K V} {W : Submodule K V}
variable [FiniteDimensional K V]
variable {U : Submodule K V}
omit [FiniteDimensional K V]
namespace Spinor
theorem _root_.solution
    {W : Submodule K V} [FiniteDimensional K W]
    {x y : CliffordAlgebra (QuadraticForm.dualProd K W)} {c d : K}
    {e f : W ≃ₗ[K] W}
    (hx : splitCliffordAction (K := K) W x =
      c • (ExteriorAlgebra.map ((e : W →ₗ[K] W))).toLinearMap)
    (hy : splitCliffordAction (K := K) W y =
      d • (ExteriorAlgebra.map ((f : W →ₗ[K] W))).toLinearMap) :
    splitCliffordAction (K := K) W (x * y) =
      (c * d) •
        (ExteriorAlgebra.map (((e * f : W ≃ₗ[K] W) : W →ₗ[K] W))).toLinearMap := by
  ext z
  rw [map_mul, Module.End.mul_eq_comp, hx, hy]
  simpa [LinearMap.comp_apply, LinearMap.smul_apply, smul_smul, mul_comm, Function.comp_def]
end Spinor
