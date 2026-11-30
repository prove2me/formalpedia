-- Prove2me | solution 1 for Spinor.hyperbolicCliffordAction_isSimpleModule
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:25:05.091517+00:00
-- url     : https://prove2.me/submissions/a1d11bca-f35f-4822-bc00-6d3e6a191e3d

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
namespace Spinor
theorem _root_.solution [FiniteDimensional K V]
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K W)) :
    letI := hyperbolicModule (K := K) (W := W) e
    IsSimpleModule (CliffordAlgebra Q) (IsotropicExteriorModel (K := K) W) := by
  letI := hyperbolicModule (K := K) (W := W) e
  let σ : CliffordAlgebra Q →+* Module.End K (IsotropicExteriorModel (K := K) W) :=
    (hyperbolicCliffordAction (K := K) (W := W) e).toRingHom
  letI : RingHomSurjective σ := ⟨hyperbolicCliffordAction_surjective (K := K) (W := W) e⟩
  let l :
      IsotropicExteriorModel (K := K) W →ₛₗ[σ]
        IsotropicExteriorModel (K := K) W :=
    { toFun := id
      map_add' := by
        intro x y
        rfl
      map_smul' := by
        intro a x
        simp [σ, hyperbolicClifford_smul_def] }
  exact
    (LinearMap.isSimpleModule_iff_of_bijective (σ := σ) (l := l)
      (by simpa [l] using Function.bijective_id)).2 inferInstance
end Spinor
