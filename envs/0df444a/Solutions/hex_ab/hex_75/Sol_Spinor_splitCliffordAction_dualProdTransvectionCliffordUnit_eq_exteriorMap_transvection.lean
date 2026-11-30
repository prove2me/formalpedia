-- Prove2me | solution 1 for Spinor.splitCliffordAction_dualProdTransvectionCliffordUnit_eq_exteriorMap_transvection
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:24:04.610908+00:00
-- url     : https://prove2.me/submissions/783365fe-190b-4ef6-899e-a72e251662ab

import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Theorems.hex_fe.hex_c8.Thm_Spinor_splitCliffordAction_eq_smul_exteriorMap_of_unit_conj_primal_eq
import Theorems.hex_dd.hex_53.Thm_P2M_Spinor_contractionAction___155983731a78
import Theorems.hex_3e.hex_30.Thm_QuadraticForm_IsMaximalTotallyIsotropic_map
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
import Theorems.hex_1b.hex_84.Thm_Spinor_coe_basisTransvectionSpinOfDistinctAux
import Theorems.hex_51.hex_21.Thm_Spinor_dualProdTransvectionCliffordUnit_conjAct_eq_transvection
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
    (δ : Module.Dual K W) (w : W) (hδ : δ w = 0) :
    splitCliffordAction (K := K) W
        ((dualProdTransvectionCliffordUnit (K := K) (W := W) δ w hδ :
            (CliffordAlgebra (QuadraticForm.dualProd K W))ˣ) :
          CliffordAlgebra (QuadraticForm.dualProd K W)) =
      (ExteriorAlgebra.map
        ((LinearEquiv.transvection (f := -δ) (v := w) (by simpa using hδ)) : W →ₗ[K] W)).toLinearMap := by
  let x : (CliffordAlgebra (QuadraticForm.dualProd K W))ˣ :=
    dualProdTransvectionCliffordUnit (K := K) (W := W) δ w hδ
  let g : W ≃ₗ[K] W := LinearEquiv.transvection (f := -δ) (v := w) (by simpa using hδ)
  have hprimal :
      ∀ u : W,
        ConjAct.toConjAct x •
            CliffordAlgebra.ι (QuadraticForm.dualProd K W) ((0 : Module.Dual K W), u) =
          CliffordAlgebra.ι (QuadraticForm.dualProd K W) (0, g u) := by
    intro u
    have h := dualProdTransvectionCliffordUnit_conjAct_eq_transvection
      (K := K) (W := W) (δ := δ) (w := w) hδ
      (d := (0 : Module.Dual K W)) (u := u)
    change ConjAct.toConjAct x •
        CliffordAlgebra.ι (QuadraticForm.dualProd K W) ((0 : Module.Dual K W), u) =
      CliffordAlgebra.ι (QuadraticForm.dualProd K W) (g.symm.dualMap 0, g u) at h
    rw [map_zero] at h
    exact h
  have h1 :
      splitCliffordAction (K := K) W
          ((x : (CliffordAlgebra (QuadraticForm.dualProd K W))ˣ) :
            CliffordAlgebra (QuadraticForm.dualProd K W)) 1 =
        algebraMap K (IsotropicExteriorModel (K := K) W) (1 : K) := by
    rw [show ((x : (CliffordAlgebra (QuadraticForm.dualProd K W))ˣ) :
        CliffordAlgebra (QuadraticForm.dualProd K W)) =
          ((dualProdTransvectionCliffordUnit (K := K) (W := W) δ w hδ :
            (CliffordAlgebra (QuadraticForm.dualProd K W))ˣ) :
              CliffordAlgebra (QuadraticForm.dualProd K W)) by rfl]
    rw [coe_dualProdTransvectionCliffordUnit]
    simp [map_add, map_mul, splitCliffordAction_apply_ι, splitGeneratorAction,
      wedgeAction_apply, contractionAction_ι, hδ]
  simpa [x, g] using
    (splitCliffordAction_eq_smul_exteriorMap_of_unit_conj_primal_eq
      (K := K) (V := V) (x := x) (g := g) (c := (1 : K)) hprimal h1)
end Spinor
