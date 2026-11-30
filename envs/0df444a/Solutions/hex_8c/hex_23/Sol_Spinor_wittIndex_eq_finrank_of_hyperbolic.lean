-- Prove2me | solution 1 for Spinor.wittIndex_eq_finrank_of_hyperbolic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:26:18.934968+00:00
-- url     : https://prove2.me/submissions/bd7d1d9d-88f3-45c3-b03d-c6684eac21db

import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Theorems.hex_8e.hex_0f.Thm_Spinor_splitIsotropicSubmodule_isTotallyIsotropic
import Theorems.hex_14.hex_dc.Thm_Spinor_hyperbolicIsotropicSubmodule_splitIsometryEquivOfIsCompl
import Theorems.hex_07.hex_a3.Thm_Spinor_finrank_le_of_isTotallyIsotropic_dualProd
import Theorems.hex_3e.hex_30.Thm_QuadraticForm_IsMaximalTotallyIsotropic_map
import Theorems.hex_0d.hex_b2.Thm_QuadraticForm_finrank_le_wittIndex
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


attribute [local simp] Spinor.hyperbolicIsotropicSubmodule_splitIsometryEquivOfIsCompl

set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable {Q : QuadraticForm K V} {W : Submodule K V}
variable [FiniteDimensional K V]
variable [Invertible (2 : K)]
namespace Spinor
theorem _root_.solution
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K W)) :
    Q.wittIndex = Module.finrank K W := by
  let splitIsotropic := splitIsotropicSubmodule (K := K) (V := V) W
  have hsplit : (QuadraticForm.dualProd K W).IsTotallyIsotropic splitIsotropic := by
    simpa [splitIsotropic] using splitIsotropicSubmodule_isTotallyIsotropic (K := K) (V := V) W
  have hpre :
      Q.IsTotallyIsotropic (splitIsotropic.map e.symm.toLinearMap) := by
    exact hsplit.map e.symm
  have hlower : Module.finrank K W ≤ Q.wittIndex := by
    calc
      Module.finrank K W = Module.finrank K splitIsotropic := by
        exact (LinearMap.finrank_range_of_inj
          (f := LinearMap.inr K (Module.Dual K W) W)
          LinearMap.inr_injective).symm
      _ = Module.finrank K (splitIsotropic.map e.symm.toLinearMap) := by
        symm
        exact LinearEquiv.finrank_map_eq e.symm.toLinearEquiv splitIsotropic
      _ ≤ Q.wittIndex := Q.finrank_le_wittIndex hpre
  have hmap :
      (QuadraticForm.dualProd K W).IsTotallyIsotropic (Q.wittSubspace.map e.toLinearMap) := by
    intro x
    rcases x with ⟨x, hx⟩
    rcases hx with ⟨y, hy, rfl⟩
    exact (e.map_app y).trans (Q.wittSubspace_isTotallyIsotropic ⟨y, hy⟩)
  have hupper : Q.wittIndex ≤ Module.finrank K W := by
    calc
      Q.wittIndex = Module.finrank K Q.wittSubspace := by rw [Q.finrank_wittSubspace]
      _ = Module.finrank K (Q.wittSubspace.map e.toLinearMap) := by
        symm
        exact LinearEquiv.finrank_map_eq e.toLinearEquiv Q.wittSubspace
      _ ≤ Module.finrank K W :=
        finrank_le_of_isTotallyIsotropic_dualProd (K := K) (V := V) (W := W) hmap
  exact Nat.le_antisymm hupper hlower
end Spinor
