-- Prove2me | solution 1 for Spinor.exists_evenHyperbolicCliffordParityProjector
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:23:27.385746+00:00
-- url     : https://prove2.me/submissions/c3a43d5b-012d-434d-9775-2bb1beaa989d

import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
import Theorems.hex_1b.hex_84.Thm_Spinor_coe_basisTransvectionSpinOfDistinctAux
import Theorems.hex_88.hex_52.Thm_Spinor_evenSplitSpin_smul_def
import Theorems.hex_32.hex_f5.Thm_Spinor_exists_evenSplitCliffordParityProjector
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
    ∃ a : CliffordAlgebra.even Q,
      (∀ x : evenExteriorSubmodule (K := K) W,
        evenHyperbolicCliffordAction (K := K) (Q := Q) (W := W) e a x = x) ∧
      ∀ x : oddExteriorSubmodule (K := K) W,
        oddHyperbolicCliffordAction (K := K) (Q := Q) (W := W) e a x = 0 := by
  obtain ⟨aSplit, haEven, haOdd⟩ :=
    exists_evenSplitCliffordParityProjector (K := K) (W := W)
  obtain ⟨a, ha⟩ := evenCliffordMap_surjective (K := K) (Q := Q) (W := W) e aSplit
  refine ⟨a, ?_, ?_⟩
  · intro x
    simpa [evenHyperbolicCliffordAction, ha] using haEven x
  · intro x
    simpa [oddHyperbolicCliffordAction, ha] using haOdd x
end Spinor
