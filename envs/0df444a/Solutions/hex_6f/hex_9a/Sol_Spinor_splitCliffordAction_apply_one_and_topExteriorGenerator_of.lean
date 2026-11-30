-- Prove2me | solution 1 for Spinor.splitCliffordAction_apply_one_and_topExteriorGenerator_of
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:23:39.340569+00:00
-- url     : https://prove2.me/submissions/6ac446a8-c5e5-484c-9910-eeb902a7d046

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
namespace Spinor
theorem _root_.solution
    {W : Submodule K V} [FiniteDimensional K W]
    (s : spinGroup (QuadraticForm.dualProd K W)) (g : W ≃ₗ[K] W)
    (hs : spinSpecialOrthogonalRepresentationFiniteDimensional
          (Q := QuadraticForm.dualProd K W) s =
        dualProdSpecialOrthogonalOfLinearEquiv (K := K) g) :
    ∃ c : K,
      splitCliffordAction (K := K) W (s : CliffordAlgebra (QuadraticForm.dualProd K W)) 1 =
        c • (1 : IsotropicExteriorModel (K := K) W) ∧
      splitCliffordAction (K := K) W (s : CliffordAlgebra (QuadraticForm.dualProd K W))
          (ExteriorAlgebra.topExteriorGenerator (K := K) (M := W)) =
        (c * ↑(LinearEquiv.det g)) •
          ExteriorAlgebra.topExteriorGenerator (K := K) (M := W) := by
  obtain ⟨c, hc⟩ :=
    splitCliffordAction_eq_smul_exteriorMap_of_spinSpecialOrthogonalRepresentation_eq
      (K := K) (V := V) s g hs
  refine ⟨c, ?_, ?_⟩
  · simpa using congrArg (fun f : Module.End K (IsotropicExteriorModel (K := K) W) => f 1) hc
  · calc
      splitCliffordAction (K := K) W (s : CliffordAlgebra (QuadraticForm.dualProd K W))
          (ExteriorAlgebra.topExteriorGenerator (K := K) (M := W))
        = c • ExteriorAlgebra.map (g : W →ₗ[K] W)
            (ExteriorAlgebra.topExteriorGenerator (K := K) (M := W)) := by
              simpa using
                congrArg
                  (fun f : Module.End K (IsotropicExteriorModel (K := K) W) =>
                    f (ExteriorAlgebra.topExteriorGenerator (K := K) (M := W)))
                  hc
      _ = c • (↑(LinearEquiv.det g) •
            ExteriorAlgebra.topExteriorGenerator (K := K) (M := W)) := by
              rw [ExteriorAlgebra.map_topExteriorGenerator]
      _ = (c * ↑(LinearEquiv.det g)) •
            ExteriorAlgebra.topExteriorGenerator (K := K) (M := W) := by
              simpa [Units.smul_def, smul_smul, mul_comm]
end Spinor
