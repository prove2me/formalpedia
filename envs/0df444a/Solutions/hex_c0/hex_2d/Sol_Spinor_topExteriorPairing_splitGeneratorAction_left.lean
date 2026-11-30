-- Prove2me | solution 1 for Spinor.topExteriorPairing_splitGeneratorAction_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:18:52.502926+00:00
-- url     : https://prove2.me/submissions/4d1d684c-3d65-4c36-852c-9fb1f516074b

import Definitions.hex_ff.hex_c1.Def_Spinor_Basic
import Mathlib.Algebra.Algebra.Prod
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Projection
import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Theorems.hex_58.hex_3b.Thm_Spinor_topExteriorPairing_wedgeAction_left
import Theorems.hex_16.hex_7f.Thm_Spinor_topExteriorPairing_contractionAction_left
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
attribute [local simp] QuadraticForm.isTotallyIsotropic_bot



set_option autoImplicit false
open Spinor
open scoped DirectSum
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [Invertible (2 : K)]
namespace Spinor
theorem _root_.solution (W : Submodule K V)
    [FiniteDimensional K W] (z : Module.Dual K W × W)
    (x y : IsotropicExteriorModel (K := K) W) :
    ExteriorAlgebra.topExteriorPairing (K := K) (M := W)
        (splitGeneratorAction (K := K) W z x) y =
      ExteriorAlgebra.topExteriorPairing (K := K) (M := W) x
        (splitGeneratorAction (K := K) W z y) := by
  rcases z with ⟨d, w⟩
  simp [splitGeneratorAction, LinearMap.coprod_apply, map_add,
    topExteriorPairing_contractionAction_left (K := K) (W := W) d,
    topExteriorPairing_wedgeAction_left (K := K) (W := W) w]
end Spinor
