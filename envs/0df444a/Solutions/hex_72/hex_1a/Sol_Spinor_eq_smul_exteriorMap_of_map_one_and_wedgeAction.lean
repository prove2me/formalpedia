-- Prove2me | solution 1 for Spinor.eq_smul_exteriorMap_of_map_one_and_wedgeAction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:18:24.173758+00:00
-- url     : https://prove2.me/submissions/89ef398d-8872-4b6e-ae37-67fc3a61624d

import Definitions.hex_ff.hex_c1.Def_Spinor_Basic
import Mathlib.Algebra.Algebra.Prod
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Projection
import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Theorems.hex_3e.hex_30.Thm_QuadraticForm_IsMaximalTotallyIsotropic_map
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
attribute [local simp] QuadraticForm.isTotallyIsotropic_bot



set_option autoImplicit false
open Spinor
open scoped DirectSum
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [Invertible (2 : K)]
variable {I : Type*} [LinearOrder I]
omit [Invertible (2 : K)]
namespace Spinor
theorem _root_.solution
    {W : Submodule K V} (b : Module.Basis I K W) (g : W →ₗ[K] W)
    (φ : IsotropicExteriorModel (K := K) W →ₗ[K] IsotropicExteriorModel (K := K) W)
    (c : K)
    (h1 : φ 1 = algebraMap K _ c)
    (hι : ∀ w x, φ (wedgeAction (K := K) W w x) =
        wedgeAction (K := K) W (g w) (φ x)) :
    φ = c • (ExteriorAlgebra.map g).toLinearMap := by
  apply (b.ExteriorAlgebra).ext
  intro s
  induction s using Finset.induction_on with
  | empty =>
      simpa [basis_empty, Algebra.smul_def] using h1
  | @insert i s hi ih =>
      rcases basis_eq_unit_smul_wedge_basis_erase (K := K) (W := W) (b := b)
          (i := i) (s := insert i s) (by simp) with ⟨u, hu2, hu⟩
      have hmap :
          ExteriorAlgebra.map g (b.ExteriorAlgebra (insert i s)) =
            u • wedgeAction (K := K) W (g (b i))
              (ExteriorAlgebra.map g (b.ExteriorAlgebra s)) := by
        calc
          ExteriorAlgebra.map g (b.ExteriorAlgebra (insert i s))
              = ExteriorAlgebra.map g
                  (u • ((ExteriorAlgebra.ι K (b i)) * b.ExteriorAlgebra s)) := by
                    simpa [hi] using congrArg (ExteriorAlgebra.map g) hu
          _ = u • wedgeAction (K := K) W (g (b i))
                (ExteriorAlgebra.map g (b.ExteriorAlgebra s)) := by
                  simp [wedgeAction_apply, map_mul]
      calc
        φ (b.ExteriorAlgebra (insert i s))
            = u • φ (wedgeAction (K := K) W (b i) (b.ExteriorAlgebra s)) := by
                rw [hu, map_smul]
                simp [hi, wedgeAction_apply]
        _ = u • wedgeAction (K := K) W (g (b i)) (φ (b.ExteriorAlgebra s)) := by
              rw [hι]
        _ = u • wedgeAction (K := K) W (g (b i))
              (c • ExteriorAlgebra.map g (b.ExteriorAlgebra s)) := by
                simpa using congrArg
                  (fun y => u • wedgeAction (K := K) W (g (b i)) y) ih
        _ = c • ExteriorAlgebra.map g (b.ExteriorAlgebra (insert i s)) := by
              rw [hmap]
              simp [smul_smul, mul_comm]
end Spinor
