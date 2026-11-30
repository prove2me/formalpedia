-- Prove2me | solution 1 for ExteriorAlgebra.topExteriorCoeff_eq_zero_of_mem_exteriorPower_ne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:17:13.823135+00:00
-- url     : https://prove2.me/submissions/d9e0f2e9-42d6-4a6d-983e-ccbd8e805fca

import Definitions.hex_ff.hex_c1.Def_Spinor_Basic
import Mathlib.Algebra.Algebra.Prod
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Projection
import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
attribute [local simp] QuadraticForm.isTotallyIsotropic_bot



set_option autoImplicit false
open ExteriorAlgebra
open Classical
universe uK uM
variable {K : Type uK} [Field K]
variable {M : Type uM} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace ExteriorAlgebra
theorem _root_.solution
    {m : ℕ} (hm : m ≠ Module.finrank K M)
    {x : ExteriorAlgebra K M} (hx : x ∈ ⋀[K]^m M) :
    topExteriorCoeff (K := K) (M := M) x = 0 := by
  let b := Module.finBasis K M
  let F : ↥(⋀[K]^m M) →ₗ[K] K :=
    (topExteriorCoeff (K := K) (M := M)).comp (Submodule.subtype (⋀[K]^m M))
  have hF : F = 0 := by
    refine (b.exteriorPower m).ext fun s => ?_
    change topExteriorCoeff (K := K) (M := M)
        (((b.exteriorPower m) s : ↥(⋀[K]^m M)) : ExteriorAlgebra K M) = 0
    rw [← ExteriorAlgebra.basis_eq_coe_basis]
    apply topExteriorCoeff_finBasis_ne_univ
    intro hs
    apply hm
    calc
      m = s.val.card := s.property.symm
      _ = (Finset.univ : Finset (Fin (Module.finrank K M))).card := by rw [hs]
      _ = Module.finrank K M := by simp

  simpa [F] using congrArg (fun f : ↥(⋀[K]^m M) →ₗ[K] K => f ⟨x, hx⟩) hF
end ExteriorAlgebra
