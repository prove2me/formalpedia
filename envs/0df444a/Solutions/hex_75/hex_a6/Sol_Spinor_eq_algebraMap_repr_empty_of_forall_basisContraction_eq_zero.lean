-- Prove2me | solution 1 for Spinor.eq_algebraMap_repr_empty_of_forall_basisContraction_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:17:41.108279+00:00
-- url     : https://prove2.me/submissions/357a1cbe-7f31-419c-8265-700a008547f8

import Definitions.hex_ff.hex_c1.Def_Spinor_Basic
import Mathlib.Algebra.Algebra.Prod
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Projection
import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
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
namespace Spinor
theorem _root_.solution
    {W : Submodule K V} [Fintype I] (b : Module.Basis I K W)
    {x : IsotropicExteriorModel (K := K) W}
    (hx : ∀ i, contractionAction (K := K) W (b.coord i) x = 0) :
    x = algebraMap K _ ((b.ExteriorAlgebra.repr x) ∅) := by
  apply (b.ExteriorAlgebra).ext_elem
  intro s
  let m : IsotropicExteriorModel (K := K) W →ₗ[K] K :=
    (Finsupp.lapply s).comp (b.ExteriorAlgebra.repr).toLinearMap
  by_cases hs : s = ∅
  · subst hs
    have h1empty :
        (b.ExteriorAlgebra.repr (1 : IsotropicExteriorModel (K := K) W)) ∅ = 1 := by
      rw [show (1 : IsotropicExteriorModel (K := K) W) = b.ExteriorAlgebra ∅ by simp [basis_empty]]
      simpa using congrArg (fun f => f ∅) (b.ExteriorAlgebra.repr_self ∅)
    change m x = m (algebraMap K _ ((b.ExteriorAlgebra.repr x) ∅))
    rw [Algebra.algebraMap_eq_smul_one]
    simp [m, h1empty]
  · have hsne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs
    obtain ⟨i, hi⟩ := hsne
    let p : Module.End K (IsotropicExteriorModel (K := K) W) :=
      basisMembershipProjectorOp (K := K) (W := W) b ({i} : Finset I) i
    have hp : p x = 0 := by
      simp [p, basisMembershipProjectorOp, hx i]
    have hmp : m.comp p = m := by
      apply (b.ExteriorAlgebra).ext
      intro t
      by_cases hit : i ∈ t
      · simp [m, p, basisMembershipProjectorOp_apply_basis, hit]
      · have hts : t ≠ s := by
          intro hts
          exact hit (hts ▸ hi)
        simp [m, p, basisMembershipProjectorOp_apply_basis, hit, hts]
    have hm : m x = 0 := by
      have hm0 : m (p x) = 0 := by simpa [m] using congrArg (fun y => m y) hp
      have hmpx : m (p x) = m x := by
        simpa [LinearMap.comp_apply] using congrArg (fun f => f x) hmp
      exact hmpx ▸ hm0
    have h1s :
        (b.ExteriorAlgebra.repr (1 : IsotropicExteriorModel (K := K) W)) s = 0 := by
      rw [show (1 : IsotropicExteriorModel (K := K) W) = b.ExteriorAlgebra ∅ by simp [basis_empty]]
      simpa [hs] using congrArg (fun f => f s) (b.ExteriorAlgebra.repr_self ∅)
    change m x = m (algebraMap K _ ((b.ExteriorAlgebra.repr x) ∅))
    refine hm.trans ?_
    rw [Algebra.algebraMap_eq_smul_one]
    simp [m, h1s]
end Spinor
