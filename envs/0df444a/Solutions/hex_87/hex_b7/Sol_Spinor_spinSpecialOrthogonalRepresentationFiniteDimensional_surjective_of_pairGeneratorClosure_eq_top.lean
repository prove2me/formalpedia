-- Prove2me | solution 1 for Spinor.spinSpecialOrthogonalRepresentationFiniteDimensional_surjective_of_pairGeneratorClosure_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:03:47.925308+00:00
-- url     : https://prove2.me/submissions/c91bfecb-189b-486e-944c-773e37f1849b

import Definitions.hex_3d.hex_cc.Def_Spinor_SpinRep
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.Finset.NoncommProd
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Transvection.Basic
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Theorems.hex_0f.hex_05.Thm_Spinor_spinSpecialOrthogonalPairGeneratorSet_subset_range

set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M) [Invertible (2 : R)]
variable {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable (Q : QuadraticForm K V) [Invertible (2 : K)] [FiniteDimensional K V]
namespace Spinor
theorem _root_.solution
    (hgen : Subgroup.closure (spinSpecialOrthogonalPairGeneratorSet (Q := Q)) = ⊤) :
    Function.Surjective (spinSpecialOrthogonalRepresentationFiniteDimensional (Q := Q)) := by
  have hrange :
      MonoidHom.range (spinSpecialOrthogonalRepresentationFiniteDimensional (Q := Q)) = ⊤ := by
    apply top_unique
    rw [← hgen]
    exact (Subgroup.closure_le (K := MonoidHom.range
      (spinSpecialOrthogonalRepresentationFiniteDimensional (Q := Q)))).2
      (spinSpecialOrthogonalPairGeneratorSet_subset_range (Q := Q))
  exact MonoidHom.range_eq_top.mp hrange
end Spinor
