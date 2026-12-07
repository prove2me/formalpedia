-- Prove2me | solution 1 for UpperTheory.V.Ws.gsp_mul
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-06T09:20:15.980479+00:00
-- url     : https://prove2.me/submissions/ca894902-c5de-4cff-9b2a-8af38be5ee04

import Definitions.hex_6b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NearSplit
import Definitions.hex_70.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_SgnMulSelf
import Definitions.hex_f8.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_LMemMax
import Definitions.hex_b6.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FlagsAndDiagonals_WMConjDiagonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
open UpperTheory UpperTheory.V UpperTheory.V.Ws
variable {R R' : Type} [CommRing R] [CommRing R']
theorem solution {ν ν' : R} {g g' : M4 R} (h : IsGSp ν g) (h' : IsGSp ν' g') : IsGSp (ν * ν') (g * g') := by
  have am : ∀ X Y : M4 R, UpperTheory.V.GradeZeroInterpolatingElement.adj (X * Y) = UpperTheory.V.GradeZeroInterpolatingElement.adj Y * UpperTheory.V.GradeZeroInterpolatingElement.adj X := by
    intro X Y
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [UpperTheory.V.GradeZeroInterpolatingElement.adj, UpperTheory.V.GradeZeroInterpolatingElement.sgn, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  unfold UpperTheory.V.GradeZeroInterpolatingElement.IsGSp at *
  rw [am, mul_assoc, ← mul_assoc (UpperTheory.V.GradeZeroInterpolatingElement.adj g), h, smul_mul_assoc, one_mul, mul_smul_comm, h', smul_smul]
