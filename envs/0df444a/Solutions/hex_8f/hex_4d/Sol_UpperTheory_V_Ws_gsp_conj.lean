-- Prove2me | solution 1 for UpperTheory.V.Ws.gsp_conj
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-06T15:11:50.144338+00:00
-- url     : https://prove2.me/submissions/14a95e9a-c35a-405f-a0c6-2c8c537232e2

import Definitions.hex_6b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NearSplit
import Definitions.hex_70.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_SgnMulSelf
import Definitions.hex_f8.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_LMemMax
import Definitions.hex_b6.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FlagsAndDiagonals_WMConjDiagonal
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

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
theorem solution {ν : R} {m g : M4 R} (hm : IsGSp 1 m) (h : IsGSp ν g) : IsGSp ν (adj m * g * m) := by
  have am : ∀ X Y : M4 R, UpperTheory.V.GradeZeroInterpolatingElement.adj (X * Y) = UpperTheory.V.GradeZeroInterpolatingElement.adj Y * UpperTheory.V.GradeZeroInterpolatingElement.adj X := by
    intro X Y
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [UpperTheory.V.GradeZeroInterpolatingElement.adj, UpperTheory.V.GradeZeroInterpolatingElement.sgn, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  have aa : ∀ X : M4 R, UpperTheory.V.GradeZeroInterpolatingElement.adj (UpperTheory.V.GradeZeroInterpolatingElement.adj X) = X := by
    intro X
    ext i j
    fin_cases i <;> fin_cases j <;> simp [UpperTheory.V.GradeZeroInterpolatingElement.adj, UpperTheory.V.GradeZeroInterpolatingElement.sgn]
  unfold UpperTheory.V.GradeZeroInterpolatingElement.IsGSp at *
  rw [one_smul] at hm
  have hm' : m * UpperTheory.V.GradeZeroInterpolatingElement.adj m = 1 := mul_eq_one_comm.mp hm
  rw [am, am, aa]
  have e : UpperTheory.V.GradeZeroInterpolatingElement.adj m * (UpperTheory.V.GradeZeroInterpolatingElement.adj g * m) * (UpperTheory.V.GradeZeroInterpolatingElement.adj m * g * m)
      = UpperTheory.V.GradeZeroInterpolatingElement.adj m * (UpperTheory.V.GradeZeroInterpolatingElement.adj g * (m * UpperTheory.V.GradeZeroInterpolatingElement.adj m) * g) * m := by
    simp only [mul_assoc]
  rw [e, hm', mul_one, h, Matrix.mul_smul, mul_one, Matrix.smul_mul, hm]
