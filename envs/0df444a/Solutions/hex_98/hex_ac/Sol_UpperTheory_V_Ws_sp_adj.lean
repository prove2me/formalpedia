-- Prove2me | solution 1 for UpperTheory.V.Ws.sp_adj
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-06T09:20:19.573349+00:00
-- url     : https://prove2.me/submissions/6e0fcee2-ceac-44c3-a3f1-780daaae7355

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
theorem solution {g : M4 R} (h : IsGSp 1 g) : IsGSp 1 (adj g) := by
  have aa : ∀ X : M4 R, UpperTheory.V.GradeZeroInterpolatingElement.adj (UpperTheory.V.GradeZeroInterpolatingElement.adj X) = X := by
    intro X
    ext i j
    fin_cases i <;> fin_cases j <;> simp [UpperTheory.V.GradeZeroInterpolatingElement.adj, UpperTheory.V.GradeZeroInterpolatingElement.sgn]
  unfold UpperTheory.V.GradeZeroInterpolatingElement.IsGSp at *
  rw [aa, one_smul]
  rw [one_smul] at h
  exact mul_eq_one_comm.mp h
