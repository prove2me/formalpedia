-- Prove2me | solution 1 for QEC.Coding.AlgebraicGeometry.DirectNormCount.direct_inertia_eq_actual_residue_extension_degree
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T21:27:07.131506+00:00
-- url     : https://prove2.me/submissions/32fb0fbb-0801-4afe-b4a2-820b7574ab62

import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Mathlib.NumberTheory.RamificationInertia.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Definitions.hex_6e.hex_2f.Def_QEC_Coding_AlgebraicGeometry_Places_AffinePlaceDegree
import Definitions.hex_c5.hex_15.Def_QEC_Coding_AlgebraicGeometry_Divisors_DirectNormCount

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry QEC.Coding.AlgebraicGeometry.DirectNormCount
open scoped Polynomial RatFunc nonZeroDivisors
variable (k F : Type*)
variable [Field k] [Finite k] [Field F]
variable [Algebra k[X] F] [Algebra k⟮X⟯ F]
variable [IsScalarTower k[X] k⟮X⟯ F]
variable [_root_.FunctionField k F]
variable [Algebra.IsSeparable k⟮X⟯ F]
attribute [local instance] QEC.Coding.AlgebraicGeometry.DirectNormCount._p2m_local_instance_154c3067f1_22
namespace QEC.Coding.AlgebraicGeometry.DirectNormCount
theorem _root_.solution
    (P : AffinePlace.carrier k F) :
    (directBasePrime k F P).inertiaDeg' P.asIdeal =
      P.asIdeal.inertiaDeg k[X] := by
  letI : Module.Finite k[X] (directRingOfIntegers k F) :=
    AffinePlace.finite_ringOfIntegers k F
  letI : Module.IsTorsionFree k[X] F :=
    Module.IsTorsionFree.trans_faithfulSMul k[X] k⟮X⟯ F
  letI : Algebra.IsIntegral k[X] (directRingOfIntegers k F) :=
    IsIntegralClosure.isIntegral_algebra k[X] F
  letI : P.asIdeal.LiesOver (directBasePrime k F P) := ⟨rfl⟩
  exact Ideal.inertiaDeg'_eq_inertiaDeg (directBasePrime k F P) P.asIdeal
end QEC.Coding.AlgebraicGeometry.DirectNormCount
