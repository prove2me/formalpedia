-- Prove2me | solution 2 for QEC.Coding.AlgebraicGeometry.GlobalPlace.GlobalAdeleWeilDifferential.smulWeil_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:45:23.406751+00:00
-- url     : https://prove2.me/submissions/853aacb1-cf56-4f68-affe-e52c51de1556

import Mathlib.LinearAlgebra.Dual.Lemmas
import Definitions.hex_95.hex_f1.Def_QEC_Coding_AlgebraicGeometry_Adeles_AdeleQuotient
import Definitions.hex_bc.hex_db.Def_QEC_Coding_AlgebraicGeometry_Adeles_AdeleWeilDifferential
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry
open scoped Polynomial RatFunc WithZero
noncomputable section
variable (k F : Type*) [Field k] [Finite k] [Field F]
variable [π : Algebra (Polynomial k) F] [ρ : Algebra (RatFunc k) F]
variable [τ : IsScalarTower (Polynomial k) (RatFunc k) F]
variable [φ : _root_.FunctionField k F]
variable [s : Algebra.IsSeparable (RatFunc k) F]
attribute [local instance] QEC.Coding.AlgebraicGeometry.globalAdeleWeilAlgebra
attribute [local instance] globalAdeleWeilAlgebra
attribute [local instance] QEC.Coding.AlgebraicGeometry.globalAdeleWeilScalarTower
attribute [local instance] globalAdeleWeilScalarTower
open QEC.Coding.AlgebraicGeometry.GlobalPlace
attribute [local instance] QEC.Coding.AlgebraicGeometry.GlobalPlace.globalAdeleWeilRiemannRochFiniteDimensional
attribute [local instance] globalAdeleWeilRiemannRochFiniteDimensional
variable [IsFullConstantField k F]
attribute [local instance] QEC.Coding.AlgebraicGeometry.GlobalPlace.globalAdeleDifferentialSpaceFinite
attribute [local instance] globalAdeleDifferentialSpaceFinite
open QEC.Coding.AlgebraicGeometry.GlobalPlace.GlobalAdeleWeilDifferential
variable {k F}
theorem solution (c : k)
    (omega : GlobalAdeleWeilDifferential k F)
    (a : GlobalAdele (k := k) (F := F)) :
    (smulWeil (algebraMap k F c) omega).toFun a = c • omega.toFun a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
