-- Prove2me | solution 3 for QEC.Coding.AlgebraicGeometry.AffinePlace.divisorDegree_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:40:09.16319+00:00
-- url     : https://prove2.me/submissions/92680241-c542-4a23-8de9-b4c3e8370d4a

import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Finiteness.Quotient
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Definitions.hex_dc.hex_24.Def_QEC_Coding_AlgebraicGeometry_Places_AffineResidue
import Definitions.hex_48.hex_29.Def_QEC_Coding_AlgebraicGeometry_Divisors_Divisor
import Definitions.hex_6e.hex_2f.Def_QEC_Coding_AlgebraicGeometry_Places_AffinePlaceDegree
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry
open scoped Polynomial RatFunc WithZero
open QEC.Coding.AlgebraicGeometry.AffinePlace
variable (k F : Type*)
variable [Field k] [Finite k] [Field F]
variable [Algebra k[X] F] [Algebra k⟮X⟯ F]
variable [IsScalarTower k[X] k⟮X⟯ F]
variable [_root_.FunctionField k F]
variable [Algebra.IsSeparable k⟮X⟯ F]
theorem solution (D : Divisor (carrier k F)) :
    divisorDegree k F D = Divisor.degree (residueDegree k F) D := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
