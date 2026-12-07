-- Prove2me | solution 2 for QEC.Coding.AlgebraicGeometry.AffinePlace.divisorDegree_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:25:09.370982+00:00
-- url     : https://prove2.me/submissions/870e5949-b0d1-4a9c-a8db-ee2cffca3187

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
theorem solution (D E : Divisor (carrier k F)) :
    divisorDegree k F (D + E) = divisorDegree k F D + divisorDegree k F E := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
