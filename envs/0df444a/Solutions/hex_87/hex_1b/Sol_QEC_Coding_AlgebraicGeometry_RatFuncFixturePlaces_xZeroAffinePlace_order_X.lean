-- Prove2me | solution 1 for QEC.Coding.AlgebraicGeometry.RatFuncFixturePlaces.xZeroAffinePlace_order_X
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T19:51:30.942444+00:00
-- url     : https://prove2.me/submissions/5df6b558-6713-4591-8e94-d2a17629e393

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.RatFunc.Valuation
import Mathlib.NumberTheory.FunctionField
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Polynomial.Quotient
import Definitions.hex_76.hex_db.Def_QEC_Coding_AlgebraicGeometry_Places_AffineGlobalPlace
import Definitions.hex_6e.hex_2f.Def_QEC_Coding_AlgebraicGeometry_Places_AffinePlaceDegree
import Definitions.hex_69.hex_37.Def_QEC_Coding_AlgebraicGeometry_Places_InverseInfinityFibre
import Definitions.hex_4f.hex_08.Def_QEC_Coding_AlgebraicGeometry_Places_RationalIntegralClosure
import Definitions.hex_18.hex_eb.Def_QEC_Coding_AlgebraicGeometry_Places_RationalFieldPlaces
import Theorems.hex_5d.hex_8a.Thm_QEC_Coding_AlgebraicGeometry_RatFuncFixturePlaces_xZeroAffinePlace_intValuation_imageX
import Theorems.hex_45.hex_83.Thm_QEC_Coding_AlgebraicGeometry_AffinePlace_globalPlace_order_of_integral
import Theorems.hex_42.hex_9e.Thm_QEC_Coding_AlgebraicGeometry_RatFuncFixtureDirectIntegralClosure_algebraMap_directIntegralClosureEquiv


set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry QEC.Coding.AlgebraicGeometry.RatFuncFixturePlaces
open scoped Polynomial RatFunc WithZero
open RatFuncFixtureDirectIntegralClosure
attribute [local instance] QEC.Coding.AlgebraicGeometry.RatFuncFixturePlaces._p2m_local_instance_59938da7a3_22
attribute [local instance] QEC.Coding.AlgebraicGeometry.RatFuncFixturePlaces.oldRationalAlgebra
attribute [local instance] QEC.Coding.AlgebraicGeometry.RatFuncFixturePlaces.oldPolynomialAlgebra
attribute [local instance] QEC.Coding.AlgebraicGeometry.RatFuncFixturePlaces.oldScalarTower
attribute [local instance] QEC.Coding.AlgebraicGeometry.RatFuncFixturePlaces.oldFunctionField
attribute [local instance] QEC.Coding.AlgebraicGeometry.RatFuncFixturePlaces.oldSeparable
attribute [local instance] QEC.Coding.AlgebraicGeometry.RatFuncFixturePlaces.oldFractionRing
attribute [local instance] QEC.Coding.AlgebraicGeometry.RatFuncFixturePlaces.directConstantAlgebra
namespace QEC.Coding.AlgebraicGeometry.RatFuncFixturePlaces
theorem _root_.solution :
    GlobalPlace.order (AffinePlace.globalPlace K F xZeroAffinePlace) RatFunc.X = 1 := by
  rw [← RatFunc.algebraMap_X, ← algebraMap_directIntegralClosureEquiv]
  rw [AffinePlace.globalPlace_order_of_integral,
    xZeroAffinePlace_intValuation_imageX, WithZero.log_exp]
  norm_num
end QEC.Coding.AlgebraicGeometry.RatFuncFixturePlaces
