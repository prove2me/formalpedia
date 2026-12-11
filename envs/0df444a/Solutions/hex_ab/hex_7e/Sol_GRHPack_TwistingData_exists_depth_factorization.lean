-- Prove2me | solution 1 for GRHPack.TwistingData.exists_depth_factorization
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-10T20:29:42.152189+00:00
-- url     : https://prove2.me/submissions/dae359b4-7158-4deb-af66-5e6fbaa888f3

import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Algebra.Field
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Central.Matrix
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.GradedMonoid
import Mathlib.Algebra.Group.NatPowAssoc
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Translate
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.LieRinehartAlgebra.Defs
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.LinearMap.Polynomial
import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs
import Mathlib.Algebra.NonAssoc.PreLie.Basic
import Mathlib.Algebra.Notation.Indicator
import Mathlib.Algebra.Notation.Support
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Group.Cone
import Mathlib.Algebra.Order.Quantale
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.Module.FiniteDimensional
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Ring.CentroidHom
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Algebra.Ring.Semireal.Defs
import Mathlib.Algebra.Star.Pi
import Mathlib.Analysis.BoxIntegral.UnitPartition
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.CategoryTheory.Action.Concrete
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Countable
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Grp
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.FinEnum
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finsupp.PWO
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.FunLike.Fintype
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Star
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Rat.Cast.OfScientific
import Mathlib.Data.Rat.Star
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Operations
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Module
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.LinearAlgebra.PiTensorProduct.Dual
import Mathlib.LinearAlgebra.RootSystem.Defs
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.NumberTheory.NumberField.DirichletDensity
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.Order.CompletePartialOrder
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Artinian.Instances
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.Coalgebra.Hom
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.IdealFilter.Basic
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.LocalRing.Defs
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import Mathlib.RingTheory.PowerBasis
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.SimpleModule.IsAlgClosed
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Trace.Defs
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.Valuation.Extension
import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Cases
import Mathlib.Tactic.Have
import Mathlib.Tactic.Monotonicity.Basic
import Mathlib.Tactic.NormNum.BigOperators
import Mathlib.Tactic.Peel
import Mathlib.Tactic.Replace
import Mathlib.Tactic.Rify
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Algebra.ValuativeRel.ValuativeTopology
import Mathlib.Topology.Algebra.Valued.ValuationTopology
import Mathlib.Topology.Algebra.Valued.ValuedField
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Infsep
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.UnitInterval
import Definitions.hex_5b.hex_e4.Def_GRHPackT097
import Definitions.hex_22.hex_bd.Def_GRHPackT098
import Theorems.hex_7c.hex_f3.Thm_GRHPack_TwistingData_root_lemma

set_option maxHeartbeats 4000000

namespace GRHPack
-- module Solutions.GRHPack.New.TwistedHecke.TwistingData
attribute [-instance] _root_.GRHPack.Parameters.instSMulΦFinPlaceE _root_.GRHPack.QZChar.instNonarchimedeanGroup _root_.GRHPack.QuadField.instNeZeroNat _root_.GRHPack.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHPack.addCommGroupH _root_.GRHPack.adeleAlgebra _root_.GRHPack.fintypeLinearHom _root_.GRHPack.fintypeStableSubspace _root_.GRHPack.instAlgebraPointFn _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instCoeFunFunctorForall_solutions _root_.GRHPack.instCoeFunHomFunctorForallObj_solutions _root_.GRHPack.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHPack.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instContinuousConstSMul_solutions _root_.GRHPack.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instCountableSubtypeMemSubgroup_solutions _root_.GRHPack.instCountable_solutions _root_.GRHPack.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHPack.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHPack.instFactIsOpenCoeSubgroup_solutions _root_.GRHPack.instFactNeENNRealOfNatTop_solutions _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFactPrimeValNat_solutions _root_.GRHPack.instFiniteIndexGeneralLinearGroupFinParahoricOfFiniteResidueField _root_.GRHPack.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHPack.instIsAddHaarMeasureProdVolume_solutions _root_.GRHPack.instIsAlgebraicRingOfIntegers_solutions _root_.GRHPack.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHPack.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHPack.instIsDomainPreTilt_solutions _root_.GRHPack.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHPack.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHPack.instIsPrecompleteOfFinite_solutions _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instModuleHOfCoeffAction _root_.GRHPack.instNeZeroMeasureQms _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNontrivial𝔸f _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSMulDistribClass_solutions _root_.GRHPack.instSecondCountableTopologySubtypeMem_new _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instStarRingResidueField_solutions _root_.GRHPack.instStarRingRingOfIntegers_solutions _root_.GRHPack.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHPack.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHPack.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isProper_pi _root_.GRHPack.locallyCompactSpace_of_isClosed _root_.GRHPack.smulSubgroupSelf _root_.GRHPack.wittAction
attribute [-simp] _root_.GRHPack.CMLattice.monomialDeg _root_.GRHPack.IsClassFunction _root_.GRHPack.PeriodPair.IsIsogeny _root_.GRHPack.QuadField.four_dvd_d_add_one _root_.GRHPack.Subgroup.FixesLeft _root_.GRHPack.adicFiltration _root_.GRHPack.algebraMap_pow_card_pred_eq_one _root_.GRHPack.circleChar_inv_apply _root_.GRHPack.coe_fourierChar_eq_exp _root_.GRHPack.coeff_one_subst _root_.GRHPack.conjugate_ne_self _root_.GRHPack.constantCoeff_rescale _root_.GRHPack.constantCoeff_subst_eq _root_.GRHPack.constantCoeff_subst_mv _root_.GRHPack.entryMask _root_.GRHPack.intDiagonal _root_.GRHPack.inverse_star_unit _root_.GRHPack.lowerMask _root_.GRHPack.map_star_complex _root_.GRHPack.mem_OC _root_.GRHPack.mv_constantCoeff_eq _root_.GRHPack.norm_fromBlocks _root_.GRHPack.pderiv_subst _root_.GRHPack.piUnits_val_apply_ne_zero _root_.GRHPack.pow_pred_eq_one_iff _root_.GRHPack.relEval _root_.GRHPack.rescale_smul _root_.GRHPack.smul_algebraMap_eq_algebraMap_smul _root_.GRHPack.smul_natCast' _root_.GRHPack.sphereDensity _root_.GRHPack.subst_rescale_eq_subst_smul _root_.GRHPack.trivialHecke _root_.GRHPack.twoPowDiagConj
set_option maxSynthPendingDepth 3

open GRHPack

/-! Part of: A Frobenius-twisted Hecke operator has small elementary divisors (see
New.Columns.TwistedHeckeType).

This file: Frobenius-twisted circle of letters: action, depth, excess, weight conditions, basic
properties. -/

noncomputable section

open _root_.Fintype _root_.GRHPack.Finset _root_.Finset _root_.MvPolynomial _root_.GRHPack.Matrix _root_.Matrix _root_.IsLocalRing _root_.Ideal
variable (k N) (W R R' : Type) [CommRing W] [IsLocalRing W] [CommRing R] [CommRing R']
  (φ : R →+* R')
attribute [local simp ←] prod_pow_eq_pow_sum add_assoc coeff_map Quotient.eq_zero_iff_dvd
attribute [local simp] polyOfCoeffs exponentOf Finsupp.weight_eq_sum prod_prod_type_right
  Fintype.prod_ite_zero prod_univ_sum sum_prod_type_right diagonal_apply linSubst_mul map_bind₁
  AlgHom.ext_iff smul_eq_C_mul

namespace TwistingData

variable {k N W R R'} [NeZero N] (T : TwistingData N W R) (n r : ℕ) (i) (a a' :
  Fin k) {τ} (g : GL (Fin k) W) (s : ZMod N) (x : Fin k × _)

attribute [local simp] symPowMatrix linSubst polyAction kroneckerPi letterRep pow_mul' excessWeight
  depth blockDiagonal mulVec_eq_sum
attribute [local grind!] TwistingData le_self_pow NeZero

omit [NeZero N] in
lemma frobenius_pow_congr x : ↑T.p ∣ T.ι (s + n) x - T.ι s x ^ T.P ^ n := have := T.frobenius_congr
             by induction n <;> simp_all [pow_succ']

variable {n r i a a' g x}

omit [NeZero N] in
lemma w_ne_zero [CharZero R] : T.w ≠ 0 := by grind [Nat.cast_inj, T.prime.pos]

lemma p_dvd_letterMatrix_of_mem_parahoric (hg : g ∈ parahoric W τ) i j (h : ite (T.isEven s)
  (τ i < τ j) (τ j < τ i)) : ↑T.p ∣ T.letterMatrix s g i j := ((isUnit_one_sub_self_of_mem_nonunits
  _ (pow_mem_of_mem _ ((residue_eq_zero_iff (ite (T.isEven s) _ g⁻¹.1ᵀ i j)).1 (by
  split_ifs at * <;> apply_rules [inv_mem hg])) (T.q - 1) (by grind))).map (T.ι s)).dvd_mul_right.1
  (by simpa [letterMatrix, mul_sub, mul_pow_sub_one, T.prime.ne_zero] using
  T.frobenius_pow_congr N ..)

lemma diagonal_pow_depth (x : R) : diagonal (x ^ T.depth k n r ·) = kroneckerPi fun s ↦
  symPowMatrix n (diagonal (n := Fin k) (x ^ T.deepIndicator r ⟨·, s⟩)) := by ext; simp [apply_ite,
  -aeval_eq_bind₁, aeval_monomial, C_mul_X_eq_monomial, monomial_pow, ← monomial_sum_prod]; grind

/-- For a coefficient vector F, g sends ∑_β F(β) x^β to ∑_β (ρ(g)F)(β) x^β: the matrix ρ(g) =
`TwistingData.letterRep` n g represents the action on forms of degree n in each letter. -/
lemma polyAction_polyOfCoeffs F : T.polyAction g (polyOfCoeffs F) =
  polyOfCoeffs (T.letterRep n g *ᵥ F) := by
  simpa [monomial_eq, coeff_map, -univ_eq_attach] using congr(∑ α, F α • ∏ s, rename (·, s)
    $(sum_monomials_eq_of_isHomogeneous ((α s).isHomogeneous_linSubst (T.letterMatrix s g)))).symm

lemma letterRep_map : (T.map φ).letterRep n g = (T.letterRep n g).map φ := by aesop

lemma five_mul_P_pow_le_q : 5 * T.P ^ s.val ≤
  T.q := by grw [T.five_le_P, ← pow_succ', q]; gcongr <;> grind

lemma excessWeight_mem_Icc : T.excessWeight i a a' x ∈ Set.Icc (-5⁻¹) 1 :=
  (unitInterval.div_mem (by simp) (by simp)
  (Nat.mono_cast (T.five_mul_P_pow_le_q (x.2 - i)))).elim (by simp [sub_div, ite_div]; grind)
end TwistingData
end

end GRHPack
namespace GRHPack
-- module Solutions.GRHPack.New.TwistedHecke.ElementaryDivisors
attribute [-instance] _root_.GRHPack.Parameters.instSMulΦFinPlaceE _root_.GRHPack.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHPack.QZChar.instNonarchimedeanGroup _root_.GRHPack.QuadField.instNeZeroNat _root_.GRHPack.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHPack.addCommGroupH _root_.GRHPack.adeleAlgebra _root_.GRHPack.instAlgebraPointFn _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instCharZeroLocField _root_.GRHPack.instCoeFunFunctorForall_solutions _root_.GRHPack.instCoeFunHomFunctorForallObj_solutions _root_.GRHPack.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHPack.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instContinuousConstSMul_solutions _root_.GRHPack.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instCountableSubtypeMemSubgroup_solutions _root_.GRHPack.instCountable_solutions _root_.GRHPack.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHPack.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHPack.instDistribMulActionGForall𝔸 _root_.GRHPack.instFactIsOpenCoeSubgroup_solutions _root_.GRHPack.instFactNeENNRealOfNatTop_solutions _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFactPrimeValNat_solutions _root_.GRHPack.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHPack.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFiniteSubmoduleElemMvPolynomialHomogeneousSubmodule _root_.GRHPack.instFinite𝔸f _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHPack.instIsAddHaarMeasureProdVolume_solutions _root_.GRHPack.instIsAlgebraicRingOfIntegers_solutions _root_.GRHPack.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHPack.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHPack.instIsDomainPreTilt_solutions _root_.GRHPack.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHPack.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHPack.instIsPrecompleteOfFinite_solutions _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instModuleHOfCoeffAction _root_.GRHPack.instNeZeroMeasureQms _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNontrivial𝔸f _root_.GRHPack.instNormedSpaceComplexSubmoduleElem _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSMulDistribClass_solutions _root_.GRHPack.instSecondCountableTopologySubtypeMem_new _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instStarRingRingOfIntegers_solutions _root_.GRHPack.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHPack.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHPack.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isProper_pi _root_.GRHPack.locallyCompactSpace_of_isClosed _root_.GRHPack.smulSubgroupSelf _root_.GRHPack.wittAction
attribute [-simp] _root_.GRHPack.CMLattice.monomialDeg _root_.GRHPack.DiscreteUnits.val_ofBase _root_.GRHPack.IsPullbackVia _root_.GRHPack.PeriodPair.IsIsogeny _root_.GRHPack.QZChar.abelianLift_mk _root_.GRHPack.QuadField.four_dvd_d_add_one _root_.GRHPack.Subgroup.FixesLeft _root_.GRHPack.circleChar_inv_apply _root_.GRHPack.coe_fourierChar_eq_exp _root_.GRHPack.coeff_one_subst _root_.GRHPack.conjugate_ne_self _root_.GRHPack.constantCoeff_rescale _root_.GRHPack.constantCoeff_subst_eq _root_.GRHPack.constantCoeff_subst_mv _root_.GRHPack.entryMask _root_.GRHPack.expU_zero _root_.GRHPack.intDiagonal _root_.GRHPack.inverse_star_unit _root_.GRHPack.lowerMask _root_.GRHPack.map_star_complex _root_.GRHPack.mem_OC _root_.GRHPack.mv_constantCoeff_eq _root_.GRHPack.norm_fromBlocks _root_.GRHPack.pderiv_subst _root_.GRHPack.piUnits_val_apply_ne_zero _root_.GRHPack.relEval _root_.GRHPack.relLength_bot _root_.GRHPack.rescale_smul _root_.GRHPack.smul_algebraMap_eq_algebraMap_smul _root_.GRHPack.smul_natCast' _root_.GRHPack.sphereDensity _root_.GRHPack.subst_rescale_eq_subst_smul _root_.GRHPack.trivialHecke _root_.GRHPack.twoPowDiagConj
set_option maxSynthPendingDepth 3

open GRHPack

/-! An approximate projector from averages over generic matrices. Conjugation-invariant linear forms
on polynomials in a generic Levi matrix split evaluation at the identity by weight, up to a
controlled power of p, and the resulting approximate projector onto forms nearly obeying the
Frobenius inequalities shows that the two halves of the Hecke operator pair almost perfectly. The
Schur algebra as dual of polynomials in a generic matrix, spanned by finite points in low degree,
and truncation by weights are known. Related work: Benson–Doty, Schur–Weyl duality over finite
fields, 2009; Green, Polynomial representations of GL_n, 1980; Donkin, On Schur algebras and related
algebras I, 1986.

Part of: A Frobenius-twisted Hecke operator has small elementary divisors (see
New.Columns.TwistedHeckeType).

This file: Twisted Hecke operator has small elementary divisors; approximate projector; Smith form
of ends. -/

namespace TwistingData

open _root_.MvPolynomial _root_.GRHPack.Matrix _root_.Matrix _root_.IsLocalRing _root_.Function _root_.Module _root_.Matrix.Module _root_.PiTensorProduct _root_.GRHPack.Finset _root_.Finset _root_.Fintype _root_.Kronecker _root_.Equiv
  _root_.GRHPack.ClassMean _root_.GRHPack.Ideal _root_.Ideal _root_.Pointwise MatMul
attribute [local simp] dotProduct prod_prod_type prod_eq_zero_iff mul_sum sum_mul vecMul
  sum_prod_type mulVec polyOfCoeffs Matrix.map IsConcreteLE.le_iff Submodule.mem_sup_left
attribute [local simp ←] map_mul kroneckerPi_mul Matrix.mul_apply
attribute [-simp] Matrix.one_apply _root_.map_inv
attribute [local grind] dvd_trans deepIndicator twoBlock pow_mul pow_dvd_pow dvd_mul_of_dvd_right
  dvd_def
variable {N k n W O X E H} [NeZero N] [CommRing W] [IsLocalRing W] [CommRing O] [IsDomain O]
  [ValuationRing O] (T : TwistingData N W O) (c : ℕ) {a r : Fin k} [Fintype X]
  [Fintype E] (Q M : Matrix (X × (ZMod N → Monomials (Fin k) n)) E O) (R β : type_of% Qᵀ)

omit [Fintype E] in
lemma card_le_finrank_translatesIn {s G B} (h : ∀ j ∈ s, ∀ i, (R * Q) i j = ite (i = j) 1 0)
    (hs : ∀ j ∈ s, ∀ x, Q.col j ∘ (x, ·) ∈ T.translatesIn n G (maximalIdeal O) B) :
    #s ≤ finrank (ResidueField O) (X → (map (residue O) T).translatesIn n G ⊥ B) :=
  card_coe s ▸ LinearIndependent.fintype_card_le_finrank (b := fun j x ↦ ⟨residue O ∘ Q.col j ∘ (x,
  ·), by simp_all [translatesIn, letterRep_map, ← map_sum]⟩)
  (linearIndependent_iff.2 fun g hg i ↦ by simpa [mul_sum _, sum_comm, mul_left_comm, h,
  ← mul_sum, ← map_sum] using congr(∑ y, residue O (R i y) * ($hg y.1).1 y.2))

variable [CharZero O]

/-- Let a<r, all r-depths ≤x, e↦(s(e), g_e⁻¹𝒫) onto, 𝒫 the two-block parahoric. The matrix of
φ↦(w^{depth}ρ(g_e)φ(s(e)))_e is Qd, Q left invertible, det d ∣ w^{|X|∑_{τ<x}dim V_τ} (V_τ: residue
forms with all GL_k(W)-translates of depth ≥τ), and values of Q satisfy `TwistingData.excessCond`
modulo w^c at each e for h≥2c. -/
lemma exists_depth_factorization_oai (ha : a < r) {x} (hm : ∀ β, T.depth k n r β ≤ x) (s : E → X) (g : E
  → _) (hs : Surjective fun e ↦ ((s e, ⟦(g e)⁻¹⟧) : X × _ ⧸ parahoric W (twoBlock k r))) : ∃ (Q d :
  Matrix _ _ O) (R : type_of% Qᵀ), (Q * d = of fun (e, α) (x, β) ↦ ite (s e = x) ((diagonal (T.w ^
  T.depth k n r ·) * T.letterRep n (g e) :) α β) 0) ∧ d.det ∣ T.w ^ ∑ τ ∈ range x,
  finrank (ResidueField O) (X → (map (residue O) T).deepForms k n r τ) ∧ R * Q = 1 ∧
  ∀ j e {h : ℝ}, 2 * c ≤ h → (Q *ᵥ j) ∘ (e, ·) ∈ T.excessCond n a r (span {T.w ^ c}) h := by
  set J := of _
  have hJ φ e : (J *ᵥ φ) ∘ (e, ·) = _ *ᵥ φ ∘ _ := funext (by simp [J, -diagonal_mul]; tauto)
  have hf {z φ} (h : ∀ y, z ∣ (J *ᵥ φ) y) x γ β :
      z ∣ T.w ^ T.depth k n r β * (T.letterRep n γ *ᵥ φ ∘ (x, ·)) β := by
    obtain ⟨e, rfl, he⟩ := by simpa [QuotientGroup.eq] using hs (x, ↑γ⁻¹)
    choose A hA using show ∀ s i j,
      T.w ^ T.deepIndicator r (j, s) ∣ T.w ^ T.deepIndicator r (i, s) * T.letterMatrix s
      (g e * γ⁻¹)⁻¹ i j by grind [p_dvd_letterMatrix_of_mem_parahoric, inv_mem, w_sq]
    rw [← mulVec_diagonal (_ ^ T.depth k n r ·), ← inv_mul_cancel_right γ, map_mul, mulVec_mulVec, ←
      mul_assoc, (?_ : diagonal _ * _ = kroneckerPi (symPowMatrix n ∘ of ∘ A) * _), mul_assoc,
      ← mulVec_mulVec, ← hJ]
    exact dvd_sum (by grind)
    simp [letterRep, diagonal_pow_depth]; congr! 3
    ext; simpa [mul_comm] using hA ..
  have ⟨U, _, D, _, e, _⟩ := isValuationPair_top.hermite
    (.ofSurjective _ ((Prod.fst_surjective.comp hs).prodMap surjective_id)) J
  obtain ⟨K, -, P, -, t, rfl⟩ := isValuationPair_top.smith_normal_form D
  have h0 i := @hf (t i) (P.2ᵀ i) (by simp [e, ← Matrix.mul_assoc])
  choose t' ht using fun i ↦ by simpa using show t i ∣ (P.1 * T.w ^ x • P.2) i i from (dvd_sum
    fun ⟨y, β⟩ _ ↦ by grw [h0 i y 1 β, hm]; simp [-mulVec])
  refine ⟨_, _, U.2.submatrix _ id, e.symm, ?_, by
    simpa [← submatrix_mul] using submatrix_one_embedding _, fun j _ _ _ l hl β ⟨i, h⟩ ↦ ?_⟩
  simp [-finrank_pi_fintype, -prod_prod_type]
  grw [prod_dvd_prod_of_dvd _ (T.w ^ #{τ ∈ range x | ¬t · ∣ T.w ^ τ}) fun i _ ↦ by
    set m := #_
    grind [@card_le_card _ (range (m + 1))]]
  erw [prod_pow_eq_pow_sum, sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
  gcongr; exact T.card_le_finrank_translatesIn P.2 P.1 (by simp [one_apply]) fun i hi y γ _ β hβ e ↦
    (mem_filter.1 hi).2 ((e.dvd_mul_right.1 (h0 ..)).trans (pow_dvd_pow _ hβ.le))
  -- `J` takes `P⁻¹ t' K⁻¹ j` to `w ^ x` times the value at `j` of the primitive factor
  have hφ := congr($e *ᵥ P.2 *ᵥ diagonal t' *ᵥ K.2 *ᵥ j)
  simp [← mul_assoc (diagonal t), ← ht, ← smul_one_eq_diagonal] at hφ
  rw [mem_span_singleton, ← mul_dvd_mul_iff_left (pow_ne_zero x T.w_ne_zero), ← pow_add, ←
    smul_eq_mul, ← Pi.smul_apply, ← mulVec_smul, ← Pi.smul_comp, ← hφ, ← mulVec_mulVec, hJ,
    mulVec_mulVec, Commute.left_comm, ← map_mul, ← mulVec_mulVec, mulVec_diagonal]
  -- a term least for valuation plus weight `ω` among all translates of `F` weighs at least `x`
  set F := _ ∘ _
  let ω y := T.deepIndicator r y - T.excessWeight i a r y / 2
  choose l L g G using fun γ ↦ @Nat.exists_not_and_succ_of_not_zero_of_exists (fun l ↦ ∃ g, ¬T.w ^
    l ∣ (T.letterRep n g *ᵥ F) γ ∨ ⌈x - (exponentOf γ).weight ω⌉₊ < l) (by simp) ⟨_, 1, .inr .refl⟩
  let ⟨γ, H⟩ := (@Finite.exists_min _ _ _ ⟨β⟩ _ fun γ ↦
    l γ + (exponentOf γ).weight ω).imp fun _ M g δ ↦
    (pow_dvd_pow _ (Nat.ceil_le.2 (sub_le_iff_le_add.2 (M δ)))).trans (by_contra (L δ ⟨g, .inl ·⟩))
  have := (G γ).imp_left fun hg ↦ And.intro (fun d : _ ≤ x ↦ hg (by
    grw [← mul_dvd_mul_iff_left (pow_ne_zero _ T.w_ne_zero), ← @hf (_ ^ x), ← pow_add, ← d]
    simp [hφ, -mulVec])) (T.root_lemma i ha.ne 0 ω _ (f := polyOfCoeffs (T.letterRep n (g γ) *ᵥ F))
    (fun g _ ↦ by simpa [↓polyAction_polyOfCoeffs, -mulVec] using
    (_root_.sum_mem fun _ _ ↦ monomial_mem_gaussFiltration (H ..)))
    (by simpa [coeff_sum]) rfl (by simp [ω, deepIndicator]; grind [excessWeight_mem_Icc]))
  grw [← H, ← pow_add, pow_dvd_pow]
  simp [← add_assoc, ω, depth, Finsupp.weight_eq_sum, mul_sub, mul_div, ← sum_div] at this h ⊢
  rify at *; grind [Nat.le_ceil]
  simp [commute_iff_eq, letterRep, diagonal_pow_depth]; congr! 3
  ext; simp [letterMatrix, -coe_units_inv]; clear * - hl; grind [hl _, inv_mem hl _,
    transpose_apply]

end TwistingData

end GRHPack
theorem solution.{u_1, u_2} : type_of% @GRHPack.TwistingData.exists_depth_factorization_oai.{u_1, u_2} := @GRHPack.TwistingData.exists_depth_factorization_oai.{u_1, u_2}
