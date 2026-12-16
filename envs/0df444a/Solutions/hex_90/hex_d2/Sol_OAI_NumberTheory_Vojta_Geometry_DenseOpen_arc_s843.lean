-- Prove2me | solution 1 for OAI.NumberTheory.Vojta.Geometry.DenseOpen.arc_s843
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T00:13:53.353751+00:00
-- url     : https://prove2.me/submissions/51ce46e7-97b8-4e9b-b19a-f8d37be3a0c7

import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Epi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.RingHom
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Module.StablyFree.FreeOfInvertible
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.SpreadingOut
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Set.Finite.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.Congruence.Hom
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.DividedPowers.DPMorphism
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.IsPrincipal
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalProperties.ProjectiveDimension
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Regular.Free
import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.RingHom.EssFiniteType
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic.Abel
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.QuasiSeparated
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Spectral.Basic
import Mathlib.Topology.Spectral.ConstructibleTopology
import Definitions.hex_a6.hex_d8.Def_OAIQ843VT034

section
-- module Solutions.OAIQ843VT.Transcendence_Arith_Gauge_Exact
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cost and exact sequences

For induced gauges (restriction and quotient), the cost of the middle term
is at most the sum of costs, and conversely up to a dimension loss at infinity
(affecting only the archimedean places). The latter uses a pivot exchange argument.

Applications include the `Detect` lower bound and its stability under tensor product.

We also prove the cost formulas for tensor product, dual and copies.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical TensorProduct

variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

open Function (Exact Injective Surjective)

variable {U : Type*} [AddCommGroup U] [Module K U] {ι κ : Type*} {v : P}

/-! ## Global estimates -/

/-! ## Detection -/

variable {g : P → V → ℝ} {h : P → W → ℝ} {E F : P → ℝ}

/-! ## Tensor detection -/

/-! ## Tensor and related cost formulas -/

variable [Fintype ι] [DecidableEq ι]

variable [Fintype κ] [DecidableEq κ]

theorem det_dualBasis (b a : Basis ι K V) :
    b.dualBasis.det a.dualBasis = (b.det a)⁻¹ := by
  have hi := Basis.det_mul_det b a b
  rw [Basis.det_self] at hi
  rw [← eq_inv_of_mul_eq_one_right hi, Basis.det_apply, Basis.det_apply,
    ← Matrix.det_transpose (a.toMatrix b)]
  congr 1
  ext i j
  simp [Basis.toMatrix_apply, Basis.dualBasis_repr]

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Log_Pole
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.Scheme.pt.t2Space _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarFlatCxOfScalar _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarSingleOfScalar _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarStep _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.CxSh.instModuleCarrierGodDataOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instEssSurjModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFaithfulModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFullModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsEquivalenceModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instTopologicalSpaceTotal _root_.OAI.NumberTheory.Transcendence.Site.instEssSurjAbShSheafObjAddCommGrpCatAbFunctor _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallyInjectiveObjAddCommGrpCatAddMonoidHomCarrierTopologyUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallySurjectiveObjTopologyAddCommGrpCatAddMonoidHomCarrierUnitAssocAb _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pole test for vector bundles

A section of a vector bundle on an integral scheme is determined by its
germ at the generic point. In the locally Noetherian normal case,
the only obstructions to extending are at discrete valuation rings
among the stalks. Also apply to differential forms.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory Topology Filter

namespace AlgebraicGeometry.Scheme

universe u
variable (X : Scheme.{u}) {x y z : X}

lemma generizationOs_trans (h : y ⤳ x) (k : z ⤳ y) (r : X.Os x) :
    X.generizationOs (k.trans h) r = X.generizationOs k (X.generizationOs h r) := by
  suffices X.generizationOs (k.trans h) =
      (X.generizationOs k).comp (X.generizationOs h) by rw [this]; rfl
  apply ptOs_map_injective x
  rw [← pt.map_map, ptOs_map_generizationOs, ptOs_map_generizationOs, ptOs_map_generizationOs]

variable {X} in
lemma RegAt.generizationOs {r : X.Raw} (hr : X.RegAt x r) (h : y ⤳ x) :
    X.generizationOs h (r x) = r y := by
  obtain ⟨U, hx, f, hf⟩ := hr
  rw [hf x hx, hf y (h.mem_open U.isOpen hx)]
  exact X.presheaf.germ_stalkSpecializes_apply hx h f

lemma exists_generizationOs_prime (P : Ideal (X.Os x)) [P.IsPrime] :
    ∃ (y : X) (h : y ⤳ x), letI := (X.generizationOs h).toAlgebra
      IsLocalization.AtPrime (X.Os y) P := by
  let A := Localization.AtPrime P
  let j := algebraMap (X.Os x) A
  let w := (X.ptOs x).map j
  let y := w.support
  have h : y ⤳ x := (pt.support_ptOs x) ▸ (X.ptOs x).specializes_support_map j
  refine ⟨y, h, ?_⟩
  let g := X.generizationOs h
  let e : X.Os y →+* A := w.evalOs
  have he : e.comp g = j := by
    apply ptOs_map_injective x
    dsimp only [g]
    rw [← pt.map_map, ptOs_map_generizationOs]
    exact w.ptOs_map_evalOs
  have e_g (r) : e (g r) = j r := DFunLike.congr_fun he _
  have hu (r : P.primeCompl) : IsUnit (g r) := by
    rw [← isUnit_map_iff e, e_g]
    exact IsLocalization.map_units A r
  let k : A →+* X.Os y := IsLocalization.lift hu
  have hk : k.comp j = g := RingHom.ext fun r => IsLocalization.lift_eq hu r
  have ek : k.comp e = RingHom.id _ := by
    apply ptOs_map_injective y
    rw [pt.map_id, ← pt.map_map,
      show (X.ptOs y).map e = (X.ptOs x).map j from w.ptOs_map_evalOs, pt.map_map, hk]
    exact X.ptOs_map_generizationOs h
  have hke : Function.LeftInverse k e := fun r => DFunLike.congr_fun ek r
  let := g.toAlgebra
  refine ⟨⟨hu, fun r => ?_, fun {a b} h' => IsLocalization.exists_of_eq (S := A) ?_⟩⟩
  · obtain ⟨p, hp⟩ := IsLocalization.surj P.primeCompl (e r)
    refine ⟨p, hke.injective ?_⟩
    change e (r * g p.2) = e (g p.1)
    rw [map_mul, e_g, e_g]; exact hp
  · change j a = j b
    rw [← e_g, ← e_g]
    exact congrArg e h'

variable [IsIntegral X]

lemma genericFraction (x : X) :
    letI := (X.generizationOs (X.genericSpecializes x)).toAlgebra
    IsFractionRing (X.Os x) (X.Os (genericPoint X)) :=
  inferInstanceAs (IsFractionRing (X.presheaf.stalk x) X.functionField)

end AlgebraicGeometry.Scheme

namespace OAI.NumberTheory.Transcendence

section Normal

open IsLocalRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

open IsLocalization

universe s

/-- A Noetherian normal domain is the intersection of those prime localizations
that are DVRs. -/
lemma exists_dvr_pole (f : K) (hf : ¬ IsInteger R f) :
    ∃ (P : Ideal R) (_ : P.IsPrime),
      (∀ r : R, IsInteger R (r • f) → r ∈ P) ∧
      ∀ (S : Type s) [CommRing S] [IsDomain S] [IsLocalRing S]
        [Algebra R S] [IsLocalization.AtPrime S P], IsDiscreteValuationRing S := by
  let j := algebraMap R K
  let A := LinearMap.range (Algebra.linearMap R K)
  have den (g : K) (r : R) :
      r ∈ (⊥ : Submodule R (K ⧸ A)).colon {A.mkQ g} ↔ IsInteger R (r • g) := by
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot, ← map_smul]
    exact Submodule.Quotient.mk_eq_zero A
  obtain ⟨P, hP, hfP⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R (A.mkQ f)
    (mt (Submodule.Quotient.mk_eq_zero A).mp hf)
  obtain ⟨hp, t', ht'⟩ := isAssociatedPrime_iff.mp hP
  obtain ⟨t, rfl⟩ := A.mkQ_surjective t'
  refine ⟨P, hp, fun r h => hfP ((den _ _).mpr h), ?_⟩
  have iff_p (r : R) : r ∈ P ↔ IsInteger R (r • t) := by rw [ht', den]
  obtain ⟨u, hu⟩ := exists_integer_multiple (nonZeroDivisors R) t
  have hum := (iff_p _).mpr hu
  let M := Submodule.map (Algebra.linearMap R K) P
  -- If t·P ⊆ P, integrality would put t back in R.
  obtain ⟨y, hy, hy'⟩ : ∃ y ∈ M, t • y ∉ M := by
    by_contra! h
    have hne : M ≠ ⊥ := (Submodule.ne_bot_iff _).mpr
      ⟨j u, ⟨u, hum, rfl⟩, (map_ne_zero_iff j (IsFractionRing.injective R K)).mpr
        (nonZeroDivisors.ne_zero u.2)⟩
    have hi := isIntegral_of_smul_mem_submodule M hne
      ((IsNoetherian.noetherian P).map _) t h
    apply hp.one_notMem
    rw [iff_p, one_smul]
    exact IsIntegrallyClosed.algebraMap_eq_of_integral hi
  obtain ⟨a, ha, rfl⟩ := hy
  obtain ⟨b, hb : j b = _⟩ := (iff_p a).mp ha
  rw [Algebra.smul_def, mul_comm] at hb
  have hbn : b ∉ P := fun h => hy' ⟨b, h, hb⟩
  have hd (r : R) (hr : r ∈ P) : a ∣ b * r := by
    obtain ⟨z, hz : j z = _⟩ := (iff_p _).mp hr
    rw [Algebra.smul_def] at hz
    refine ⟨z, (show Function.Injective j from IsFractionRing.injective R K) ?_⟩
    rw [map_mul, map_mul, hb, hz]
    exact (mul_assoc ..).trans (mul_comm .. |>.trans (mul_assoc ..))
  intro S _ _ _ _ _
  have := isNoetherianRing P.primeCompl S inferInstance
  -- At P, the maximal ideal is principal, generated by a.
  let i := algebraMap R S
  have hc : IsUnit (i b) := map_units S (⟨b, hbn⟩ : P.primeCompl)
  have hnf : ¬IsField S := by
    rw [isField_iff_maximalIdeal_eq]
    have hm := (AtPrime.to_map_mem_maximal_iff S P u).mpr hum
    intro e
    rw [e, Ideal.mem_bot] at hm
    exact (map_ne_zero_iff i (IsLocalization.injective S P.primeCompl_le_nonZeroDivisors)).mpr
      (nonZeroDivisors.ne_zero u.2) hm
  suffices maximalIdeal S = Ideal.span {i a} from
    ((IsDiscreteValuationRing.TFAE S hnf).out (5-1) (1-1)).mp
      (show (maximalIdeal S).IsPrincipal from ⟨⟨_, this⟩⟩)
  rw [← AtPrime.map_eq_maximalIdeal P S]
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro r hr
    change i r ∈ Ideal.span {i a}
    rw [← Ideal.unit_mul_mem_iff_mem _ hc, Ideal.mem_span_singleton, ← map_mul]
    exact map_dvd i (hd r hr)
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_map_of_mem _ ha

end Normal

end OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme

open OAI.NumberTheory.Transcendence

variable (X : Scheme) [IsIntegral X]

/-- A pole in the function field at `x` entails a pole at a DVR generizing `x`. -/
lemma generic_of_dvr (f : X.Os (genericPoint X)) (x : X)
    [IsNoetherianRing (X.Os x)] [IsIntegrallyClosed (X.Os x)]
    (hf : ∀ y, y ⤳ x → IsDiscreteValuationRing (X.Os y) →
      f ∈ Set.range (X.generizationOs (X.genericSpecializes y))) :
    f ∈ Set.range (X.generizationOs (X.genericSpecializes x)) := by
  by_contra hm
  let := X.fieldGeneric
  let j (y) := X.generizationOs (X.genericSpecializes y)
  let := (j x).toAlgebra
  have := X.genericFraction x
  obtain ⟨P, hP, hann, hdvr⟩ := exists_dvr_pole (R := X.Os x) f hm
  obtain ⟨y, h, hg⟩ := X.exists_generizationOs_prime P
  let := (X.generizationOs h).toAlgebra
  obtain ⟨t, ht : j y t = f⟩ := hf y h (hdvr (X.Os y))
  obtain ⟨⟨a, u⟩, e : t * X.generizationOs h _ = X.generizationOs h _⟩ :=
    IsLocalization.surj P.primeCompl t
  refine u.2 (hann _ ⟨a, ?_⟩)
  rw [Algebra.smul_def, ← ht]
  change j x a = j x u * _
  have hj (b) : j x b = j y (X.generizationOs h b) := X.generizationOs_trans h _ b
  rw [hj, hj, mul_comm, ← map_mul, e]

end AlgebraicGeometry.Scheme

namespace OAI.NumberTheory.Transcendence

namespace Site.Gen

section Top

variable {X : Type} [TopologicalSpace X] {x y : X}
variable (g : (TopSite X).Gen x y)

lemma act_regAt {A : X → Type*} {a : TopSheets A} {s : ∀ z, A z} (h : a.RegAt x s) :
    g.act a (s x) = s y := by
  obtain ⟨U, hx, hs⟩ := h
  exact g.act_good hs ⟨hx⟩

lemma mem_of_nhds {U : Set X} (_g : (TopSite X).Gen x y) (h : U ∈ 𝓝 x) : y ∈ U :=
  mem_of_mem_nhds (_g.specializes h)

variable {R : RingSh (TopSite X)} {M N : ModSh R}

lemma actMod_regAt {s : M.Raw} (h : M.RegAt x s) :
    g.actMod M (s x) = s y := g.act_regAt h

lemma actMod_homRegOn {U : Set X} {f : ∀ z, M z →ₗ[R z] N z} (hf : M.HomRegOn N U f)
    (hx : x ∈ U) (m : M x) :
    g.actMod N (f x m) = f y (g.actMod M m) := by
  obtain ⟨s, hs, rfl⟩ := M.exists_regAt m
  rw [g.actMod_regAt hs]
  exact g.actMod_regAt (hf hx hs)

lemma actMod_free {ι : Type*} (b : ι →₀ R x) (i : ι) :
    g.actMod (R.free ι) b i = g.actRing R (b i) := by
  obtain ⟨s, hs, rfl⟩ := (R.free ι).exists_regAt b
  rw [g.actMod_regAt hs]
  exact (g.act_regAt ((RingSh.free_regAt_iff.mp hs).1 i)).symm

end Top

variable {X : Scheme.{0}} {x y : X}
variable (g : (TopSite X).Gen x y)

lemma actRing_𝒪 (a : X.Os x) :
    g.actRing X.𝒪 a = X.generizationOs g.specializes a := by
  obtain ⟨s, hs, rfl⟩ := X.exists_regAt a
  exact (g.act_regAt hs.to𝒪).trans (hs.generizationOs g.specializes).symm

end Site.Gen

namespace ModSh

variable {X : Scheme.{0}} [IsIntegral X] {M : ModSh X.𝒪}
variable {x : X}

lemma FreeAt.generic_of_dvr {ι : Type*} (hm : M.FreeAt x ι)
    [IsNoetherianRing (X.Os x)] [IsIntegrallyClosed (X.Os x)]
    (v : M (genericPoint X))
    (hv : ∀ y, y ⤳ x → IsDiscreteValuationRing (X.Os y) →
      v ∈ Set.range ((genericGen y).actMod M)) :
    v ∈ Set.range ((genericGen x).actMod M) := by
  obtain ⟨U, hU, f, hf, hbij⟩ := hm
  have he := (genericGen x).mem_of_nhds hU
  obtain ⟨b, rfl⟩ := (hbij _ he).surjective v
  let j := (genericGen x).actRing X.𝒪
  suffices b ∈ Set.range (Finsupp.mapRange j (map_zero j)) by
    obtain ⟨c, rfl⟩ := this
    refine ⟨f x c, ?_⟩
    rw [(genericGen x).actMod_homRegOn hf (mem_of_mem_nhds hU)]
    exact congrArg _ (Finsupp.ext fun i => (genericGen x).actMod_free c i)
  rw [Finsupp.range_mapRange]
  intro i
  obtain ⟨r, hr⟩ := X.generic_of_dvr (b i) x (by
    intro y h hd
    have hy := mem_of_mem_nhds (h hU)
    obtain ⟨w, hw⟩ := hv y h hd
    obtain ⟨c, rfl⟩ := (hbij _ hy).surjective w
    rw [(genericGen y).actMod_homRegOn hf hy] at hw
    refine ⟨c i, ?_⟩
    rw [← (hbij _ he).injective hw, (genericGen y).actMod_free]
    exact ((genericGen y).actRing_𝒪 _).symm)
  exact ⟨r, ((genericGen x).actRing_𝒪 r).trans hr⟩

end ModSh

end OAI.NumberTheory.Transcendence

/-! ## Simple poles of logarithmic forms

At a DVR, regular forms give a sign-stable subring `S` of rational
forms containing functions and their differentials on the valuation
ring. It suffices to know these inclusions. We construct a larger
subring containing all dlogs, multiplying which by any small function
lands in `S`.
-/
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Proj_AmplePowers
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsProjectiveπ _root_.AlgebraicGeometry.SFT.instCompactSpaceCarrierCarrierCommRingCatX _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Powers of ample line bundles

Basis of opens, immersion pullback, very ample powers.
-/

section

open CategoryTheory Limits AlgebraicGeometry

namespace AlgebraicGeometry

variable {X S : Scheme.{0}} (f : X ⟶ S) [IsAffine S]

theorem IsQuasiProjective.exists_isAmple [IsQuasiProjective f] :
    ∃ L : X.Line, L.IsAmple := by
  have : QuasiCompact f := IsQuasiProjective.quasiCompact
  have := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨L, h⟩ := exists_isVeryAmple f
  exact ⟨L, h.isAmple⟩

theorem IsProjective.exists_isAmple [IsProjective f] :
    ∃ L : X.Line, L.IsAmple :=
  have := isQuasiProjective f
  IsQuasiProjective.exists_isAmple f

end AlgebraicGeometry
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Smooth_Regular
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Regular local rings: parameters, domains and quotients

`IsLocalRing.embeddingDim` is embedding dimension, the dimension of
`CotangentSpace`. `Ideal.cotangentImage` is the image of an ideal in
this vector space. Its dimension counts the independent linear
constraints on tangent vectors; for a quotient of a Noetherian local ring
it is exactly the drop in embedding dimension.

* A quotient of a regular local ring by equations independent in m/m²
  is regular of the predicted dimension.
* `IsRegularLocalRing.isDomain`.
* A regular quotient of a regular local ring is cut out by
  equations independent in m/m².
-/

section
noncomputable section

open IsLocalRing

lemma Ideal.cotangentRank_le {R : Type*} [CommRing R] [IsLocalRing R]
    {I : Ideal R} (hf : Submodule.FG I) (hn : I ≠ ⊤) :
    I.cotangentRank ≤ I.spanFinrank := by
  let x (i : I.generators) : maximalIdeal R := ⟨i.val,
    le_maximalIdeal hn (I.span_generators.le (Submodule.subset_span i.property))⟩
  have e : Ideal.span (Set.range fun i => (x i).val) = I := by
    change Ideal.span (Set.range (Subtype.val : I.generators → R)) = I
    rw [Subtype.range_coe]
    exact I.span_generators
  let := hf.finite_generators.fintype
  classical
  rw [Ideal.cotangentRank, ← hf.generators_ncard]
  conv_lhs => rw [← e, Ideal.cotangentImage_span_range]
  refine (finrank_span_le_card _).trans ?_
  rw [← Set.ncard_eq_toFinset_card', ← Set.image_univ]
  exact (Set.ncard_image_le Set.finite_univ).trans (by simp)

open scoped nonZeroDivisors in
lemma IsRegularLocalRing.of_quotient_singleton {R : Type*} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] {x : R} (hx : x ∈ R⁰)
    [h : IsRegularLocalRing (R ⧸ Ideal.span {x})] : IsRegularLocalRing R := by
  let I := Ideal.span ({x} : Set R)
  have he : I.cotangentRank ≤ 1 :=
    (I.cotangentRank_le I.fg_of_isNoetherianRing (Ideal.Quotient.nontrivial_iff.mp inferInstance)).trans
      (by simpa using! Submodule.spanFinrank_span_le_ncard_of_finite (R := R) (Set.finite_singleton x))
  apply of_spanFinrank_maximalIdeal_le
  have hd := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective hx (Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_singleton _)))
  rw [← embeddingDim_eq_spanFinrank, embeddingDim_quotient I, add_comm, Nat.cast_add,
    ← IsRegularLocalRing.dim_eq]
  exact le_trans (add_le_add le_rfl (by exact_mod_cast he)) hd
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Smooth_DimensionSmooth
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Regularity and relative dimension of smooth schemes

For points over fields: smooth implies regular; converse over perfect fields.
Relative dimension equals dimension plus codimension.

Also:
* coordinate-vs-cotangent-space criterion;
* relative dimension formula over more general noetherian bases;
* irreducible components of smooth schemes are open.
-/

section

open CategoryTheory IsLocalRing

namespace AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}} {x : X} {ι : Type*}
variable {R : Type u} [CommRing R] {k : Type u} [Field k]

namespace Scheme

namespace Hom
variable (f : X ⟶ Sp k) [Smooth f]
include f

lemma isRegularLocalRing (x : X) : IsRegularLocalRing (X.Os x) :=
  (f.smoothAt x).isRegularLocalRing

end Hom
end Scheme
end AlgebraicGeometry
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Smooth_PD
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Projective dimension and regular local rings

* `Module.pdLE_of_regularLocal`: pd of a finite module ≤ dimension,
  by induction on dimension. Modding out by a regular parameter
  preserves pd of a syzygy.
* `IsRegularLocalRing.of_pdLE_residue` converse. If the residue field
  has finite pd and `R` is not a field, socle must vanish (else all
  finite pd modules are free: in a short presentation with free syzygy,
  syzygy inclusion stays injective after tensor with the residue field,
  as this field embeds into R). Pick a regular parameter x. Descend the
  hypothesis to R/x: the residue field splits off m/xm, with generator
  the class of x.
* `IsRegularLocalRing.isRegularRing` via pd.
* `IsRegularLocalRing.uniqueFactorizationMonoid`:
  invert a parameter, use localisation to obtain locally factorial;
  Pic vanishes via finite pd (the free resolutions over R imply
  projectives there stably free).
* Smooth corollaries, assembly of `SmoothPD`.
-/

section

universe u v

open CategoryTheory Function IsLocalRing

namespace Module

variable {R : Type u} [CommRing R]

variable {L M N : Type v} [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {n : ℕ}

lemma PdLE.mono (h : PdLE R M n) {n'} (le : n ≤ n') : PdLE R M n' :=
  hasProjectiveDimensionLT_of_ge _ _ _ (Nat.succ_le_succ le)

lemma PdLE.retract (h : PdLE R M n) (f : L →ₗ[R] M) (g : M →ₗ[R] L) (hfg : LeftInverse g f) :
    PdLE R L n :=
  (Retract.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g)
    (by ext; exact hfg _)).hasProjectiveDimensionLT _

variable [Small.{v} R]

lemma pdLE_zero : PdLE R M 0 ↔ Projective R M :=
  ((IsProjective.iff_projective M).trans (projective_iff_hasProjectiveDimensionLE_zero _)).symm

lemma pdLE_zero_iff_free [IsLocalRing R] [Module.Finite R M] :
    PdLE R M 0 ↔ Free R M := by
  rw [pdLE_zero]
  exact ⟨fun _ => free_of_flat_of_isLocalRing, fun _ => Projective.of_free⟩

lemma pdLE_shift [Projective R M] (f : L →ₗ[R] M) (g : M →ₗ[R] N)
    (hf : Function.Injective f) (h : Function.Exact f g) (hg : Surjective g) (n : ℕ) :
    PdLE R N (n+1) ↔ PdLE R L n :=
  (ModuleCat.shortComplex_shortExact (.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g)
    (by ext; exact h.apply_apply_eq_zero _)) h hf hg).hasProjectiveDimensionLT_X₃_iff _
    ((IsProjective.iff_projective M).mp inferInstance)

lemma pdLE_ker [Projective R M] (g : M →ₗ[R] N) (hg : Surjective g) (n : ℕ) :
    PdLE R N (n+1) ↔ PdLE R (LinearMap.ker g) n :=
  pdLE_shift _ g (Submodule.subtype_injective _) g.exact_subtype_ker_map hg n

variable {x : R}

omit [Small.{v} R] in
private lemma pdShiftRestrict {S : Type u} [CommRing S] [Small.{v} S]
    [Algebra R S] (hs : Surjective (algebraMap R S))
    [Module S L] [Module S M] [Module S N]
    [IsScalarTower R S L] [IsScalarTower R S M] [IsScalarTower R S N]
    [Projective S M] (f : L →ₗ[R] M) (g : M →ₗ[R] N)
    (hf : Function.Injective f) (h : Function.Exact f g) (hg : Surjective g) (n : ℕ) :
    PdLE S N (n+1) ↔ PdLE S L n :=
  pdLE_shift (f.extendScalarsOfSurjective hs) (g.extendScalarsOfSurjective hs) hf h hg n

lemma pdLE_quotSMulTop_shift [Free R M] (f : L →ₗ[R] M) (g : M →ₗ[R] N)
    (hf : Function.Injective f) (h : Function.Exact f g) (hg : Surjective g)
    (hx : IsSMulRegular N x) (n : ℕ) :
    PdLE (R ⧸ Ideal.span {x}) (QuotSMulTop x N) (n+1) ↔
      PdLE (R ⧸ Ideal.span {x}) (QuotSMulTop x L) n := by
  have he := QuotSMulTop.map_first_exact_on_four_term_exact_of_isSMulRegular_last
    ((f.exact_zero_iff_injective L).mpr hf) h hx
  rw [map_zero, LinearMap.exact_zero_iff_injective] at he
  exact pdShiftRestrict Ideal.Quotient.mk_surjective
    (QuotSMulTop.map x f) (QuotSMulTop.map x g)
    he (QuotSMulTop.map_exact _ h hg) (QuotSMulTop.map_surjective _ hg) _

omit [Small.{v} R] in
lemma finite_quotSMulTop (x : R) [Module.Finite R M] :
    Module.Finite (R ⧸ Ideal.span {x}) (QuotSMulTop x M) :=
  Module.Finite.of_restrictScalars_finite R _ _

/-- If x is regular on both R and M, PD descends unchanged modulo x. -/
lemma pdLE_quotSMulTop [IsNoetherianRing R] [IsLocalRing R] [Module.Finite R M]
    (hx : x ∈ maximalIdeal R) (hr : IsRegular x) (hm : IsSMulRegular M x) (n : ℕ) :
    PdLE (R ⧸ Ideal.span {x}) (QuotSMulTop x M) n ↔ PdLE R M n := by
  induction n generalizing M with
  | zero =>
    have := quotient_of_ne_top (Ideal.span {x})
      (ne_top_of_le_ne_top Ideal.IsPrime.ne_top' ((Ideal.span_singleton_le_iff_mem _).mpr hx))
    have := finite_quotSMulTop (M := M) x
    rw [pdLE_zero_iff_free, pdLE_zero_iff_free]
    have : FinitePresentation R M := finitePresentation_of_finite ..
    exact free_quotSMulTop_iff_free _ _ (maximalIdeal_le_jacobson _ hx) hm
  | succ n ih =>
    obtain ⟨P, _, _, _, _, g, hg⟩ := exists_finite_presentation R M
    refine (pdLE_quotSMulTop_shift _ _ (Submodule.subtype_injective _)
      g.exact_subtype_ker_map hg hm n).trans ?_
    exact (ih (IsSMulRegular.submodule _ _ hr.isSMulRegular)).trans (pdLE_ker g hg n).symm

open IsRegularLocalRing in
/-- Finite modules over a regular local ring have PD bounded by the dimension. -/
lemma pdLE_of_regularLocal [IsRegularLocalRing R] [Module.Finite R M] :
    PdLE R M (embeddingDim R) := by
  induction hn : embeddingDim R using Nat.strong_induction_on generalizing R M with
  | h n ih =>
    by_cases hf : IsField R
    · let := hf.toField
      exact PdLE.mono (pdLE_zero.mpr inferInstance) (Nat.zero_le n)
    obtain ⟨x, hx, hx', -⟩ := exists_parameter R hf
    have := isDomain R
    have hr : IsRegular x := IsRegular.of_ne_zero (by rintro rfl; exact hx' (Ideal.zero_mem _))
    have := quotient_singleton hx hx'
    have hd := embeddingDim_quotient_singleton x hx hx'
    rw [hn, add_comm] at hd
    obtain ⟨P, _, _, _, _, g, hg⟩ := exists_finite_presentation R M
    rw [hd]
    refine (pdLE_ker g hg _).mpr ((pdLE_quotSMulTop hx hr
      (IsSMulRegular.submodule _ _ hr.isSMulRegular) _).mp ?_)
    have := finite_quotSMulTop (M := LinearMap.ker g) x
    exact ih _ (hd ▸ Nat.lt_succ_self _) rfl

end Module

namespace IsRegularLocalRing

open Module

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {n : ℕ}

/-- A module of finite PD is free if there is a nonzero socle. -/
lemma free_of_pdLE_socle {M : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (i : ResidueField R →ₗ[R] R) (hi : Function.Injective i) (h : PdLE R M n) :
    Module.Free R M := by
  induction n generalizing M with
  | zero => exact pdLE_zero_iff_free.mp h
  | succ n ih =>
    obtain ⟨P, _, _, _, _, g, hg⟩ := Module.exists_finite_presentation R M
    have := ih ((pdLE_ker g hg n).mp h)
    apply Module.free_of_lTensor_residueField_injective _ g hg g.exact_subtype_ker_map
    apply Function.Injective.of_comp (f := i.rTensor P)
    rw [← LinearMap.coe_comp, LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor,
      LinearMap.coe_comp]
    exact (Flat.lTensor_preserves_injective_linearMap _ (Submodule.subtype_injective _)).comp
      (Flat.rTensor_preserves_injective_linearMap _ hi)

omit [IsNoetherianRing R] in
private lemma field_of_free [Module.Free R (ResidueField R)] : IsField R := by
  rw [isField_iff_maximalIdeal_eq, ← ker_residue]
  exact (RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective R _)

private lemma parameter_of_pd (hd : PdLE R (ResidueField R) n) (hne : ¬ IsField R) :
    ∃ x ∈ maximalIdeal R, x ∉ maximalIdeal R ^ 2 ∧ x ∈ nonZeroDivisors R := by
  have h : maximalIdeal R ∉ associatedPrimes R R := by
    intro hm
    obtain ⟨-, i, hi⟩ := (isAssociatedPrime_iff_exists_injective_linearMap _ _).mp hm
    have := free_of_pdLE_socle i hi hd
    exact hne field_of_free
  obtain ⟨x, hx, hx', hx''⟩ := exists_jet_avoiding R hne _ (associatedPrimes.finite ..)
    (fun _ hp => hp.1) h
  refine ⟨x, hx, hx', ?_⟩
  by_contra hn
  change x ∈ ((nonZeroDivisors R : Set R)ᶜ) at hn
  rw [← biUnion_associatedPrimes_eq_compl_nonZeroDivisors, Set.mem_iUnion₂] at hn
  obtain ⟨p, hp, hx⟩ := hn
  exact hx'' p hp hx

omit [IsNoetherianRing R] in
private lemma residue_retract {S : Type u} [CommRing S] [IsLocalRing S] [Algebra R S]
    (hs : Surjective (algebraMap R S))
    {M : Type u} [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    (h : PdLE S M n) (y : M) (ann : ∀ r ∈ maximalIdeal R, r • y = 0)
    (φ : M →ₗ[R] ResidueField R) (hφ : φ y = 1) :
    PdLE S (ResidueField S) n := by
  have := IsLocalHom.of_surjective _ hs
  let proj : M →ₗ[S] ResidueField S :=
    ((IsScalarTower.toAlgHom R (ResidueField R) (ResidueField S)).toLinearMap.comp
      φ).extendScalarsOfSurjective hs
  have one : proj y = 1 := by
    change algebraMap _ _ (φ y) = 1
    rw [hφ, map_one]
  let incl : ResidueField S →ₗ[S] M :=
    (maximalIdeal S).liftQ (LinearMap.toSpanSingleton S M y) (by
      rw [← map_maximalIdeal_of_surjective _ hs]
      intro s hs'
      obtain ⟨r, hr, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ hs).mp hs'
      exact LinearMap.mem_ker.mpr ((algebraMap_smul S r y).trans (ann _ hr)))
  apply h.retract incl proj
  intro a
  obtain ⟨s, rfl⟩ := residue_surjective a
  change proj (s • y) = _
  rw [map_smul, one, Algebra.smul_def, mul_one]
  rfl

open scoped Pointwise in
private lemma pd_descent (hd : PdLE R (ResidueField R) (n+1))
    (x : maximalIdeal R) (hx : (x : R) ∉ maximalIdeal R ^ 2)
    (hr : IsRegular (x : R)) [IsLocalRing (R ⧸ Ideal.span {(x : R)})] :
    PdLE (R ⧸ Ideal.span {(x : R)}) (ResidueField (R ⧸ Ideal.span {(x : R)})) n := by
  let m := maximalIdeal R
  have hm : PdLE R m n :=
    (pdLE_shift m.subtype m.mkQ m.subtype_injective (LinearMap.exact_subtype_mkQ m)
      m.mkQ_surjective n).mp hd
  have h := (pdLE_quotSMulTop x.2 hr hr.isSMulRegular n).mpr hm
  have hx' : (m.toCotangent x : CotangentSpace R) ≠ 0 :=
    mt (m.toCotangent_eq_zero x).mp hx
  obtain ⟨d, hd⟩ := Module.Projective.exists_dual_eq_one (ResidueField R) hx'
  let p := (x : R) • (⊤ : Submodule R m)
  let g : m →ₗ[R] ResidueField R := (d.restrictScalars R).comp m.toCotangent
  have hp : p ≤ LinearMap.ker g := by
    rintro _ ⟨y, -, rfl⟩
    change g ((x : R) • y) = 0
    rw [map_smul, Algebra.smul_def, ResidueField.algebraMap_eq,
      (residue_eq_zero_iff _).mpr x.2, zero_mul]
  refine residue_retract Ideal.Quotient.mk_surjective h (p.mkQ x) ?_ (p.liftQ g hp) hd
  intro r hr
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨⟨r,hr⟩, trivial, Subtype.ext (mul_comm _ _)⟩

/-- Finite PD of the residue field implies regularity. -/
lemma of_pdLE_residue (h : PdLE R (ResidueField R) n) : IsRegularLocalRing R := by
  induction n generalizing R with
  | zero =>
    have := pdLE_zero_iff_free.mp h
    let := (field_of_free (R := R)).toField
    infer_instance
  | succ n ih =>
    by_cases hf : IsField R
    · let := hf.toField
      infer_instance
    obtain ⟨x, hx, hx', hr⟩ := parameter_of_pd h hf
    have := quotient_of_ne_top (Ideal.span {x})
      (ne_top_of_le_ne_top Ideal.IsPrime.ne_top' ((Ideal.span_singleton_le_iff_mem _).mpr hx))
    have : IsRegularLocalRing (R ⧸ Ideal.span {x}) :=
      ih (pd_descent h ⟨x, hx⟩ hx' (isRegular_iff_mem_nonZeroDivisors.mpr hr))
    exact of_quotient_singleton hr

end IsRegularLocalRing

open scoped TensorProduct

lemma IsLocalization.isEpi {R : Type*} [CommSemiring R] (p : Submonoid R)
    (A : Type*) [CommSemiring A] [Algebra R A] [IsLocalization p A] :
    Algebra.IsEpi R A := by
  have h : (Algebra.TensorProduct.includeRight : A →ₐ[R] A ⊗[R] A) =
      Algebra.TensorProduct.includeLeft :=
    IsLocalization.algHom_ext p (Subsingleton.elim ..)
  exact (Algebra.isEpi_iff_forall_one_tmul_eq R A).mpr (DFunLike.congr_fun h)

namespace Module

variable {R L M N : Type u} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {n : ℕ}

private lemma PDStable.equiv (h : PDStable R M n) (e : M ≃ₗ[R] N) :
    PDStable R N n := by
  refine ⟨h.1.retract e.symm e (fun _ => e.apply_symm_apply _), fun _ => ?_⟩
  have := h.2 (Projective.of_equiv e.symm)
  exact IsStablyFree.equiv e

private lemma PDStable.step (h : PDStable R L n) [Free R M] [Module.Finite R L]
    (f : L →ₗ[R] M) (g : M →ₗ[R] N)
    (hf : Function.Injective f) (he : Function.Exact f g) (hg : Surjective g) :
    PDStable R N (n+1) := by
  refine ⟨(pdLE_shift f g hf he hg n).mpr h.1, fun hp => ?_⟩
  have := h.2 (pdLE_zero.mp ((pdLE_shift f g hf he hg 0).mp
    ((pdLE_zero.mpr hp).mono (Nat.zero_le _))))
  obtain ⟨i, hi⟩ := projective_lifting_property g LinearMap.id hg
  obtain ⟨e, _⟩ := he.splitSurjectiveEquiv hf ⟨i,hi⟩
  obtain ⟨P, _, _, _, _, _⟩ := IsStablyFree.exist_free_prod R L
  have : Free R (N × L × P) :=
    Free.of_equiv ((LinearEquiv.prodCongr (e ≪≫ₗ LinearEquiv.prodComm _ _ _) (.refl R P)) ≪≫ₗ
      LinearEquiv.prodAssoc ..)
  exact IsStablyFree.of_free_prod R N (L × P)

private lemma stableBaseChange (A : Type u) [CommRing A] [Algebra R A] [Flat R A]
    [IsLocalRing R] [IsNoetherianRing R] [Module.Finite R N]
    (h : PdLE R N n) : PDStable A (A ⊗[R] N) n := by
  induction n generalizing N with
  | zero =>
    have := pdLE_zero_iff_free.mp h
    exact ⟨pdLE_zero.mpr inferInstance, fun _ => inferInstance⟩
  | succ n ih =>
    obtain ⟨P, _, _, _, _, g, hg⟩ := exists_finite_presentation R N
    exact (ih ((pdLE_ker g hg n).mp h)).step
      ((LinearMap.ker g).subtype.baseChange A) (g.baseChange A)
      (Flat.lTensor_preserves_injective_linearMap _ (Submodule.subtype_injective _))
      (Flat.lTensor_exact A g.exact_subtype_ker_map)
      (LinearMap.lTensor_surjective A hg)

end Module

namespace IsRegularLocalRing

open Module

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] [IsRegularLocalRing R]

section
variable [Flat R A] [Algebra.IsEpi R A]
variable (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M]

private lemma flat_epi : PDStable A M (embeddingDim R) := by
  let := Module.compHom M (algebraMap R A)
  have : IsScalarTower R A M := ⟨fun r a x => by
    change _ = (algebraMap R A r) • a • x
    rw [Algebra.smul_def, mul_smul]⟩
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top (R := A) (M := M))
  let P := Submodule.span R (s : Set M)
  have : Module.Finite R P :=
    Module.Finite.iff_fg.mpr ⟨s,rfl⟩
  exact (stableBaseChange (N := P) A pdLE_of_regularLocal).equiv
    (Submodule.tensorSpanEquivSpan R A _ ≪≫ₗ LinearEquiv.ofEq _ _ hs ≪≫ₗ Submodule.topEquiv)

lemma flat_epi_pdLE : PdLE A M (embeddingDim R) :=
  (flat_epi R A M).1

include R in
lemma flat_epi_isStablyFree [Module.Projective A M] : IsStablyFree A M :=
  (flat_epi R A M).2 inferInstance

end

lemma localization (p : Submonoid R) [IsLocalization p A] [IsLocalRing A] :
    IsRegularLocalRing A :=
  have := IsLocalization.isEpi p A
  have := IsLocalization.flat A p
  have := IsLocalization.isNoetherianRing p A inferInstance
  of_pdLE_residue (flat_epi_pdLE R A (ResidueField A))

end IsRegularLocalRing

open TensorProduct

namespace Module

variable {R : Type*} [CommRing R]
    {M N P : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P]

private lemma dual_tensor_nat (f : M →ₗ[R] P) (x : Dual R P ⊗[R] N) :
    dualTensorHom R M N (f.dualMap.rTensor N x) =
      dualTensorHom R P N x ∘ₗ f := by
  induction x with
  | zero => simp
  | add _ _ ha hb => rw [map_add, map_add, map_add, ha, hb, LinearMap.add_comp]
  | tmul => rfl

variable (N) in
private lemma dual_tensor_retract (i : M →ₗ[R] P) (j : P →ₗ[R] M) (h : j ∘ₗ i = LinearMap.id)
    (hb : Bijective (dualTensorHom R P N)) : Bijective (dualTensorHom R M N) := by
  constructor
  · have hh : i.dualMap ∘ₗ j.dualMap = LinearMap.id := by
      change (j ∘ₗ i).dualMap = _
      rw [h]; rfl
    have hi : LeftInverse (i.dualMap.rTensor N) (j.dualMap.rTensor N) := by
      intro x
      rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hh, LinearMap.rTensor_id]
      rfl
    intro x y he
    apply hi.injective
    apply hb.1
    rw [dual_tensor_nat, dual_tensor_nat, he]
  · intro f
    obtain ⟨y,hy⟩ := hb.2 (f ∘ₗ j)
    refine ⟨i.dualMap.rTensor N y, ?_⟩
    rw [dual_tensor_nat, hy, LinearMap.comp_assoc, h, LinearMap.comp_id]

variable (R M N) in
/-- The canonical map M* ⊗ N → Hom(M,N) is bijective when M is finite projective. -/
lemma bijective_dualTensorHom [Projective R M] [Module.Finite R M] :
    Bijective (dualTensorHom R M N) := by
  obtain ⟨n,j,hj⟩ := Module.Finite.exists_fin' R M
  obtain ⟨i,h⟩ := projective_lifting_property j LinearMap.id hj
  exact dual_tensor_retract N i j h (dualTensorHomEquiv R _ N).bijective

end Module

namespace Ideal

variable {R : Type*} [CommRing R]

lemma module_invertible_of_projective [IsDomain R]
    (I : Ideal R) [Module.Finite R I] [Module.Projective R I] (hI : I ≠ ⊥) :
    Module.Invertible R I := by
  have hi : Function.Injective (LinearMap.lsmul R I) := by
    obtain ⟨x,hx,hx'⟩ := I.ne_bot_iff.mp hI
    intro a b he
    have e := DFunLike.congr_fun he (⟨x,hx⟩ : I)
    exact mul_right_cancel₀ hx' (congrArg Subtype.val e)
  have h : LinearMap.lsmul R I ∘ₗ contractLeft R I = dualTensorHom R I I := by
    ext φ x y
    have hxy : (y : R) • x = (x : R) • y := Subtype.ext (mul_comm _ _)
    have e := congrArg φ hxy
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm,
      mul_comm (x : R)] at e
    exact e
  have hb := Module.bijective_dualTensorHom R I I
  rw [← h, LinearMap.coe_comp] at hb
  refine ⟨hb.1.of_comp, fun x => ?_⟩
  obtain ⟨y,hy⟩ := hb.2 (LinearMap.lsmul R I x)
  exact ⟨y,hi hy⟩

lemma free_of_isPrincipal [IsDomain R] (I : Ideal R) (h : I.IsPrincipal) :
    Module.Free R I := by
  by_cases e : I = ⊥
  · subst I
    exact Module.Free.of_subsingleton _ _
  exact Module.Free.of_equiv (isoBaseOfIsPrincipal e)

lemma isPrincipal_of_free [IsDomain R] (I : Ideal R) (h : Module.Free R I) :
    I.IsPrincipal := by
  apply I.rank_le_one_iff_isPrincipal.mp
  exact I.rank_le.trans (by simp)

lemma projective_of_locally_isPrincipal [IsDomain R] (I : Ideal R)
    [Module.FinitePresentation R I]
    (h : ∀ p : Ideal R, [p.IsMaximal] →
      (I.map (algebraMap R (Localization.AtPrime p))).IsPrincipal) :
    Module.Projective R I := by
  refine Module.projective_of_localization_maximal'
    (fun p _ => Localization.AtPrime p)
    (fun p _ => I.map (algebraMap R (Localization.AtPrime p)))
    (fun p _ => Algebra.idealMap _ I) ?_
  intro p hp
  have := free_of_isPrincipal _ (h p)
  infer_instance

lemma projective_of_height_eq_one [IsDomain R] [IsNoetherianRing R]
    (h : ∀ p : Ideal R, [p.IsMaximal] → UniqueFactorizationMonoid (Localization.AtPrime p))
    (P : Ideal R) [hP : P.IsPrime] (h₁ : P.height = 1) : Module.Projective R P := by
  have := Module.finitePresentation_of_finite R P
  apply projective_of_locally_isPrincipal
  intro p hp
  have := h p
  by_cases hd : Disjoint (p.primeCompl : Set R) P
  · have := IsLocalization.isPrime_of_isPrime_disjoint
      p.primeCompl (Localization.AtPrime p) P hP hd
    apply UniqueFactorizationMonoid.isPrincipal_of_height_eq_one
    rw [← IsLocalization.height_under p.primeCompl,
      IsLocalization.under_map_of_isPrime_disjoint _ _ hP hd, h₁]
  · obtain ⟨x,hx,hx'⟩ := Set.not_disjoint_iff.mp hd
    rw [eq_top_of_isUnit_mem _ (mem_map_of_mem _ hx')
      (IsLocalization.map_units _ (⟨x,hx⟩ : p.primeCompl))]
    exact top_isPrincipal

end Ideal

/-- Locally factorial and trivial Picard imply factorial. -/
lemma UniqueFactorizationMonoid.of_pic (R : Type*) [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [Subsingleton (CommRing.Pic R)]
    (h : ∀ p : Ideal R, [p.IsMaximal] → UniqueFactorizationMonoid (Localization.AtPrime p)) :
    UniqueFactorizationMonoid R := by
  apply of_forall_isPrincipal_of_height_eq_one
  intro P hP h₁
  have := Ideal.projective_of_height_eq_one h P h₁
  have := P.module_invertible_of_projective (P.ne_bot_of_height_eq_one h₁)
  exact P.isPrincipal_of_free (CommRing.Pic.subsingleton_iff.mp inferInstance _ ‹_›)

namespace IsRegularLocalRing

variable (R : Type u) [CommRing R] [IsRegularLocalRing R]

include R in
lemma subsingleton_pic (A : Type u) [CommRing A] [Algebra R A] [Algebra.IsEpi R A]
    [Module.Flat R A] : Subsingleton (CommRing.Pic A) := by
  rw [CommRing.Pic.subsingleton_iff]
  intro M _ _ h
  have := flat_epi_isStablyFree R A M
  exact Module.free_of_isStablyFree_of_invertible A M

lemma prime_of_parameter (x : R) (hx : x ∈ maximalIdeal R)
    (hx' : x ∉ maximalIdeal R ^ 2) : Prime x := by
  have h0 : x ≠ 0 := by rintro rfl; exact hx' (Ideal.zero_mem _)
  have := quotient_singleton hx hx'
  have := isDomain (R ⧸ Ideal.span {x})
  apply (Ideal.span_singleton_prime h0).mp
  exact (Ideal.Quotient.isDomain_iff_prime _).mp inferInstance

/-- Regular local rings are factorial. -/
lemma uniqueFactorizationMonoid : UniqueFactorizationMonoid R := by
  induction hn : embeddingDim R using Nat.strong_induction_on generalizing R with
  | h n ih =>
    by_cases hf : IsField R
    · let := hf.toField
      infer_instance
    obtain ⟨x, hx, hx', -⟩ := exists_parameter R hf
    have := isDomain R
    have xp := prime_of_parameter R x hx hx'
    rw [UniqueFactorizationMonoid.iff_localizationAway_of_prime xp]
    let A := Localization.Away x
    have := IsLocalization.Away.isDomain A xp.ne_zero
    have := IsLocalization.isEpi (Submonoid.powers x) A
    have := subsingleton_pic R A
    apply UniqueFactorizationMonoid.of_pic A
    intro p hp
    let P := p.comap (algebraMap R A)
    have hlt : P < maximalIdeal R := by
      refine lt_of_le_not_ge (le_maximalIdeal Ideal.IsPrime.ne_top') (fun he => ?_)
      exact hp.ne_top (p.eq_top_of_isUnit_mem (he hx)
        (IsLocalization.map_units A (⟨x, Submonoid.mem_powers _⟩ : Submonoid.powers x)))
    let B := Localization.AtPrime p
    have : IsLocalization.AtPrime B P := inferInstance
    have := localization R B P.primeCompl
    refine ih _ ?_ B rfl
    rw [← hn]
    suffices (embeddingDim B : WithBot ℕ∞) < embeddingDim R by exact_mod_cast this
    rw [← dim_eq, ← dim_eq, IsLocalization.AtPrime.ringKrullDim_eq_height P]
    exact (WithBot.coe_lt_coe.mpr (Ideal.height_strict_mono_of_isPrime hlt)).trans_le
      Ideal.height_le_ringKrullDim_of_isPrime

end IsRegularLocalRing
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_LineBundle_Big
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarConstOfModule _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarFlatCxOfScalar _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarPullAb _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarSingleOfScalar _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarStep _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.instIsLinearSec _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.instIsLinearStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.instIsLinearTower _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.instIsLinearSec _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.instIsLinearStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.instScalarFOppositeObjPre _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.scalarTot _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instIsLinearCosimp _root_.OAI.NumberTheory.Transcendence.CxSh.instModuleCarrierGodDataOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarFOppositeObjPresheaf _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarFOppositeObjPushPre _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarPullCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarTermOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.scalarGod _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instHasScalarPushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.Geom.instScalarPushCx _root_.OAI.NumberTheory.Transcendence.Geom.scalarPushAb _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instEssSurjModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFaithfulModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFullModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsEquivalenceModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarConst _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarPtPullSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Transcendence.Site.assocCxScalar _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instEssSurjAbShSheafObjAddCommGrpCatAbFunctor _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallyInjectiveObjAddCommGrpCatAddMonoidHomCarrierTopologyUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallySurjectiveObjTopologyAddCommGrpCatAddMonoidHomCarrierUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Big line bundles: basic API

High powers twisted by any fixed bundle have a section with nonempty affine unit locus
contained in any prescribed nonempty open (on an irreducible qcqs scheme).
-/

section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle Filter

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y : Scheme.{0}} {L M : X.Line}

lemma big_of_section {s : X.Raw} (hs : L.Reg s) (hx : ∃ x, IsUnit (s x))
    (ha : IsAffineOpen (X.unitOpen s)) : Big L :=
  ⟨1, Nat.one_pos, s, by rw [pow_one]; exact hs, hx, ha⟩

section

variable [Nonempty X]

lemma _root_.OAI.NumberTheory.Transcendence.LineBundle.IsAmple.big (h : L.IsAmple) : Big L :=
  let x := Classical.ofNonempty
  let ⟨d, hd, s, hs, hx, ha⟩ := h.exists_affine x
  ⟨d, hd, s, hs, ⟨x, hx⟩, ha⟩

end

variable [IrreducibleSpace X]

lemma _root_.OAI.NumberTheory.Transcendence.LineBundle.Reg.isUnit_gen {s : X.Raw}
    (hs : L.Reg s) (hx : ∃ x, IsUnit (s x)) : IsUnit (s (genericPoint X)) := by
  obtain ⟨x, hx⟩ := hx
  exact hs.mem_unitOpen.mp (((genericPoint_spec X).mem_open_set_iff (X.unitOpen s).isOpen).mpr
    ⟨x, trivial, hs.mem_unitOpen.mpr hx⟩)

lemma Eff.exists_section (h : Eff L) : ∃ s : X.Raw, L.Reg s ∧ IsUnit (s (genericPoint X)) :=
  let ⟨s, hs, hx⟩ := h
  ⟨s, hs, hs.isUnit_gen hx⟩

variable [CompactSpace X] [QuasiSeparatedSpace X]

-- Next two proofs adapted from Transcendence.Geo.Proj.AmplePowers.
-- As for IsAmple.exists_unitOpen_le, at the generic point.
lemma Big.exists_unitOpen_le (h : Big L) {U : X.Opens} (hU : genericPoint X ∈ U) :
    ∃ n : ℕ, 0 < n ∧ ∃ s : X.Raw, (L^n).Reg s ∧ genericPoint X ∈ X.unitOpen s ∧
      IsAffineOpen (X.unitOpen s) ∧ X.unitOpen s ≤ U := by
  obtain ⟨d, hd, t, ht, hu, ha⟩ := h
  obtain ⟨b, hi, hb⟩ := ha.exists_basicOpen_le (⟨_, hU⟩ : U)
    (ht.mem_unitOpen.mpr (ht.isUnit_gen hu))
  obtain ⟨n, hn, s, hs, -, e⟩ :=
    ((eventually_gt_atTop 0).and (ht.eventually_extend_func (X.regOn_rawOf _ b))).exists
  rw [Scheme.unitOpen_rawOf, inf_eq_right.mpr (X.basicOpen_le b)] at e
  refine ⟨d*n, Nat.mul_pos hd hn, s, by rwa [pow_mul], ?_⟩
  rw [e]
  exact ⟨hb, ha.basicOpen b, hi⟩

lemma Big.exists_eventually_unitOpen (h : Big L) (M : X.Line)
    {U : X.Opens} (hx : genericPoint X ∈ U) :
    ∃ V : X.Opens, genericPoint X ∈ V ∧ IsAffineOpen V ∧ V ≤ U ∧
      ∀ᶠ n : ℕ in atTop, ∃ s : X.Raw, (L^n * M).Reg s ∧ X.unitOpen s = V := by
  let x := genericPoint X
  obtain ⟨u, hu⟩ := L.exists_frame' x
  obtain ⟨v, hv⟩ := M.exists_frame' x
  obtain ⟨W, hxW, hu⟩ := hu.exists_regOn
  obtain ⟨Z, hxZ, hv⟩ := hv.exists_regOn
  obtain ⟨d, hd, t, ht, hxt, ha, hi⟩ :=
    h.exists_unitOpen_le (show x ∈ U ⊓ W ⊓ Z from ⟨⟨hx, hxW⟩, hxZ⟩)
  refine ⟨_, hxt, ha, fun _ hy => (hi hy).1.1, eventually_of_progressions hd fun r => ?_⟩
  have hr : (L^r * M).RegOn (X.unitOpen t) (u ^ r * v).val := by
    rw [Units.val_mul, Units.val_pow_eq_pow_val]
    exact fun _ hy => ((hu (hi hy).1.2).pow r).mul (hv (hi hy).2)
  filter_upwards [ht.eventually_extend hr] with n hn
  obtain ⟨s, hs, -, e⟩ := hn
  exact ⟨s, by rwa [pow_add, pow_mul, mul_assoc], by rw [e, Scheme.unitOpen_coe_unit, inf_top_eq]⟩

lemma Big.eventually_eff_big (h : Big L) (M : X.Line) :
    ∀ᶠ n : ℕ in atTop, Eff (L^n * M) ∧ Big (L^n * M) := by
  obtain ⟨V, hx, ha, -, h⟩ := h.exists_eventually_unitOpen M (U := ⊤) trivial
  filter_upwards [h] with n hn
  obtain ⟨s, hs, rfl⟩ := hn
  exact ⟨⟨s, hs, _, hs.mem_unitOpen.mp hx⟩, big_of_section hs ⟨_, hs.mem_unitOpen.mp hx⟩ ha⟩

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Birational_Hartogs
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Hartogs and descent along a proper birational morphism

* `Birat.mem_isoLocus_of_valuationRing`: a proper birational map with
  reduced source and integral target is an isomorphism near points with
  valuation ring stalk, in particular all DVR stalks.
* `Eff.of_dvr`: on an open containing all DVR stalks is enough (normal locally
  Noetherian integral base).
* `Eff.descend_birat`, `QEff.descend_birat`: effective upstairs + lines match on
  the isomorphism locus ⇒ effective downstairs.
-/

section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y : Scheme.{0}} {f : Y ⟶ X}

lemma normal_of_smooth {k : Type} [Field k] (π : X ⟶ Sp k) [Smooth π] (x : X) :
    IsIntegrallyClosed (X.Os x) := by
  have := π.isRegularLocalRing x
  have := IsRegularLocalRing.uniqueFactorizationMonoid (X.Os x)
  have := π.isDomain_os x
  infer_instance

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Scheme_FunctionField
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.Scheme.pt.t2Space _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Function field notation/API

`X.Fn` is mathlib's function field as a type. It is definitionally also the generic
stalk but given a distinct name for typeclass inference.

* `π.spFn` for a scheme over `Sp A` gives the hom `A →+* X.Fn`; induced algebra
  via `letI := π.spFn.toAlgebra`.
* `X.toFn x : X.Os x →+* X.Fn` generization.
* `X.ptFn : X.pt X.Fn` generic point.
-/

section
noncomputable section
open CategoryTheory

namespace AlgebraicGeometry.Scheme

variable {X Y Z : Scheme.{0}} {A B : Type} [CommRing A] [CommRing B]

variable (X) [IsIntegral X]

lemma atGen_apply (s : X.Raw) : X.atGen s = s (genericPoint X) := rfl

variable {X}

namespace Hom

lemma pt_ptFn_sp (π : X ⟶ Sp A) : π.pt X.ptFn = Sp.pt π.spFn := π.pt_ptOs_sp _

@[reassoc]
lemma ptFn_comp_sp (π : X ⟶ Sp A) : X.ptFn.hom ≫ π = Sp.map π.spFn :=
  congrArg Scheme.pt.hom π.pt_ptFn_sp

open Scheme.pt

end Hom
end AlgebraicGeometry.Scheme
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_LineBundle_RationalSections
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rational sections of line bundles

On an integral scheme `X`, with a line `L` in Transcendence's model (stalkwise
framing), rational sections are simply elements of `X.Fn` (taken in the
given framing at the generic point).

`L.coeff x` computes change of frame from the generic point to x.
-/

section
noncomputable section

open AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{0}) [IsIntegral X]

lemma toFn_mem (x : X) (y : X.Os x) : X.toFn x y ∈ X.fnLocal x :=
  ⟨y, rfl⟩

end AlgebraicGeometry.Scheme
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_LineBundle_SectionOperations
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarConstOfModule _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarFlatCxOfScalar _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarPullAb _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarSingleOfScalar _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarStep _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.instIsLinearSec _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.instIsLinearStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.instIsLinearTower _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.instIsLinearSec _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.instIsLinearStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.instScalarFOppositeObjPre _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.scalarTot _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instIsLinearCosimp _root_.OAI.NumberTheory.Transcendence.CxSh.instModuleCarrierGodDataOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarFOppositeObjPresheaf _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarFOppositeObjPushPre _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarPullCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarTermOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.scalarGod _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instHasScalarPushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.Geom.instScalarPushCx _root_.OAI.NumberTheory.Transcendence.Geom.scalarPushAb _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instEssSurjModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFaithfulModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFullModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsEquivalenceModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarConst _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarPtPullSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDistribMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instModule _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Transcendence.Site.assocCxScalar _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instEssSurjAbShSheafObjAddCommGrpCatAbFunctor _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallyInjectiveObjAddCommGrpCatAddMonoidHomCarrierTopologyUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallySurjectiveObjTopologyAddCommGrpCatAddMonoidHomCarrierUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rational sections API

Key identities:
* `RegAt.toFn`: the stalk value of a section equals the generic value times `coeff`.
* `regular_iff`: a rational section is regular iff represented on a neighborhood.
* `regular_everywhere_iff`: rational sections regular everywhere are sections.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory Filter Topology

variable {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]

namespace AlgebraicGeometry.Scheme

lemma toFn_inv_mem (X : Scheme.{0}) [IsIntegral X] {x : X} {a : X.Os x} (ha : IsUnit a) :
    (X.toFn x a)⁻¹ ∈ X.fnLocal x := by
  obtain ⟨b, hb⟩ := ha.exists_right_inv
  exact ⟨b, (inv_eq_of_mul_eq_one_right <| by rw [← map_mul, hb, map_one]).symm⟩

lemma Hom.spFn_mem {R : Type} [CommRing R] (π : X ⟶ Sp R) (x : X) (a : R) :
    π.spFn a ∈ X.fnLocal x :=
  ⟨π.spOs x a, π.toFn_spOs x a⟩

end AlgebraicGeometry.Scheme

namespace OAI.NumberTheory.Transcendence.LineBundle

variable {L M : X.Line} {x : X} {s t : X.Raw} {f g : X.Fn}

lemma RegAt.atGen_ne_zero (hs : L.RegAt x s) (hs' : IsUnit (s x)) :
    X.atGen s ≠ 0 := by
  intro he
  exact (hs'.map (X.toFn x)).ne_zero (by rw [hs.toFn, he, mul_zero])

lemma coeff_pow (L : X.Line) (n : ℕ) (x : X) :
    (L ^ n).coeff x = L.coeff x ^ n := map_pow (coeffHom x) L n

lemma coeff_div (L M : X.Line) (x : X) :
    (L / M).coeff x = L.coeff x / M.coeff x := map_div (coeffHom x) L M

lemma regAt_iff_toFn :
    L.RegAt x s ↔ ∀ᶠ y in 𝓝 x, X.toFn y (s y) = L.coeff y * X.atGen s := by
  refine ⟨fun hs => hs.eventually.mono fun _ h => h.toFn, fun hs => ?_⟩
  obtain ⟨t, ht, hg⟩ := regular_iff.mp (show L.Regular x (X.atGen s) from
    ⟨s x, hs.self_of_nhds⟩)
  apply ht.congr
  filter_upwards [hs, ht.eventually] with y hs hy
  apply X.toFn_injective y
  rw [hs, hy.toFn, hg]

lemma Regular.toFn_extendFn (hf : L.Regular x f) :
    X.toFn x (L.extendFn f x) = L.coeff x * f := by
  change ∃ a, X.toFn x a = L.coeff x * f at hf
  rw [extendFn, dite_eq_left hf]
  exact hf.choose_spec

lemma atGen_extendFn (L : X.Line) (f : X.Fn) :
    X.atGen (L.extendFn f) = f := by
  simpa only [X.atGen_apply, X.toFn_genericPoint, coeff_genericPoint, one_mul]
    using (L.regular_genericPoint f).toFn_extendFn

lemma Regular.regAt_extendFn (hf : L.Regular x f) :
    L.RegAt x (L.extendFn f) := by
  rw [regAt_iff_toFn, atGen_extendFn]
  exact hf.eventually.mono fun _ h => h.toFn_extendFn

lemma regular_everywhere_iff :
    (∀ x, L.Regular x f) ↔ ∃ s, L.Reg s ∧ X.atGen s = f := by
  constructor
  · exact fun h => ⟨_, fun x => (h x).regAt_extendFn, atGen_extendFn L f⟩
  · rintro ⟨s, hs, rfl⟩ x
    exact (hs x).regular

end OAI.NumberTheory.Transcendence.LineBundle

open OAI.NumberTheory.Transcendence.LineBundle

namespace OAI.NumberTheory.Vojta.Geometry

lemma eff_iff_regular {L : X.Line} :
    Eff L ↔ ∃ f : X.Fn, f ≠ 0 ∧ ∀ x, L.Regular x f := by
  constructor
  · rintro ⟨s, hs, x, hx⟩
    exact ⟨_, (hs x).atGen_ne_zero hx, fun y => (hs y).regular⟩
  · rintro ⟨f, hf, h⟩
    obtain ⟨s, hs, rfl⟩ := regular_everywhere_iff.mp h
    exact ⟨s, hs, genericPoint X, isUnit_iff_ne_zero.mpr hf⟩

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Birational_PoleCriterion
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instEssSurjModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFaithfulModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFullModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsEquivalenceModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Pole criterion for rational sections of line bundles -/

section

open AlgebraicGeometry CategoryTheory

variable {X : Scheme.{0}} [IsIntegral X] {L : X.Line} {x : X} {f : X.Fn}

namespace OAI.NumberTheory.Transcendence.LineBundle

private lemma regular_iff_range_genericGen :
    L.Regular x f ↔ f ∈ Set.range ((genericGen x).actMod L.toMod) := by
  rw [regular_iff]
  constructor
  · rintro ⟨s, h, rfl⟩
    exact ⟨s x, (genericGen x).actMod_regAt (M := L.toMod) h⟩
  · rintro ⟨a, ha⟩
    obtain ⟨s, h, rfl⟩ := L.toMod.exists_regAt a
    exact ⟨s, h, ((genericGen x).actMod_regAt h).symm.trans ha⟩

lemma Regular.of_dvr [IsNoetherianRing (X.Os x)] [IsIntegrallyClosed (X.Os x)]
    (h : ∀ y, y ⤳ x → IsDiscreteValuationRing (X.Os y) → L.Regular y f) :
    L.Regular x f := by
  obtain ⟨ι, -, hv⟩ := L.vb x
  exact regular_iff_range_genericGen.mpr (hv.generic_of_dvr f fun y hy hd ↦
    regular_iff_range_genericGen.mp (h y hy hd))

end OAI.NumberTheory.Transcendence.LineBundle

namespace OAI.NumberTheory.Vojta.Geometry

lemma eff_iff_dvr {k : Type} [Field k] (π : X ⟶ Sp k) [Smooth π] :
    Eff L ↔ ∃ f : X.Fn, f ≠ 0 ∧ ∀ x, IsDiscreteValuationRing (X.Os x) → L.Regular x f := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  rw [eff_iff_regular]
  refine exists_congr fun f ↦ and_congr_right' ⟨fun h x _ ↦ h x, fun h x ↦ ?_⟩
  have : IsNoetherianRing (X.Os x) := (inferInstance : IsNoetherianRing (X.presheaf.stalk x))
  have := normal_of_smooth π x
  exact .of_dvr fun y _ ↦ h y

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_DenseOpen_TangentBasis
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Polarization and tangent basis

A nonzero polynomial tensor on copies of the dual of a vector space V
gives a nonzero multilinear form on the dual. Take iterated directional
derivatives at zero in selected slots to detect a nonzero coefficient.
In any basis, the same integrality bound as on the coefficients of
the polynomial is automatically preserved.
Then we specialize to polynomials on (copies of) the tangent space
and bases dual to log differentials.
-/

noncomputable section

open Module MvPolynomial

namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.Polar

variable {F V I S : Type} [Field F] [AddCommGroup V] [Module F V]
variable (b e : Basis I F V)

local notation "P" => MvPolynomial (S × I) F

variable [DecidableEq S]

lemma deriv_X (s : S) (u : Dual F V) (si : S × I) :
    deriv b s u (X si) = if s = si.1 then C (u (b si.2)) else 0 :=
  mkDerivation_X ..

lemma tensor_zero (s : Fin 0 → S) (p : P) (u : Fin 0 → Dual F V) :
    tensor b s p u = p.coeff 0 := by rw [tensor]; rfl

lemma tensor_succ {d : ℕ} (s : Fin (d + 1) → S) (p : P) (u : Fin (d + 1) → Dual F V) :
    tensor b s p u = tensor b (Fin.tail s) (deriv b (s 0) (u 0) p) (Fin.tail u) := by
  rw [tensor]; rfl

variable [Fintype I] [DecidableEq I]

lemma deriv_dual (s : S) (i : I) :
    deriv b s (b.dualBasis i) = pderiv (s, i) := by
  apply derivation_ext
  rintro ⟨t, j⟩
  rw [deriv_X, pderiv_X, Pi.single_apply, Basis.dualBasis_apply_self]
  by_cases h : s = t
  · simp [h, apply_ite C]
  · simp [h, Ne.symm h]

lemma tensor_detect [CharZero F] {p : P} {m : S × I →₀ ℕ} (hp : p.coeff m ≠ 0)
    {d : ℕ} (hd : m.degree = d) :
    ∃ (s : Fin d → S) (u : Fin d → Dual F V), tensor b s p u ≠ 0 := by
  induction d generalizing p m with
  | zero =>
    obtain rfl := (Finsupp.degree_eq_zero_iff m).mp hd
    exact ⟨Fin.elim0, Fin.elim0, by rwa [tensor_zero]⟩
  | succ d ih =>
    have hm : m ≠ 0 := by rintro rfl; simp at hd
    obtain ⟨⟨s, i⟩, h⟩ := Finsupp.support_nonempty_iff.mpr hm
    let m' := m - Finsupp.single (s, i) 1
    have e : m' + Finsupp.single (s, i) 1 = m :=
      Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp h)
    rw [← e, map_add, Finsupp.degree_single] at hd
    have hp' : (pderiv (s, i) p).coeff m' ≠ 0 := by
      rw [coeff_pderiv, e]
      exact mul_ne_zero hp
        (by rw [← Nat.cast_add_one]; exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
    obtain ⟨s', u, h⟩ := ih hp' (Nat.succ_inj.mp hd)
    exact ⟨Fin.cons s s', Fin.cons (b.dualBasis i) u,
      by rwa [tensor_succ, Fin.tail_cons, Fin.tail_cons, Fin.cons_zero, Fin.cons_zero, deriv_dual]⟩

omit [DecidableEq S] [DecidableEq I] in
lemma rebase_constant (p : P) : (rebase b e p).coeff 0 = p.coeff 0 := by
  change constantCoeff _ = constantCoeff _
  induction p using MvPolynomial.induction_on with
  | C a => simp [rebase]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i _ => simp [rebase]

lemma rebase_deriv (s : S) (i : I) (p : P) :
    rebase b e (deriv b s (e.dualBasis i) p) = pderiv (s, i) (rebase b e p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [rebase]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p tj hp =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hp]
    congr 2
    rcases tj with ⟨t, j⟩
    rw [deriv_X, Basis.dualBasis_apply]
    by_cases h : s = t
    · simp [rebase, h, Pi.single_apply]
    · simp [rebase, h, Ne.symm h]

lemma tensor_mem {A : Subring F} {h : F} {p : P}
    (hp : ∀ m, (rebase b e p).coeff m / h ∈ A)
    {d : ℕ} (s : Fin d → S) (i : Fin d → I) :
    tensor b s p (fun j => e.dualBasis (i j)) / h ∈ A := by
  induction d generalizing p with
  | zero =>
    rw [tensor_zero, ← rebase_constant b e]
    exact hp 0
  | succ d ih =>
    rw [tensor_succ]
    refine ih ?_ (Fin.tail s) (Fin.tail i)
    intro m
    rw [rebase_deriv, coeff_pderiv, ← div_mul_eq_mul_div]
    exact A.mul_mem (hp _) (A.add_mem (natCast_mem A _) A.one_mem)

omit [DecidableEq S] in
theorem exists_tensor [CharZero F] {p : P} (hp : p ≠ 0) :
    ∃ (d : ℕ) (_ : d ≤ p.totalDegree)
      (t : MultilinearMap F (fun _ : Fin d => Dual F V) F),
      t ≠ 0 ∧ ∀ (e : Basis I F V) (A : Subring F) (h : F),
        (∀ m, (rebase b e p).coeff m / h ∈ A) →
        ∀ i : Fin d → I, t (fun j => e.dualBasis (i j)) / h ∈ A := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, p.coeff m ≠ 0 := by
    by_contra! hc
    exact hp (MvPolynomial.ext _ _ fun m => by simp [hc])
  obtain ⟨s, u, hu⟩ := tensor_detect b hm rfl
  refine ⟨_, le_totalDegree (mem_support_iff.mpr hm), tensor b s p, ?_,
    fun e A h hp i => tensor_mem b e hp s i⟩
  intro he
  exact hu (by rw [he]; rfl)

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.Polar

namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.Tangent

variable {k F I : Type} [Field k] [Field F] [Algebra k F] [Fintype I] [DecidableEq I]
variable (b e : Basis I F Ω[F⁄k])

lemma dual_det : (dual b).det (dual e) = (b.det e)⁻¹ := by
  rw [dual, dual, Basis.det_map, ← OAI.NumberTheory.Transcendence.Arith.Gauge.det_dualBasis]
  congr 1
  funext i
  rw [Function.comp_apply, Basis.map_apply, LinearEquiv.symm_apply_apply]

lemma exists_tensor [CharZero F] {S : Type} {p : MvPolynomial (S × I) F}
    (hp : p ≠ 0) :
    ∃ (d : ℕ) (_ : d ≤ p.totalDegree)
      (t : MultilinearMap F (fun _ : Fin d => Derivation k F F) F),
      t ≠ 0 ∧ ∀ (e : Basis I F Ω[F⁄k]) (A : Subring F) (h : F),
        (∀ m, (Polar.rebase b e p).coeff m / h ∈ A) →
        ∀ i : Fin d → I, h⁻¹ * t (fun j => dual e (i j)) ∈ A := by
  obtain ⟨d, hd, t, ht, ht'⟩ := Polar.exists_tensor b hp
  let u : Dual F Ω[F⁄k] ≃ₗ[F] Derivation k F F :=
    KaehlerDifferential.linearMapEquivDerivation k F
  refine ⟨d, hd, t.compLinearMap (fun _ => u.symm.toLinearMap), ?_, ?_⟩
  · intro hz
    refine ht (MultilinearMap.compLinearMap_injective
      (fun _ => u.symm.toLinearMap) (fun _ => u.symm.surjective) ?_)
    exact hz
  · intro e A h hh i
    rw [mul_comm, ← div_eq_mul_inv, MultilinearMap.compLinearMap_apply]
    have hu : (fun j => u.symm.toLinearMap (dual e (i j))) = fun j => e.dualBasis (i j) := by
      funext j
      rw [dual, Basis.map_apply]
      exact u.symm_apply_apply _
    rw [hu]
    exact ht' e A h hh i

variable {e}

lemma dual_log {y : I → F} (hy : ∀ i, e i = dlog k (y i)) (i j : I) :
    dual e i (y j) / y j = if i = j then 1 else 0 := by
  rw [dual, Basis.map_apply, div_eq_mul_inv, mul_comm]
  change (y j)⁻¹ • (e.dualBasis i (KaehlerDifferential.D k F (y j))) = _
  rw [← map_smul]
  change e.dualBasis i (dlog k (y j)) = _
  rw [← hy, Basis.dualBasis_apply_self]
  simp only [eq_comm]

lemma dual_preserves {A : Type} [CommRing A] [Algebra k A] [Algebra A F]
    [IsScalarTower k A F] {z : I → A}
    (het : letI := (aeval (R := k) z).toRingHom.toAlgebra
           Algebra.FormallyEtale (MvPolynomial I k) A)
    (hy : ∀ i, e i = dlog k (algebraMap A F (z i)))
    (i : I) (a : F) (ha : a ∈ (algebraMap A F).range) :
    dual e i a ∈ (algebraMap A F).range := by
  have h : (algebraMap k A).FormalChart z := het
  let φ := ((dual e i).compAlgebraMap A).liftKaehlerDifferential
  have hφ (x : A) : φ (KaehlerDifferential.D k A x) = dual e i (algebraMap A F x) :=
    Derivation.liftKaehlerDifferential_comp_D _ _
  obtain ⟨a, rfl⟩ := ha
  rw [← hφ, ← h.basis.sum_repr (KaehlerDifferential.D k A a), map_sum]
  apply sum_mem
  intro j _
  rw [map_smul, h.basis_apply, hφ, Algebra.smul_def]
  refine mul_mem ⟨_, rfl⟩ ?_
  by_cases he : algebraMap A F (z j) = 0
  · rw [he, map_zero]
    exact zero_mem _
  rw [(div_eq_iff he).mp (dual_log hy i j)]
  refine mul_mem ?_ ⟨_, rfl⟩
  split
  · exact one_mem _
  · exact zero_mem _

lemma dual_log_prod {y : I → F} (hy : ∀ i, e i = dlog k (y i))
    (A : Subring F) (i : I) (h : ∀ x ∈ A, dual e i x ∈ A)
    {u : F} (hu : u ∈ A) (hu' : u⁻¹ ∈ A) :
    dual e i ((∏ j, y j) * u) / ((∏ j, y j) * u) ∈ A := by
  change (∏ j, y j) * u ∈ logMonoid A (dual e i)
  refine mul_mem (prod_mem ?_) ?_
  · intro j _
    change dual e i (y j) / y j ∈ A
    rw [dual_log hy]; split <;> simp
  · change dual e i u / u ∈ A
    rw [div_eq_mul_inv]
    exact mul_mem (h _ hu) hu'

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.Tangent
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_LineBundle_RationalFunctions
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarConstOfModule _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarFlatCxOfScalar _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarPullAb _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarSingleOfScalar _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarStep _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.instIsLinearSec _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.instIsLinearStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.instIsLinearTower _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.instIsLinearSec _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.instIsLinearStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.instScalarFOppositeObjPre _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.scalarTot _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instIsLinearCosimp _root_.OAI.NumberTheory.Transcendence.CxSh.instModuleCarrierGodDataOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarFOppositeObjPresheaf _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarFOppositeObjPushPre _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarPullCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarTermOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.scalarGod _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instHasScalarPushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.Geom.instScalarPushCx _root_.OAI.NumberTheory.Transcendence.Geom.scalarPushAb _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instEssSurjModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFaithfulModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFullModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsEquivalenceModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarConst _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarPtPullSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Transcendence.Site.assocCxScalar _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instEssSurjAbShSheafObjAddCommGrpCatAbFunctor _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallyInjectiveObjAddCommGrpCatAddMonoidHomCarrierTopologyUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallySurjectiveObjTopologyAddCommGrpCatAddMonoidHomCarrierUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.PSpace.poly_C _root_.AlgebraicGeometry.PSpace.poly_X _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_C _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_X _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.Linear.HLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.Linear.HOnLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.Semilinear.HLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.Semilinear.HOnLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.id_cell _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.id_onSection _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.linear_id _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.single_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.Linear.HLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.Linear.HOnLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.Semilinear.HLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.Semilinear.HOnLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_d1 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.arrow_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_H _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_HOn _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_cell _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_d1 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_onSection _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.linear_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.single_add _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.single_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.single_zero _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_add _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_comp _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_zero _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_H _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_HOn _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_cell _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_d1 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_onSection _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.AbSh.ShortExact.connLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.ShortExact.connOnLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.hZeroOn_smul _root_.OAI.NumberTheory.Transcendence.AbSh.hZero_smul _root_.OAI.NumberTheory.Transcendence.AbSh.mkQ_eq_zero _root_.OAI.NumberTheory.Transcendence.AbSh.resH_id _root_.OAI.NumberTheory.Transcendence.AbSh.resH_smul _root_.OAI.NumberTheory.Transcendence.AbSh.res_id _root_.OAI.NumberTheory.Transcendence.AbSh.res_smul _root_.OAI.NumberTheory.Transcendence.AbSh.sectionEquivOn_smul _root_.OAI.NumberTheory.Transcendence.AbSh.sectionEquiv_smul _root_.OAI.NumberTheory.Transcendence.AbSh.single.fromConst_toConst _root_.OAI.NumberTheory.Transcendence.AbSh.single.fromPull_toPull _root_.OAI.NumberTheory.Transcendence.AbSh.single.linear_fromConst _root_.OAI.NumberTheory.Transcendence.AbSh.single.linear_fromPull _root_.OAI.NumberTheory.Transcendence.AbSh.single.linear_mk _root_.OAI.NumberTheory.Transcendence.AbSh.single.linear_toConst _root_.OAI.NumberTheory.Transcendence.AbSh.single.linear_toPull _root_.OAI.NumberTheory.Transcendence.AbSh.single.linear_val _root_.OAI.NumberTheory.Transcendence.AbSh.single.mk_val _root_.OAI.NumberTheory.Transcendence.AbSh.single.toConst_fromConst _root_.OAI.NumberTheory.Transcendence.AbSh.single.toPull_fromPull _root_.OAI.NumberTheory.Transcendence.AbSh.single.val_mk _root_.OAI.NumberTheory.Transcendence.AbSh.smulMap_H _root_.OAI.NumberTheory.Transcendence.AbSh.smulMap_HOn _root_.OAI.NumberTheory.Transcendence.AbSh.smulMap_app _root_.OAI.NumberTheory.Transcendence.AbSh.δ_aug _root_.OAI.NumberTheory.Transcendence.AbSh.δ_smul _root_.OAI.NumberTheory.Transcendence.AbSh.δ_δ _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.const_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.ofSections_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.ofSections_sections _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.post_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.post_id _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.pre_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.pre_id _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.sections_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.sections_ofSections _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.cxHom_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_constants _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.CDGASh.constMap_id _root_.OAI.NumberTheory.Transcendence.CDGASh.cxOfConst_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.cxToConst_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.ofOnly_onlyLift _root_.OAI.NumberTheory.Transcendence.CDGASh.onlyLift_ofOnly _root_.OAI.NumberTheory.Transcendence.CDGASh.onlyMap_id _root_.OAI.NumberTheory.Transcendence.Coeffs.linear_atPt _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.IsPull.factor_base _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.IsPull.factor_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.arrow_vertical _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.dataHead_map _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.dataTail_map _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.global_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.god_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.isPull_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.linear_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.mapQuot_π _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.mapsTo_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.restrict_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.step_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.ι_restrict _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.binv_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.binv_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_binv _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_ker _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_zero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.dataHead_map _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.dataTail_map _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.god_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.god_zero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.linear_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.linear_zero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.mapQuot_π _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.mapsTo_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.onCochains_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.onCochains_zero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.push_add _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.push_zero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.range_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.restrict_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.rg_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.rg_zero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.semilinear_zero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.step_add _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.step_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.step_zero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.ι_restrict _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.pack_unpack _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.unpack_pack _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.comap_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.descArrow_π _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.desc_π _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.inclusion_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.inclusion_refl _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.linear_ι _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.linear_π _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.map_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.projection_π _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.pull_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.ι_inclusion _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.ι_lift _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.ι_liftArrow _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.pack_unpack _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.unpack_pack _root_.OAI.NumberTheory.Transcendence.CxSh.cochainPack_unpack _root_.OAI.NumberTheory.Transcendence.CxSh.cochainUnpack_pack _root_.OAI.NumberTheory.Transcendence.CxSh.dataHead_mkData _root_.OAI.NumberTheory.Transcendence.CxSh.dataHead_scalar _root_.OAI.NumberTheory.Transcendence.CxSh.dataTail_mkData _root_.OAI.NumberTheory.Transcendence.CxSh.dataTail_scalar _root_.OAI.NumberTheory.Transcendence.CxSh.eval_scalar _root_.OAI.NumberTheory.Transcendence.CxSh.extract_coact _root_.OAI.NumberTheory.Transcendence.CxSh.projCol_inclCol _root_.OAI.NumberTheory.Transcendence.CxSh.projCol_reindex _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_scal _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.map_app _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.omegaMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.pieceMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Over.constMap_app_val _root_.OAI.NumberTheory.Transcendence.DiffSh.base_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.exteriorPiece_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.gen_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.lift_app _root_.OAI.NumberTheory.Transcendence.DiffSh.wedge_stalk _root_.OAI.NumberTheory.Transcendence.Geom.Trans.comp_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.comp_inv _root_.OAI.NumberTheory.Transcendence.Geom.Trans.id_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.inv_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.inv_comp _root_.OAI.NumberTheory.Transcendence.Geom.Trans.ofEq_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.ofEq_rfl _root_.OAI.NumberTheory.Transcendence.Geom.counitAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.counit_add _root_.OAI.NumberTheory.Transcendence.Geom.counit_scalar _root_.OAI.NumberTheory.Transcendence.Geom.counit_zero _root_.OAI.NumberTheory.Transcendence.Geom.fromPushSec_pushSec _root_.OAI.NumberTheory.Transcendence.Geom.isPull_pullCxArrow _root_.OAI.NumberTheory.Transcendence.Geom.linear_pullCxArrow _root_.OAI.NumberTheory.Transcendence.Geom.pullCxArrow_base _root_.OAI.NumberTheory.Transcendence.Geom.pushGermAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_add _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_neg _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_scalar _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_sub _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_zero _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_app _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_fromPushSec _root_.OAI.NumberTheory.Transcendence.Geom.pushSection_sectionsPush _root_.OAI.NumberTheory.Transcendence.Geom.sectionsPush_pushSection _root_.OAI.NumberTheory.Transcendence.Geom.transpose_add _root_.OAI.NumberTheory.Transcendence.Geom.transpose_zero _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.pull_affineMap _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_postcomp _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.toMulti_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.piCongrRight_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.prodCongr_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_inl _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_inr _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.curry_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_H _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_HOn _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.lift_curry _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.lsum_single _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.piMap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.pi_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.prodMap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.prod_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sum_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_H _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_HOn _root_.OAI.NumberTheory.Transcendence.ModSh.Map.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.piMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.pi_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.prodMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.prod_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.applySections_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.curry_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.flip_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.smul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.detPiLine_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorOne_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorZero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.fst_prod _root_.OAI.NumberTheory.Transcendence.ModSh.fst_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.inl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.inr_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.piOver_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piOver_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSec_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSections_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.proj_pi _root_.OAI.NumberTheory.Transcendence.ModSh.proj_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.single_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.snd_prod _root_.OAI.NumberTheory.Transcendence.ModSh.snd_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorAssoc_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorComm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorLid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorRid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorTwist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tmul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeMul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeSh_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.chart_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_hom_raw _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_inv_coord _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLineOfEq_stalk_apply _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Site.Gen.IsIso.comp_inv _root_.OAI.NumberTheory.Transcendence.Site.Gen.IsIso.inv_comp _root_.OAI.NumberTheory.Transcendence.Site.Gen.act_chart _root_.OAI.NumberTheory.Transcendence.Site.Gen.act_const _root_.OAI.NumberTheory.Transcendence.Site.Gen.cast_rfl _root_.OAI.NumberTheory.Transcendence.Site.Gen.comp_id _root_.OAI.NumberTheory.Transcendence.Site.Gen.comp_on _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_act _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_comp _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_on _root_.OAI.NumberTheory.Transcendence.Site.Gen.ofEq_rfl _root_.OAI.NumberTheory.Transcendence.TraySh.Map.app'_rfl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bigness and rational functions

We include the bridge to full Iitaka dimension:
`big_iff`: some positive power has a nonzero section, and
the function field is algebraic over the ratio field of sections
(ratios taken among sections of the same power).

Key to the algebraic ⇒ big direction: each non-generic point has
a nonzero section of some power vanishing there. Else the ratio field
would be contained in the local ring and then the latter would be
a field. Now use constructible-compactness to cover the complement
of a nonempty affine by finitely many such vanishing loci.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle Filter

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y : Scheme.{0}} [IsIntegral X] {L : X.Line}

lemma eff_iff_atGen :
    Eff L ↔ ∃ s : X.Raw, L.Reg s ∧ X.atGen s ≠ 0 := by
  constructor
  · intro h
    obtain ⟨s, hs, hx⟩ := h.exists_section
    exact ⟨s, hs, (show IsUnit (X.atGen s) from hx).ne_zero⟩
  · rintro ⟨s, hs, hx⟩
    exact ⟨s, hs, genericPoint X, (isUnit_iff_ne_zero (a := X.atGen s)).mpr hx⟩

section

variable [CompactSpace X] [QuasiSeparatedSpace X]

lemma Big.ratio (h : Big L) (f : X.Fn) :
    ∃ (n : ℕ) (s t : X.Raw), (L^n).Reg s ∧ (L^n).Reg t ∧
      X.atGen s ≠ 0 ∧ X.atGen t = f * X.atGen s := by
  obtain ⟨r, hr, he⟩ := X.exists_regAt (x := genericPoint X) f
  obtain ⟨U, hx, hr⟩ := hr.exists_regOn
  obtain ⟨d, _, s, hs, hx, _, hi⟩ := h.exists_unitOpen_le hx
  obtain ⟨n, t, ht, heq, _⟩ := (hs.eventually_extend_func (t := r) (fun x h => hr x (hi h))).exists
  refine ⟨d*n, s^n, t, ?_⟩
  rw [pow_mul, map_pow]
  have nz : IsUnit (X.atGen s) := hs.mem_unitOpen.mp hx
  refine ⟨hs.pow _, ht, pow_ne_zero _ nz.ne_zero, ?_⟩
  rw [mul_comm, ← show X.atGen r = f from he]
  exact heq _ hx

lemma Big.eventually_ratios (h : Big L) (M : X.Line) {S : Set X.Fn} (hS : S.Finite) :
    ∀ᶠ n : ℕ in atTop, ∃ s : X.Raw, (L^n * M).Reg s ∧ X.atGen s ≠ 0 ∧
      ∀ f ∈ S, ∃ t : X.Raw, (L^n * M).Reg t ∧ X.atGen t = f * X.atGen s := by
  induction S, hS using Set.Finite.induction_on with
  | empty =>
    filter_upwards [h.eventually_eff_big M] with n hn
    obtain ⟨s, hs, hx⟩ := eff_iff_atGen.mp hn.1
    exact ⟨s, hs, hx, by simp⟩
  | @insert f S _ _ ih =>
    obtain ⟨d, s₀, t₀, hs₀, ht₀, hx₀, he₀⟩ := h.ratio f
    refine eventually_of_add d ?_
    filter_upwards [ih] with n hn
    obtain ⟨s, hs, hx, h⟩ := hn
    rw [pow_add, mul_assoc]
    refine ⟨_, hs₀.mul hs, by rw [map_mul]; exact mul_ne_zero hx₀ hx, ?_⟩
    rintro g (rfl|hg)
    · exact ⟨_, ht₀.mul hs, by rw [map_mul, he₀, mul_assoc, map_mul]⟩
    · obtain ⟨t, ht, he⟩ := h g hg
      exact ⟨_, hs₀.mul ht, by rw [map_mul, he, map_mul, mul_left_comm]⟩

end

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Scheme_FunctionFieldExtension
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.Scheme.pt.t2Space _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Function field lemmas (finite generation, proper case extension)
-/

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

variable {A : Type} [CommRing A] {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Sp A)

lemma essFiniteType_spFn [LocallyOfFinitePresentation π] :
    letI := π.spFn.toAlgebra
    Algebra.EssFiniteType A X.Fn := by
  change π.spFn.EssFiniteType
  rw [← Sp.toRingHom_pt π.spFn, ← π.pt_ptFn_sp]
  exact (π.fpAt (genericPoint X)).essFiniteType_affine

lemma extends_ptFn [IsProper π] (V : ValuationSubring X.Fn)
    (h : ∀ a, π.spFn a ∈ V) :
    ∃ x : X.pt V, x.map (algebraMap V X.Fn) = X.ptFn := by
  obtain ⟨x, -, hx⟩ := (π.existsUnique_val (Sp.pt (π.spFn.codRestrict V h)) X.ptFn
    (by rw [π.pt_ptFn_sp, Sp.pt_map]; rfl)).exists
  exact ⟨x, hx⟩

end AlgebraicGeometry.Scheme.Hom
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_DenseOpen_ArcCriterion
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsProjectiveπ _root_.AlgebraicGeometry.SFT.instCompactSpaceCarrierCarrierCommRingCatX _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.Scheme.pt.t2Space _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarFlatCxOfScalar _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarSingleOfScalar _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarStep _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.CxSh.instModuleCarrierGodDataOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instEssSurjModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFaithfulModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFullModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsEquivalenceModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Site.instEssSurjAbShSheafObjAddCommGrpCatAbFunctor _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallyInjectiveObjAddCommGrpCatAddMonoidHomCarrierTopologyUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallySurjectiveObjTopologyAddCommGrpCatAddMonoidHomCarrierUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.PSpace.chartPoly_X _root_.AlgebraicGeometry.PSpace.poly_C _root_.AlgebraicGeometry.PSpace.poly_X _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_C _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_X _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Sp.adj_comp_map _root_.AlgebraicGeometry.Sp.adj_id _root_.AlgebraicGeometry.Sp.adj_map _root_.AlgebraicGeometry.Sp.adj_symm_appTop _root_.AlgebraicGeometry.Sp.appTop_map_global _root_.AlgebraicGeometry.Sp.global_symm_appTop_map _root_.AlgebraicGeometry.Sp.pt_conj _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.Linear.HLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.Linear.HOnLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.Semilinear.HLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.Semilinear.HOnLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.id_cell _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.id_onSection _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.linear_id _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.single_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.Linear.HLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.Linear.HOnLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.Semilinear.HLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.Semilinear.HOnLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_d1 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.arrow_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_H _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_HOn _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_cell _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_d1 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_onSection _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.linear_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.single_add _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.single_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.single_zero _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_add _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_comp _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_zero _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_H _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_HOn _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_cell _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_d1 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_onSection _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.AbSh.ShortExact.connLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.ShortExact.connOnLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.hZeroOn_smul _root_.OAI.NumberTheory.Transcendence.AbSh.hZero_smul _root_.OAI.NumberTheory.Transcendence.AbSh.mkQ_eq_zero _root_.OAI.NumberTheory.Transcendence.AbSh.resH_id _root_.OAI.NumberTheory.Transcendence.AbSh.resH_smul _root_.OAI.NumberTheory.Transcendence.AbSh.res_id _root_.OAI.NumberTheory.Transcendence.AbSh.res_smul _root_.OAI.NumberTheory.Transcendence.AbSh.sectionEquivOn_smul _root_.OAI.NumberTheory.Transcendence.AbSh.sectionEquiv_smul _root_.OAI.NumberTheory.Transcendence.AbSh.single.fromConst_toConst _root_.OAI.NumberTheory.Transcendence.AbSh.single.fromPull_toPull _root_.OAI.NumberTheory.Transcendence.AbSh.single.linear_fromConst _root_.OAI.NumberTheory.Transcendence.AbSh.single.linear_fromPull _root_.OAI.NumberTheory.Transcendence.AbSh.single.linear_mk _root_.OAI.NumberTheory.Transcendence.AbSh.single.linear_toConst _root_.OAI.NumberTheory.Transcendence.AbSh.single.linear_toPull _root_.OAI.NumberTheory.Transcendence.AbSh.single.linear_val _root_.OAI.NumberTheory.Transcendence.AbSh.single.mk_val _root_.OAI.NumberTheory.Transcendence.AbSh.single.toConst_fromConst _root_.OAI.NumberTheory.Transcendence.AbSh.single.toPull_fromPull _root_.OAI.NumberTheory.Transcendence.AbSh.single.val_mk _root_.OAI.NumberTheory.Transcendence.AbSh.smulMap_H _root_.OAI.NumberTheory.Transcendence.AbSh.smulMap_HOn _root_.OAI.NumberTheory.Transcendence.AbSh.smulMap_app _root_.OAI.NumberTheory.Transcendence.AbSh.δ_aug _root_.OAI.NumberTheory.Transcendence.AbSh.δ_smul _root_.OAI.NumberTheory.Transcendence.AbSh.δ_δ _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.IsPull.factor_base _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.IsPull.factor_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.dataHead_map _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.dataTail_map _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.isPull_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.mapQuot_π _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.mapsTo_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.restrict_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.ι_restrict _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.binv_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.binv_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_binv _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_ker _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.dataHead_map _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.dataTail_map _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.mapQuot_π _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.mapsTo_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.range_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.restrict_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.ι_restrict _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.comap_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.descArrow_π _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.desc_π _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.inclusion_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.inclusion_refl _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.linear_ι _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.linear_π _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.map_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.projection_π _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.pull_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.ι_inclusion _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.ι_lift _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.ι_liftArrow _root_.OAI.NumberTheory.Transcendence.CxSh.dataHead_mkData _root_.OAI.NumberTheory.Transcendence.CxSh.dataHead_scalar _root_.OAI.NumberTheory.Transcendence.CxSh.dataTail_mkData _root_.OAI.NumberTheory.Transcendence.CxSh.dataTail_scalar _root_.OAI.NumberTheory.Transcendence.CxSh.projCol_inclCol _root_.OAI.NumberTheory.Transcendence.CxSh.projCol_reindex _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_scal _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_sp _root_.OAI.NumberTheory.Transcendence.DiffSh.exteriorPiece_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.wedge_stalk _root_.OAI.NumberTheory.Transcendence.Geom.isPull_pullCxArrow _root_.OAI.NumberTheory.Transcendence.Geom.linear_pullCxArrow _root_.OAI.NumberTheory.Transcendence.Geom.pullCxArrow_base _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_postcomp _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.toMulti_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.piCongrRight_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.prodCongr_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_inl _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_inr _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.curry_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_H _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_HOn _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.lift_curry _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.lsum_single _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.piMap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.pi_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.prodMap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.prod_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sum_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_H _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_HOn _root_.OAI.NumberTheory.Transcendence.ModSh.Map.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.piMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.pi_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.prodMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.prod_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.applySections_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.curry_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.flip_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.smul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.detPiLine_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorOne_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorZero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.fst_prod _root_.OAI.NumberTheory.Transcendence.ModSh.fst_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.inl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.inr_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.piOver_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piOver_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSec_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSections_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.proj_pi _root_.OAI.NumberTheory.Transcendence.ModSh.proj_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.single_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.snd_prod _root_.OAI.NumberTheory.Transcendence.ModSh.snd_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorAssoc_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorComm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorLid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorRid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorTwist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tmul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeMul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeSh_stalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.chart_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_hom_raw _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_inv_coord _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLineOfEq_stalk_apply _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arcs on SNC pairs: application of the function-field lemma

This file realizes `ArcGoal` by applying `Arc.Claim`. It is the geometric
interface from the arc criterion to log canonical effectivity.

In `ArcGoal`, `H` is big. `K` is to be the log canonical, `σ` the boundary.
The statement only needs their description in étale local coordinates
`z` (with `σ` given locally by their product up to units), and corresponding
dlog frames `e`. The condition on `K` says that in the generic trivialization
with generator `c`, a determinant of a local dlog frame (written in the
fixed reference basis `b`) is a regular local generator.
`P` is a polynomial on copies of the tangent space (coordinates dual to
`b`). It is twisted by `H^(-N)`, so the local regularity condition in a dlog
frame uses the denominator `(H.coeff y)^N`.

* `Place Y` indexes places: by properness we include all valuation rings of
  the function field over the base; the "good" places include
  the codimension-one valuations.
* `coords` picks homogeneous coordinates from an ample power with the
  properties required by `Arc.Claim`. Use the big criterion to include as
  ratios finitely many field generators; also include a subfamily cutting
  out the boundary, by ampleness. Then the local boundary equation given
  by ratio of pivot coordinates matches the product of local coordinates
  up to units (`eqn`), giving the right integrality bounds.
* By `Polar`, polarize to a nonzero multilinear tensor preserving the
  bound. Also form tangent frames of derivations: dlog duals acting
  integrally on local functions by étaleness. Hence at good places
  they act integrally on the valuation ring, as required.
* After applying the arc lemma, `conclude`: let `D` be local determinant
  (`b.det e`). Determinants for tangent frames use `D⁻¹`; the output gives
  `m,C` such that `(D^(-a) / H.coeff)^m * C` is integral at good places. Then
  `(c^a)^m * C` is a rational section of `(K^a / H)^m`, regular at these
  places. Thus this bundle is effective by Hartogs.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence.LineBundle

namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.ArcBridge

variable {k : Type} [Field k] {Y : Scheme.{0}} [IsIntegral Y]
variable (π : Y ⟶ Sp k)

lemma mem_of_good {v : Place Y} (h : Good v) (x : Y.Fn) :
    x ∈ v.O ↔ x ∈ Y.fnLocal v.y := by rw [h]; rfl

attribute [local instance] OAI.NumberTheory.Vojta.Geometry.DenseOpen.ArcBridge.instIsDomainOs
lemma valuation_place (y : Y) [ValuationRing (Y.Os y)] :
    ∃ v : Place Y, Good v ∧ y = v.y :=
  ⟨⟨y, ⟨Y.fnLocal y, fun x => ValuationRing.isInteger_or_isInteger (Y.Os y) x⟩, le_rfl⟩, rfl, rfl⟩

lemma cover_places [IsProper π] (O : ValuationSubring Y.Fn) (h : ∀ a, π.spFn a ∈ O) :
    ∃ v : Place Y, v.O = O := by
  obtain ⟨z, hz⟩ := π.extends_ptFn O h
  have heq : (algebraMap O Y.Fn).comp z.evalOs = Y.toFn z.support := by
    apply Y.ptOs_map_injective
    rw [← Scheme.pt.map_map, z.ptOs_map_evalOs, hz, Y.map_toFn]
  refine ⟨⟨z.support, O, ?_⟩, rfl⟩
  rintro _ ⟨a, rfl⟩
  rw [← heq]
  exact (z.evalOs a).property

lemma big_local [CompactSpace Y] [QuasiSeparatedSpace Y] {H : Y.Line}
    (h : Big H) {A : Set Y.Fn} (hA : A.Finite) :
    ∃ (n : ℕ) (c : Y.Fn), 0 < n ∧ c ≠ 0 ∧ ∀ v : Place Y,
      H.coeff v.y ^ n * c ∈ v.O ∧ ∀ f ∈ A, H.coeff v.y ^ n * c * f ∈ v.O := by
  obtain ⟨n, ⟨s, hs, hne, ht⟩, hn⟩ :=
    ((h.eventually_ratios 1 hA).and (Filter.eventually_gt_atTop 0)).exists
  rw [mul_one] at hs ht
  refine ⟨n, Y.atGen s, hn, hne, fun v => ?_⟩
  rw [← coeff_pow]
  refine ⟨v.includesLocal (hs v.y).regular, fun f hf => ?_⟩
  obtain ⟨t, ht, he⟩ := ht f hf
  rw [mul_assoc, mul_comm (Y.atGen s), ← he]
  exact v.includesLocal (ht v.y).regular

lemma ratio_eq {L : Y.Line} {s t : Y.Raw} {y : Y} (hs : L.RegAt y s) (ht : L.RegAt y t) :
    Y.atGen s / Y.atGen t = Y.toFn y (s y) / Y.toFn y (t y) := by
  rw [hs.toFn, ht.toFn, mul_div_mul_left _ _ (L.coeff_ne_zero y)]

lemma ratio_mem {L : Y.Line} {s t : Y.Raw} {y : Y} (hs : L.RegAt y s) (ht : L.RegAt y t)
    (hu : IsUnit (t y)) : Y.atGen s / Y.atGen t ∈ Y.fnLocal y := by
  rw [ratio_eq hs ht, div_eq_mul_inv]
  exact mul_mem (Y.toFn_mem ..) (Y.toFn_inv_mem hu)

lemma coords [IsProjective π] {B : Y.Line} {σ : Y.Raw}
    (hσ : B.Reg σ) (hne : Y.atGen σ ≠ 0) :
    letI := π.spFn.toAlgebra
    ∃ (ι : Type) (_ : Finite ι) (x : ι → Y.Fn) (i₀ : ι) (D : Set ι) (p q : Y → ι),
      x i₀ = 1 ∧ IntermediateField.adjoin k (Set.range x) = ⊤ ∧
      (∀ y, x (p y) ≠ 0) ∧ (∀ y i, x i / x (p y) ∈ Y.fnLocal y) ∧
      (∀ y, q y ∈ D) ∧ (∀ y, x (q y) ≠ 0) ∧
      (∀ y, ∀ i ∈ D, x i / x (q y) ∈ Y.fnLocal y) ∧
      (∀ y, ∃ u : (Y.Os y)ˣ, x (q y) / x (p y) = Y.toFn y (σ y * u.val)) := by
  have := IsProjective.isProper π
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := quasiSeparatedSpace_of_quasiSeparated π
  let := π.spFn.toAlgebra
  have := π.essFiniteType_spFn
  obtain ⟨S, hS⟩ : (⊤ : IntermediateField k Y.Fn).FG := IntermediateField.fg_top ..
  obtain ⟨L, ha⟩ := IsProjective.exists_isAmple π
  obtain ⟨n, ⟨ha₁, ha₂⟩, s₀, hs₀, h₀, hs⟩ :=
    ((ha.eventually_globallyGenerated.and (ha.eventually_globallyGenerated_mul B⁻¹)).and
      (ha.big.eventually_ratios 1 S.finite_toSet)).exists
  rw [mul_one] at hs₀ hs
  choose s hs es using fun f : ↥S => hs f.val f.property
  obtain ⟨I, _, a, ha⟩ := ha₁.exists_generates
  obtain ⟨J, _, b, hb⟩ := ha₂.exists_generates
  choose p hp using ha.exists_isUnit
  choose q hq using hb.exists_isUnit
  let ι := Option (↥S ⊕ (I ⊕ J))
  let l : I → ι := fun i => some (.inr (.inl i))
  let r : J → ι := fun j => some (.inr (.inr j))
  let v : ι → Y.Raw := fun i => i.elim s₀ (Sum.elim s (Sum.elim a (fun j => b j * σ)))
  have hv : ∀ i, (L ^ n).Reg (v i) := by
    rintro (_ | (f | (i | j)))
    · exact hs₀
    · exact hs f
    · exact ha.reg i
    · change (L ^ n).Reg (b j * σ)
      simpa using (hb.reg j).mul hσ
  let x := fun i => Y.atGen (v i) / Y.atGen s₀
  have ex (i j) : x i / x j = Y.atGen (v i) / Y.atGen (v j) :=
    div_div_div_cancel_right₀ h₀ _ _
  refine ⟨ι, inferInstance, x, none, Set.range r, fun y => l (p y), fun y => r (q y),
    div_self h₀, ?_, ?_, ?_, fun _ => Set.mem_range_self _, ?_, ?_, ?_⟩
  · apply top_unique
    rw [← hS]
    refine IntermediateField.adjoin.mono _ _ _ ?_
    intro f hf
    refine ⟨some (.inl ⟨f, hf⟩), ?_⟩
    exact (div_eq_iff h₀).mpr (es ⟨f, hf⟩)
  · exact fun y => div_ne_zero ((ha.reg _ y).atGen_ne_zero (hp y)) h₀
  · intro y i
    rw [ex]
    exact ratio_mem (hv i y) (hv _ y) (hp y)
  · intro y
    apply div_ne_zero _ h₀
    change Y.atGen (b _ * σ) ≠ 0
    rw [map_mul]
    exact mul_ne_zero ((hb.reg _ y).atGen_ne_zero (hq y)) hne
  · rintro y _ ⟨j, rfl⟩
    rw [ex]
    change Y.atGen (b j * σ) / Y.atGen (b (q y) * σ) ∈ _
    rw [map_mul, map_mul, mul_div_mul_right _ _ hne]
    exact ratio_mem (hb.reg j y) (hb.reg _ y) (hq y)
  · intro y
    refine ⟨(hq y).unit * (hp y).unit⁻¹, ?_⟩
    rw [ex, ratio_eq (hv _ y) (hv _ y)]
    change Y.toFn y (b (q y) y * σ y) / Y.toFn y (a (p y) y) = _
    rw [div_eq_iff ((hp y).map _).ne_zero, ← map_mul]
    congr 1
    rw [Units.val_mul, mul_assoc, mul_assoc, show (↑(hp y).unit⁻¹ : Y.Os y) * a (p y) y = 1
      from (hp y).unit.inv_mul, mul_one]
    exact mul_comm _ _

lemma conclude [Smooth π] (K H : Y.Line) (a : ℕ) (c : Y.Fn) (hc : c ≠ 0)
    (D : Y → Y.Fn) (hn : ∀ y, D y ≠ 0) (hD : ∀ y, K.Regular y (c * D y))
    (h : ∃ (m : ℕ) (C : Y.Fn), 0 < m ∧ C ≠ 0 ∧ ∀ v : Place Y, Good v →
      ((D v.y)⁻¹ ^ a / H.coeff v.y) ^ m * C ∈ v.O) :
    QEff (K ^ a / H) := by
  obtain ⟨m, C, hm, hC, h⟩ := h
  refine ⟨m, hm, (eff_iff_dvr π).mpr
    ⟨(c ^ a) ^ m * C, mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hc)) hC, ?_⟩⟩
  intro y _
  obtain ⟨v, hv, rfl⟩ := valuation_place y
  have hy := mul_mem (pow_mem (pow_mem (hD v.y) a) m) ((mem_of_good hv _).mp (h v hv))
  rw [← mul_assoc, ← mul_pow, ← mul_div_assoc, ← mul_pow, mul_assoc, mul_assoc,
    mul_inv_cancel₀ (hn v.y), mul_one, mul_pow, mul_div_right_comm, mul_pow, mul_assoc] at hy
  rw [Regular, coeff_pow, coeff_div, coeff_pow]
  exact hy

lemma inv_coord (v : Place Y) {n : ℕ} (z : Fin n → Y.Os v.y) {p q : Y.Fn}
    (e : ∃ u : (Y.Os v.y)ˣ, q / p = Y.toFn v.y ((∏ j, z j) * u.val))
    (hp : p ≠ 0) (hq : q ≠ 0) (i : Fin n) (h : p / q ∈ v.O) :
    (Y.toFn v.y (z i))⁻¹ ∈ v.O := by
  obtain ⟨u, e⟩ := e
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_assoc, map_mul] at e
  rw [inv_eq_of_mul_eq_one_right (show Y.toFn v.y (z i) * (_ * (p / q)) = 1 by
      rw [← mul_assoc, ← e, ← inv_div, inv_mul_cancel₀ (div_ne_zero hp hq)])]
  exact mul_mem (v.includesLocal (Y.toFn_mem ..)) h

theorem _root_.OAI.NumberTheory.Vojta.Geometry.DenseOpen.arc_s843_oai (arc : Arc.Claim) : ArcGoal := by
  intro k _ _ Y _ π _ _ K B H σ hσ hH
  let := π.spFn.toAlgebra
  intro n b c hc Slots _ P N a hP hdeg h
  have := IsProjective.isProper π
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := quasiSeparatedSpace_of_quasiSeparated π
  have := charZero_of_injective_algebraMap (algebraMap k Y.Fn).injective

  choose z e het hz hass he hdet hcost using h
  have preserves (y : Y) (i : Fin n) (f : Y.Fn) (hf : f ∈ Y.fnLocal y) :
      Tangent.dual (e y) i f ∈ Y.fnLocal y := by
    let := (π.spOs y).toAlgebra
    have : IsScalarTower k (Y.Os y) Y.Fn :=
      .of_algebraMap_eq fun t => (π.toFn_spOs y t).symm
    exact @Tangent.dual_preserves k Y.Fn _ _ _ _ _ _ (e y) _ _ _ _ this (z y) (het y) (he y) i f hf

  have hne : Y.atGen σ ≠ 0 :=
    (hass (genericPoint Y)).ne_zero_iff.mpr
      (Finset.prod_ne_zero_iff.mpr fun i _ => hz _ i)
  obtain ⟨ι, _, x, i₀, D, p, q, h₀, hgen, hp, hxp, hqD, hq, hxq, hpq⟩ := coords π hσ hne
  have eqn (y : Y) : ∃ u : (Y.Os y)ˣ,
      x (q y) / x (p y) = Y.toFn y ((∏ i, z y i) * u.val) := by
    obtain ⟨u, hu⟩ := hpq y
    obtain ⟨w, hw⟩ := (hass y).symm
    exact ⟨w * u, by rw [Units.val_mul, ← mul_assoc, hw, ← hu]⟩

  obtain ⟨d, hd, t, ht, hcost'⟩ := Tangent.exists_tensor b hP
  let S : Arc.Data k Y.Fn ι (Place Y) :=
    { x := x, one := i₀, x_one := h₀, gen := hgen, B := D
      good := Good, O := Place.O
      base_mem := fun v a => v.includesLocal (π.spFn_mem _ a)
      cover := cover_places π
      p := fun v => p v.y
      xp_ne := fun v => hp v.y
      xp_pivot := fun v i => v.includesLocal (hxp _ i)
      q := fun v => q v.y
      q_mem := fun v => hqD v.y
      xq_ne := fun v => hq v.y
      xq_pivot := fun v i hi => v.includesLocal (hxq _ i hi)
      r := n
      e := fun v => Tangent.dual (e v.y)
      y := fun v i => Y.toFn v.y (z v.y i)
      y_ne := fun v i => (map_ne_zero_iff _ (Y.toFn_injective _)).mpr (hz _ i)
      y_mem := fun v _ => v.includesLocal (Y.toFn_mem ..)
      y_inv_mem := fun v => inv_coord v _ (eqn _) (hp _) (hq _)
      dlog_y := fun v => Tangent.dual_log (he v.y)
      good_mem := fun v hv i f hf =>
        v.includesLocal (preserves v.y i f ((mem_of_good hv _).mp hf))
      good_boundary := by
        intro v _ i
        obtain ⟨u, hu⟩ := eqn v.y
        rw [hu, map_mul, map_prod]
        exact v.includesLocal (Tangent.dual_log_prod (he v.y) _ i (preserves _ i)
          (Y.toFn_mem ..) (Y.toFn_inv_mem u.isUnit))
      h := fun v => H.coeff v.y
      h_ne := fun _ => H.coeff_ne_zero _
      big := big_local hH
      d := d, t := t, t_ne := ht, N := N
      t_cost := fun v i => v.includesLocal (hcost' (e v.y) _ _ (hcost v.y) i) }

  rw [Nat.mul_comm] at hdeg
  obtain ⟨m, C, hm, hC, r⟩ := arc S a (hd.trans_lt hdeg) (Tangent.dual b)
  refine conclude π _ _ _ c hc (fun y => b.det (e y))
    (fun y => (b.isUnit_det _).ne_zero) ?_ ⟨m, C, hm, hC, ?_⟩
  · intro y
    obtain ⟨s, hs, _, heq⟩ := hdet y
    rw [← heq]
    exact hs.regular
  · intro v hv
    rw [← Tangent.dual_det]
    exact r v hv

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.ArcBridge
end
end

theorem solution : type_of% @OAI.NumberTheory.Vojta.Geometry.DenseOpen.arc_s843_oai := @OAI.NumberTheory.Vojta.Geometry.DenseOpen.arc_s843_oai
