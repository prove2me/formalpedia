-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.classFieldTheory_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T15:32:54.140605+00:00
-- url     : https://prove2.me/submissions/7e194711-d110-4003-9f11-93fead24ba73

import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Positivity
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Sign
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.NormalBasis
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.KummerExtension
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.DistribChar
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.Modular
import Mathlib.NumberTheory.ModularForms.Bounds
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.ModularForms.Petersson
import Mathlib.NumberTheory.ModularForms.ProperlyDiscontinuous
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Invariant.Galois
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Trace.Defs
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
import Mathlib.Topology.Algebra.RestrictedProduct.Units
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Separation.Lemmas
import Definitions.hex_ab.hex_eb.Def_OAIQ846ER034

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Local_Basic
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsGaloisPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalInertia _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local fields: standard instances

Our valued fields are always normed fields (rank-one), avoiding ambiguity in the choice of
valuation. `integers` is the valuation subring of elements of norm at most one; in any
extension of normed fields the valuation rings are canonically algebras.

Conventions:

* **Open `OAI.NumberTheory.Transcendence.Arith.Local` to activate scoped instances**, e.g. automatic
  `IsScalarTower ℚ_[p] _ _`, `NontriviallyNormedField` and `ProperSpace` on intermediate
  fields (the latter for finite extensions), finite dimensionality over `ℚ_[p]` from
  `ProperSpace`.
* In `ℂ_[p]`, opening this namespace fixes Mathlib's diamond on `SMul ℚ`, taking
  the instance from the canonical `Algebra ℚ`. This is **not** defeq to the SMul instance
  from completion. Don't add a `UniformContinuousConstSMul ℚ (Qpbar p)` global instance
  (would enable a conflicting completion module). Also note Mathlib selects `Algebra ℤ`
  (resp. ℕ) on `ℂ_[p]` which agrees in SMul but not algebraMap by definitional equality
  with `Ring.toIntAlgebra` (resp. the analogous instance).
* Whenever a `ℤ_[p]`-algebra structure on a `ℚ_[p]`-algebra A is needed, prefer
  accepting `[Algebra ℤ_[p] A] [IsScalarTower ℤ_[p] ℚ_[p] A]`. This avoids some
  instance diamonds. These are automatic for `Qpbar p`, `ℂ_[p]` and intermediate
  fields. For `Algebra ℤ_[p] (integers A)` these extra instances on A aren't needed.
* For `Algebra` diamonds on intermediate fields, see also
  `attribute [local implicit_reducible] RingHom.codRestrict Rat.castHom`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local

open IsLocalRing

variable (p : ℕ) [Fact p.Prime]

/-! ### Field instances -/

section IntermediateField
variable {K L : Type*} [NontriviallyNormedField K] [NormedField L] [NormedAlgebra K L]
  (F : IntermediateField K L)

scoped instance instProperSpaceSubtypeMemIntermediateFieldOfFiniteDimensional_solutions [ProperSpace K] [FiniteDimensional K F] : ProperSpace F :=
  FiniteDimensional.proper K F

end IntermediateField

section Padic

variable (K L M : Type*) [NormedField K] [NormedField L] [NormedField M]
  [NormedAlgebra ℚ_[p] K] [NormedAlgebra ℚ_[p] L] [NormedAlgebra ℚ_[p] M]

theorem norm_p : ‖(p : K)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap', Padic.norm_p]

theorem norm_p_lt_one : ‖(p : K)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap']
  exact Padic.norm_p_lt_one

end Padic

/-! ### Intermediate fields

To enable an inclusion of intermediate fields as a typeclass instance use
`letI := inclusionAlgebra h`. In the p-adic setting the tower over `ℚ_[p]` is automatic.
-/

variable {K L M : Type*} [NormedField K] [IsUltrametricDist K] [NormedField L]
  [IsUltrametricDist L] [NormedField M] [IsUltrametricDist M]

/-! ### The valuation ring and its topology -/

theorem dvd_iff_norm_le {x y : integers K} : x ∣ y ↔ ‖y‖ ≤ ‖x‖ :=
  valuation_integers.dvd_iff_le

theorem mem_span_iff_norm_le {x y : integers K} : x ∈ Ideal.span {y} ↔ ‖x‖ ≤ ‖y‖ := by
  rw [Ideal.mem_span_singleton, dvd_iff_norm_le]

/-! ### Algebras on valuation rings -/

/-! ### The p-adic integers -/

section Padic

variable [NormedAlgebra ℚ_[p] K]

variable [NormedAlgebra ℚ_[p] L] [NormedAlgebra K L]

variable (K) in
theorem norm_p_integers : ‖(p : integers K)‖ = (p : ℝ)⁻¹ := norm_p p K

variable (K) in
theorem norm_p_integers_lt_one : ‖(p : integers K)‖ < 1 := norm_p_lt_one p K

variable (K) in
theorem p_mem_maximalIdeal : (p : integers K) ∈ maximalIdeal (integers K) :=
  mem_maximalIdeal_iff_norm.mpr (norm_p_integers_lt_one p K)

variable (K) in
theorem charP_res : CharP (res K) p := by
  rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime),
    ← map_natCast (residue (integers K)), residue_eq_zero_iff]
  exact p_mem_maximalIdeal p K

instance instCharPResPadic : CharP (res ℚ_[p]) p := charP_res p _
instance instCharPResQpbar : CharP (res (Qpbar p)) p := charP_res p _
instance instCharPResPadicComplex : CharP (res ℂ_[p]) p := charP_res p _
instance instCharPResSubtypeMemIntermediateFieldPadic (F : IntermediateField ℚ_[p] K) : CharP (res F) p := charP_res p _

end Padic

/-! ### Functoriality -/

end OAI.NumberTheory.Transcendence.Arith.Local
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Place_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instFiniteDimensionalRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsAddHaarMeasureCompletionDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsPretransitiveAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instProperSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Arith.instCountablePlace _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instSecondCountableTopologyUnitsCompletion _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Places of a number field

Common API for all six papers.

* `Place K` consisting of either an `InfinitePlace K` or a `FinPlace K`
  (= a height-one prime); `PPlace K p` for the latter with fixed `p`.
* `Place.abv`, normalized so as to extend the usual absolute values on ℚ;
  `Place.weight` the corresponding weight in the absolute height (local
  degree over global degree).
* `Place.Completion` wraps the completion at `abv`. Use `algebraMap` for the
  embedding (`norm_algebraMap`).
-/

section
noncomputable section

-- APIs intended for uniform use over number fields


open NumberField IsDedekindDomain
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable (K : Type*) [Field K] [NumberField K]

variable {K}
variable {L : Type*} [Field L] [NumberField L]

variable {p : ℕ}

namespace Place

variable (v : Place K)

omit [NumberField K] [NumberField L] in
lemma comap_inf (f : K →+* L) (z : InfinitePlace L) :
    (inf z).comap f = inf (z.comap f) := rfl
omit [NumberField K] [NumberField L] in
lemma comap_fin (f : K →+* L) (z : FinPlace L) :
    (fin z).comap f = fin (z.comap f) := rfl

end Place

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Place_Infinity
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instFiniteDimensionalPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNormedAlgebraPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.proper _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsAddHaarMeasureCompletionDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsPretransitiveAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instProperSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Arith.instCountablePlace _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instSecondCountableTopologyUnitsCompletion _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.Adele.algebraMap_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_diag _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_single _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Adele.smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.apply_diag _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.coe_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_div _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_mul _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_pow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_zpow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.orderOf_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_mul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_one _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.block_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.block_packs _root_.OAI.NumberTheory.Transcendence.Arith.Idele.count_ideal _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.diag_apply_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.extend_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.extend_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.map_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_single _root_.OAI.NumberTheory.Transcendence.Arith.Idele.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.extension_apply _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.mapEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.map_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.map_id _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_map _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_ratEquiv _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.ratEquiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Above.val_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_comap _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.base_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_mapUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.comap_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.map_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.map_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subgroup_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subring_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_map _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Place.psi_ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.rat_deg _root_.OAI.NumberTheory.Transcendence.Arith.Place.rat_weight _root_.OAI.NumberTheory.Transcendence.Arith.Place.relDeg_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.resEmb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.subgroup_inf _root_.OAI.NumberTheory.Transcendence.Arith.Place.subring_inf _root_.OAI.NumberTheory.Transcendence.Arith.comap_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.fin_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.inf_mem_places
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Infinite-place completions, orienting by a square root of -1

* Bridge `Place.inf` completions to Mathlib's `InfinitePlace` completions.
* Real normed-algebra structure, equivalences with ℝ or ℂ as appropriate.
* When `K` contains a square root of -1 (specified using `RootI`),
  `RootI.embedding` and `RootI.equiv` are oriented embeddings to ℂ.
-/

section
noncomputable section


open NumberField
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

namespace Place.Infinity

open NumberField.InfinitePlace

variable (v : InfinitePlace K)

variable {v}

lemma isometry_ringEquivReal (hv : v.IsReal) : Isometry (ringEquivReal hv) :=
  (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hv).comp
    (isometry_equivMathlib v)

variable (v)

variable {v}

lemma isometry_equivReal (hv : v.IsReal) : Isometry (equivReal hv) :=
  isometry_ringEquivReal hv

@[simp] lemma norm_equivReal (hv : v.IsReal) (x) : ‖equivReal hv x‖ = ‖x‖ :=
  (isometry_equivReal hv).norm_map_of_map_zero (map_zero _) x

lemma equivComplex_apply (hv : v.IsComplex) (x) :
    equivComplex hv x = embedding v x := rfl

end Place.Infinity

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Place_Value
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instFiniteDimensionalRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsAddHaarMeasureCompletionDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsPretransitiveAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instProperSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instSecondCountableTopologyUnitsCompletion _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Adele.algebraMap_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_diag _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_single _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Adele.smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.apply_diag _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.coe_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_div _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_mul _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_pow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_zpow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.orderOf_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_twist _root_.OAI.NumberTheory.Transcendence.Arith.Emb.place_abv _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_id _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_mul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_one _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_uniformizer _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.block_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.block_packs _root_.OAI.NumberTheory.Transcendence.Arith.Idele.count_ideal _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.diag_apply_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.extend_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.extend_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.map_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_single _root_.OAI.NumberTheory.Transcendence.Arith.Idele.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Above.val_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_equivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivReal_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.base_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_mapUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.map_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.map_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subgroup_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subring_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_map _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Place.psi_ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.rat_deg _root_.OAI.NumberTheory.Transcendence.Arith.Place.rat_weight _root_.OAI.NumberTheory.Transcendence.Arith.Place.relDeg_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.resEmb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.subgroup_inf _root_.OAI.NumberTheory.Transcendence.Arith.Place.subring_inf _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.comap_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.fin_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.inf_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces _root_.OAI.NumberTheory.Transcendence.Artin.mem_above
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Place absolute values

* Relate normalized absolute values to Mathlib valuations; formula for the
  value on the residue characteristic.
* Characterize finite-place absolute values by ultrametricity and normalization.
* Pullback, uniqueness, integral elements, finite support.
-/

section
noncomputable section


open NumberField
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

open IsDedekindDomain WithZero
open scoped NNReal
variable {p : ℕ}

namespace Place

variable (v : Place K)

open Filter

lemma eventually_log (x : K) :
    ∀ᶠ v : Place K in cofinite, Real.log (v.abv x) = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  filter_upwards [eventually_one hx] with v hv
  rw [hv, Real.log_one]

lemma hasFiniteSupport_log (x : K) :
    Function.HasFiniteSupport (fun v : Place K => Real.log (v.abv x)) :=
  eventually_cofinite.mp (eventually_log x)

end Place

lemma FinPlace.abv_lt_step_iff (v : FinPlace K) (x : K) :
    v.abv x < v.step ↔ v.abv x ≤ 1 := by
  refine ⟨?_, fun h => h.trans_lt v.one_lt_step⟩
  by_cases hx : x = 0
  · simp [hx]
  rw [v.abv_eq_step hx]
  generalize _root_.WithZero.log (v.valuation K x) = n
  intro h
  rw [← zpow_zero v.step, zpow_le_zpow_iff_right₀ v.one_lt_step]
  exact Int.le_of_lt_add_one ((zpow_lt_zpow_iff_right₀ v.one_lt_step).mp (by simpa using h))

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Place_Approx
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsAddHaarMeasureCompletionDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instSecondCountableTopologyUnitsCompletion _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_twist _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_id _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_mul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_one _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_uniformizer _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Idele.count_ideal _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subgroup_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subring_fin _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.fin_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces _root_.OAI.NumberTheory.Transcendence.Artin.mem_above
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Approximation, fractional ideals and completions

* Weak and strong (all finite places) approximation.
* Finite-place value groups in the completions.
* Fractional ideals via their box radii: membership, factorization,
  absolute norm.
* Maps on completions and relative degrees.
-/

section
noncomputable section


open NumberField Function Filter
open IsDedekindDomain
open scoped Classical nonZeroDivisors

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K] {ι : Type*}

namespace FinPlace

variable (v : FinPlace K)

lemma norm_lt_step_iff (a : v.place.Completion) : ‖a‖ < v.step ↔ ‖a‖ ≤ 1 := by
  obtain ⟨x,hx⟩ := v.exists_abv_eq_norm a
  rw [← hx, abv_lt_step_iff]

end FinPlace

/-! ### Fractional ideals and radii -/

open FractionalIdeal

variable {I J : FracIdeal K}

namespace FinPlace

variable (v : FinPlace K)

lemma radius_eq (hI : I ≠ 0) : v.radius I = v.step ^ (- count K v I) :=
  ite_eq_right hI

lemma radius_span_algebraMap (z : 𝓞 K) :
    v.radius (spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K z)) = v.abv (algebraMap (𝓞 K) K z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hz' : algebraMap (𝓞 K) K z ≠ 0 := by simpa
  rw [radius_eq v (spanSingleton_ne_zero_iff.mpr hz'), ← coeIdeal_span_singleton,
    count_coe K v (by simpa), abv_eq_val, HeightOneSpectrum.valuation_of_algebraMap,
    v.intValuation_if_neg hz, valToReal_exp]

@[simp] lemma radius_span (x : K) :
    v.radius (spanSingleton (𝓞 K)⁰ x) = v.abv x := by
  obtain ⟨a,b,hb,e⟩ := IsFractionRing.div_surjective (𝓞 K) x
  have hb' : algebraMap (𝓞 K) K b ≠ 0 := by simpa using hb
  rw [div_eq_iff hb'] at e
  apply mul_right_cancel₀ (v.abv.pos hb').ne'
  rw [← map_mul v.abv, ← radius_span_algebraMap v b, ← map_mul,
    spanSingleton_mul_spanSingleton, ← e, radius_span_algebraMap]

end FinPlace

/-! ### Maps on completions -/

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Adele_Defs
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsAddHaarMeasureCompletionDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsPretransitiveAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Adeles and ideles

Standard objects for a number field. We use a unified index `Place K` so that
we can use `RestrictedProduct` directly; both finite and infinite places run
through exactly once. Each completion has exactly the standard topology;
we work with our normalized norm, which extends the norm below.
`Adele` is defined directly as the usual restricted product (and differs in
implementation from Mathlib's `NumberField.AdeleRing`, which treats the
infinite places separately).
`Idele` is the restricted product, and equivalent as a topological group to
the units of the adeles, with Mathlib's unit topology.

Diagonals: `algebraMap` and `Idele.diag`. Single-place injections: `single`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Filter Topology NumberField
open scoped RestrictedProduct Classical

variable {K : Type*} [Field K] [NumberField K]

namespace Idele

variable (v : Place K)

lemma toAdele_injective : Function.Injective (toAdele (K := K)) :=
  Units.val_injective.comp unitsEquiv.injective

end Idele

/-! ### Topology -/

namespace RProd

variable {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    {A : (i : ι) → Set (X i)}

open RestrictedProduct

lemma secondCountable [Countable ι] [∀ i, SecondCountableTopology (X i)]
    (ha : ∀ i, IsOpen (A i)) : SecondCountableTopology (Πʳ i, [X i, A i]) := by
  have h (s : Finset ι) : cofinite ≤ 𝓟 (s : Set ι)ᶜ := by simp
  let U (s : Finset ι) := Set.range (inclusion X A (h s))
  have (s : Finset ι) : SecondCountableTopology (U s) :=
    letI : SecondCountableTopology (Πʳ i, [X i, A i]_[𝓟 (s : Set ι)ᶜ]) :=
      isEmbedding_coe_of_principal.isInducing.secondCountableTopology
    (isEmbedding_inclusion_principal (h s)).toHomeomorph.symm.secondCountableTopology
  apply TopologicalSpace.secondCountableTopology_of_countable_cover (U := U)
    (fun s => (isOpenEmbedding_inclusion_principal ha (h s)).isOpen_range)
  refine Set.eq_univ_of_forall fun x => ?_
  have hx : {i | x i ∉ A i}.Finite := x.2
  refine Set.mem_iUnion.mpr ⟨hx.toFinset, exists_inclusion_eq_of_eventually _ _ _ (fun i hi => ?_)⟩
  exact of_not_not (fun he => hi (hx.mem_toFinset.mpr he))

end RProd

namespace Adele

instance instSecondCountableTopology : SecondCountableTopology (Adele K) :=
  RProd.secondCountable Place.isOpen_subring

lemma tendsto_iff {α : Type*} {l : Filter α} {f : α → Adele K} {x : Adele K} :
    Tendsto f l (𝓝 x) ↔
      (∀ v, Tendsto (fun a => f a v) l (𝓝 (x v))) ∧
        ∃ S ∈ (cofinite : Filter (Place K)), ∀ᶠ a in l, ∀ v ∈ S, f a v ∈ v.subring :=
  RProd.tendsto_iff Place.isOpen_subring

end Adele

namespace Idele

instance instSecondCountableTopology : SecondCountableTopology (Idele K) :=
  RProd.secondCountable Place.isOpen_subgroup

lemma continuous_toAdele : Continuous (toAdele (K := K)) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨hc, S, hs, he⟩ := tendsto_iff.mp (tendsto_id (x := 𝓝 x))
  exact Adele.tendsto_iff.mpr
    ⟨fun v => (Units.continuous_val.tendsto _).comp (hc v),
      S, hs, he.mono fun y hy v hv => (hy v hv).1⟩

end Idele

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Places
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instSecondCountableTopology _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instSecondCountableTopology _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instFiniteDimensionalRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsAddHaarMeasureCompletionDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsPretransitiveAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instProperSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instSecondCountableTopologyUnitsCompletion _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Adele.algebraMap_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_diag _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_single _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Adele.smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.apply_diag _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.coe_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_div _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_mul _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_pow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_zpow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.orderOf_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_twist _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_id _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_mul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_one _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_uniformizer _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.radius_span _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.block_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.block_packs _root_.OAI.NumberTheory.Transcendence.Arith.Idele.count_ideal _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.diag_apply_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.extend_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.extend_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.map_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_single _root_.OAI.NumberTheory.Transcendence.Arith.Idele.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Above.val_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_equivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivReal_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.base_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_mapUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.map_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.map_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subgroup_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subring_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_map _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Place.psi_ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.rat_deg _root_.OAI.NumberTheory.Transcendence.Arith.Place.rat_weight _root_.OAI.NumberTheory.Transcendence.Arith.Place.relDeg_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.resEmb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.subgroup_inf _root_.OAI.NumberTheory.Transcendence.Arith.Place.subring_inf _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces _root_.OAI.NumberTheory.Transcendence.Artin.mem_above
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Places over a set of primes. -/

section

namespace OAI.NumberTheory.Transcendence.Arith

variable (K : Type*) [Field K] [NumberField K] {L : Type*} [Field L] [NumberField L]

variable {K} {S : Set Nat.Primes}

lemma places_mono : Monotone (places K) := by
  rintro _ _ h (_|_) <;> simp
  exact fun hv ↦ h hv

end OAI.NumberTheory.Transcendence.Arith
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_SUnit
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# S-integers and S-units (inverting rational primes)

Given a set S of rational primes:

* `SIntegers K S` is the subalgebra of elements integral at all finite places not over S.
  It is also obtained by adjoining the inverses of primes in S to the ring of integers.
* `SUnits K S` is the subgroup of Kˣ of units in the S-integers.
  `PUnits K p` is the singleton-prime case. These form Mackey data:
  we give maps and norms.
* For any finite prime, some positive power is principal; a generator
  has absolute value 1 at other finite places and <1 there.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open NumberField

section

variable (K : Type*) [Field K] [NumberField K] (S : Set Nat.Primes)

variable {K S}

variable {L : Type*} [Field L] [NumberField L]

lemma mem_SUnits {x : Kˣ} :
    x ∈ SUnits K S ↔ ∀ v : FinPlace K, v.resPrime ∉ S → v.abv x = 1 :=
  Iff.rfl

end
end OAI.NumberTheory.Transcendence.Arith
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Adele_Ray
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalInertia _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsAddHaarMeasureCompletionDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsPretransitiveAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Adele.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_diag _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_single _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.apply_diag _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.coe_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_div _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_mul _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_pow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_zpow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.div_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.inv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.mul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.one_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.orderOf_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.prod_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.twist_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_id _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.count_ideal _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.map_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_single _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_ratEquiv _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.ratEquiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Above.val_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.base_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_mapUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Place.psi_ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.rat_deg _root_.OAI.NumberTheory.Transcendence.Arith.Place.rat_weight _root_.OAI.NumberTheory.Transcendence.Arith.Place.relDeg_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.resEmb_apply _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces _root_.OAI.NumberTheory.Transcendence.Artin.mem_above
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Boxes, S-units and generation

Boxes are a basis; open subgroups of the ideles have full-level tails.
Single-place generation; generation away from any finite set, mod the diagonal.
Finite S-ideles plus the diagonal will also generate when S is large enough;
we define the clearing condition here and prove its existence separately by
the finiteness of the ideal class group.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Filter Topology NumberField
open scoped RestrictedProduct Classical

variable {K : Type*} [Field K] [NumberField K]

namespace Adele

variable {U : ∀ v : Place K, Set v.Completion}

lemma isOpen_pi (h : ∀ v, IsOpen (U v))
    (he : ∀ᶠ v in cofinite, (v.subring : Set _) ⊆ U v) :
    IsOpen (pi U) := RProd.isOpen_pi Place.isOpen_subring h he

lemma isCompact_pi (h : ∀ v, IsCompact (U v))
    (he : ∀ᶠ v in cofinite, U v ⊆ (v.subring : Set _)) :
    IsCompact (pi U) := RProd.isCompact_pi Place.isOpen_subring h he

end Adele

namespace Idele

variable {U : ∀ v : Place K, Set v.Completionˣ}

lemma isCompact_pi (h : ∀ v, IsCompact (U v))
    (he : ∀ᶠ v in cofinite, U v ⊆ (v.subgroup : Set _)) :
    IsCompact (pi U) := RProd.isCompact_pi Place.isOpen_subgroup h he

end Idele

namespace Idele

variable {v : Place K} {x : Idele K} {U : ∀ v : Place K, Subgroup v.Completionˣ}
    {H : Subgroup (Idele K)}

lemma single_mem_box {y : v.Completionˣ} : single v y ∈ box U ↔ y ∈ U v := by
  constructor
  · intro h; simpa using h v
  intro h w
  rcases eq_or_ne w v with rfl | hne
  · simpa
  simp [single_ne hne]

lemma box_le (hH : IsClosed (H : Set (Idele K)))
    (hx : ∀ w, U w ≤ H.comap (single w)) : box U ≤ H :=
  fun _ hy => mem_of_single hH (fun w => hx w (hy w))

lemma hom_ext {G : Type*} [CommMonoid G] [TopologicalSpace G] [T2Space G]
    {f g : Idele K →* G} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ w y, f (single w y) = g (single w y)) : f = g := by
  apply MonoidHom.ext
  intro x
  refine ((hasProd_single x).map f hf).unique ?_
  simpa only [Function.comp_def, h] using (hasProd_single x).map g hg

/-! ### Block coordinates -/

variable {S : Set (Place K)}

/-! ### S-ideles -/

lemma level_mono : Monotone (level (K := K)) :=
  fun _ _ h _ hx => mem_level.mpr fun v hv => (mem_level.mp hx) _ (mt (@h v) hv)

lemma single_mem_level (y : v.Completionˣ) :
    single v y ∈ level S ↔ (v ∉ S → y ∈ v.subgroup) := by
  rw [level, single_mem_box]
  split <;> simp [*]

lemma packs_mem_level (hS : S.Finite) (y : (v : S) → v.val.Completionˣ) :
    packs S hS y ∈ level S :=
  mem_level.mpr fun w hw => by rw [packs_of_notMem _ _ hw]; simp

lemma mem_tail : x ∈ tail S ↔ x ∈ level S ∧ block S x = 1 := Iff.rfl

lemma mem_tail_iff : x ∈ tail S ↔ (∀ w, x w ∈ w.subgroup) ∧ ∀ w ∈ S, x w = 1 := by
  rw [mem_tail, mem_level, funext_iff]
  simp only [Subtype.forall, block_apply, Pi.one_apply]
  refine ⟨fun ⟨h, hh⟩ => ⟨fun w => ?_, hh⟩,
    fun ⟨h, hh⟩ => ⟨fun w _ => h w, hh⟩⟩
  by_cases hw : w ∈ S
  · rw [hh w hw]; simp
  exact h w hw

lemma tail_eq_box (S : Set (Place K)) :
    tail S = box (fun w => if w ∈ S then ⊥ else w.subgroup) := by
  apply Subgroup.ext
  intro x
  rw [mem_tail_iff, mem_box, ← forall_and]
  exact forall_congr' fun w => by
    by_cases hw : w ∈ S
    · simp [hw]
      intro h; simp [h]
    simp [hw]

lemma tail_anti : Antitone (tail (K := K)) := by
  intro s t h x hx
  rw [mem_tail_iff] at hx ⊢
  exact ⟨hx.1, fun w hw => hx.2 w (h hw)⟩

lemma tail_le_level (S T : Set (Place K)) : tail S ≤ level T :=
  fun _ hx => mem_level.mpr fun w _ => (mem_tail_iff.mp hx).1 w

lemma div_packs_block_mem_tail (hS : S.Finite) (hx : x ∈ level S) :
    x / packs S hS (block S x) ∈ tail S :=
  mem_tail.mpr ⟨(level S).div_mem hx (packs_mem_level _ _), by simp⟩

lemma tail_le_iff (hH : IsClosed (H : Set (Idele K))) :
    tail S ≤ H ↔ ∀ w ∉ S, w.subgroup ≤ H.comap (single w) := by
  rw [tail_eq_box]
  constructor
  · intro h w hw y hy
    apply h
    rw [single_mem_box, ite_eq_right hw]; exact hy
  · intro h
    exact box_le hH (fun w => by split; exact bot_le; exact h w ‹_›)

lemma exists_places (hS : S.Finite) :
    ∃ s : Set Nat.Primes, s.Finite ∧ S ⊆ places K s :=
  ⟨_, (hS.image Place.base).preimage (Option.some_injective _).injOn, by
    rintro (_|v) hv
    · exact inf_mem_places _
    exact ⟨_, hv, rfl⟩⟩

lemma exists_tail_le (hH : IsOpen (H : Set (Idele K))) :
    ∃ s : Set Nat.Primes, s.Finite ∧ tail (places K s) ≤ H := by
  have h : {w | ¬w.subgroup ≤ H.comap (single w)}.Finite := eventually_single_le hH
  obtain ⟨s, hs, h⟩ := exists_places h
  exact ⟨s, hs, (tail_le_iff (H.isClosed_of_isOpen hH)).mpr fun _ hw => of_not_not (fun hx => hw (h hx))⟩

lemma restricted_mono : Monotone (restricted K) :=
  level_mono.comp places_mono

lemma exists_restricted (x : Idele K) :
    ∃ s : Set Nat.Primes, s.Finite ∧ x ∈ restricted K s := by
  have h : {w | x w ∉ w.subgroup}.Finite := x.2
  obtain ⟨s, hs, h⟩ := exists_places h
  exact ⟨s, hs, mem_level.mpr fun w hw => of_not_not (fun hx => hw (h hx))⟩

@[simp] lemma diag_mem_restricted (s : Set Nat.Primes) (a : Kˣ) :
    diag a ∈ restricted K s ↔ a ∈ SUnits K s := by
  rw [mem_level, mem_SUnits]
  constructor
  · exact fun h v hv => by simpa using h (.fin v) hv
  · rintro h (_ | v) hv
    · exact (hv (inf_mem_places _)).elim
    · simpa using h v hv

lemma Clears.mono {s t : Set Nat.Primes} (h : Clears K s) (hle : s ⊆ t) :
    Clears K t := by
  unfold Clears at *
  apply top_unique
  exact h.ge.trans (sup_le_sup (restricted_mono hle) le_rfl)

/-! ### Ray quotients -/

variable {s : Set Nat.Primes}

lemma Clears.packs_surjective (h : Clears K s) (hs : s.Finite)
    (ht : tail (places K s) ≤ H) (hd : diag.range ≤ H) :
    Function.Surjective
      ((QuotientGroup.mk' H).comp (packs (places K s) (places_finite hs))) := by
  intro q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective H q
  obtain ⟨y, hy, a, rfl⟩ := h.factor x
  use block (places K s) y
  rw [MonoidHom.comp_apply]
  symm
  apply QuotientGroup.eq_iff_div_mem.mpr
  rw [mul_comm y, mul_div_assoc]
  exact H.mul_mem (hd ⟨a, rfl⟩) (ht (div_packs_block_mem_tail _ hy))

lemma Clears.index_comap_packs (h : Clears K s) (hs : s.Finite)
    (ht : tail (places K s) ≤ H) (hd : diag.range ≤ H) :
    (H.comap (packs (places K s) (places_finite hs))).index = H.index := by
  let f := (QuotientGroup.mk' H).comp (packs (places K s) (places_finite hs))
  have : f.ker = H.comap (packs (places K s) (places_finite hs)) :=
    Subgroup.ext fun _ => QuotientGroup.eq_one_iff _
  rw [← this, Subgroup.index_ker, f.range_eq_top.mpr (h.packs_surjective hs ht hd)]
  simp [Subgroup.index]

lemma packs_block_mem (hS : S.Finite) (ht : tail S ≤ H) (hx : x ∈ level S) :
    packs S hS (block S x) ∈ H ↔ x ∈ H := by
  rw [← H.mul_mem_cancel_left (ht (div_packs_block_mem_tail hS hx)),
    div_mul_cancel]

lemma comap_packs_ray (hs : s.Finite)
    (h₁ : tail (places K s) ≤ H) (h₂ : H ≤ restricted K s) :
    (H ⊔ diag.range).comap (packs (places K s) (places_finite hs)) =
      H.comap (packs (places K s) (places_finite hs)) ⊔
        (SUnits K s).map ((block (places K s)).comp diag) := by
  let T := places K s
  have ht := places_finite (K := K) hs
  apply le_antisymm
  · intro y hy
    change packs T ht y ∈ H ⊔ diag.range at hy
    obtain ⟨x, hx, _, ⟨a, rfl⟩, e⟩ := Subgroup.mem_sup.mp hy
    have ha : a ∈ SUnits K s :=
      (diag_mem_restricted ..).mp (((restricted K s).mul_mem_cancel_left (h₂ hx)).mp
        (e.symm ▸ packs_mem_level ht y))
    refine Subgroup.mem_sup.mpr ⟨block T x, (packs_block_mem ht h₁ (h₂ hx)).mpr hx,
      block T (diag a), ⟨a, ha, rfl⟩, ?_⟩
    rw [← map_mul, e, block_packs]
  · refine sup_le (Subgroup.comap_mono le_sup_left) ?_
    rintro _ ⟨a, ha, rfl⟩
    exact (packs_block_mem ht (h₁.trans le_sup_left)
      ((diag_mem_restricted ..).mpr ha)).mpr (Subgroup.mem_sup_right ⟨a, rfl⟩)

lemma Clears.ray_index (h : Clears K s) (hs : s.Finite)
    (h₁ : tail (places K s) ≤ H) (h₂ : H ≤ restricted K s) :
    (H ⊔ diag.range).index =
      (H.comap (packs (places K s) (places_finite hs)) ⊔
        (SUnits K s).map ((block (places K s)).comp diag)).index := by
  rw [← comap_packs_ray hs h₁ h₂]
  exact (h.index_comap_packs hs (h₁.trans le_sup_left) le_sup_right).symm

end Idele
end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Place_Product
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instSecondCountableTopology _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instSecondCountableTopology _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instFiniteDimensionalRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsAddHaarMeasureCompletionDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsPretransitiveAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instProperSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instSecondCountableTopologyUnitsCompletion _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.Adele.algebraMap_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_diag _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_single _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Adele.smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.apply_diag _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.coe_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_div _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_mul _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_pow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_zpow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.orderOf_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_mul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_one _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.block_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.block_packs _root_.OAI.NumberTheory.Transcendence.Arith.Idele.count_ideal _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.diag_apply_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.diag_mem_restricted _root_.OAI.NumberTheory.Transcendence.Arith.Idele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.extend_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.extend_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.map_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_single _root_.OAI.NumberTheory.Transcendence.Arith.Idele.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.Above.val_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_equivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivReal_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.base_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_mapUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.map_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.map_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subgroup_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subring_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_map _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Place.psi_ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.relDeg_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.resEmb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.subgroup_inf _root_.OAI.NumberTheory.Transcendence.Arith.Place.subring_inf _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.comap_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.fin_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.inf_mem_places
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Sums over places

* `Place.product_formula` in additive form with weights (for absolute heights).
* `Emb.place` and counting embeddings.
* Invariance of weighted sums under extension of the field.
* Identifying weighted sums with the adelic mean.
-/

section
noncomputable section


open NumberField
open scoped Classical BigOperators

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

namespace Place

lemma product_formula (x : K) :
    ∑ᶠ v : Place K, v.weight * Real.log (v.abv x) = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  have h := congrArg Real.log (finprod_abv_pow_deg hx)
  rw [Real.log_one, Real.log_finprod (fun v => pow_pos (v.abv.pos hx) _)] at h
  calc
    _ = (∑ᶠ v : Place K, Real.log (v.abv x ^ v.deg)) *
        (Module.finrank ℚ K : ℝ)⁻¹ := by
          rw [finsum_mul]
          refine finsum_congr fun v => ?_
          rw [weight, Real.log_pow]
          ring
    _ = 0 := by rw [h, zero_mul]

end Place

open Function

namespace Place

lemma comap_surjective (i : K →+* L) : Surjective (comap i) := by
  intro v
  by_contra! hv
  exact v.weight_pos.ne' (by simpa [hv] using (sum_weight_comap i v).symm)

end Place

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Place_RelativeLemmas
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instSecondCountableTopology _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instSecondCountableTopology _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsAddHaarMeasureCompletionDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsPretransitiveAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instSecondCountableTopologyUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Adele.algebraMap_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_diag _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_single _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Adele.smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.apply_diag _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.coe_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_div _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_mul _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_pow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_zpow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.orderOf_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_twist _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.block_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.block_packs _root_.OAI.NumberTheory.Transcendence.Arith.Idele.count_ideal _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.diag_apply_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.diag_mem_restricted _root_.OAI.NumberTheory.Transcendence.Arith.Idele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.extend_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.extend_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.map_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_single _root_.OAI.NumberTheory.Transcendence.Arith.Idele.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_ratEquiv _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.ratEquiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subgroup_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subring_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Place.psi_ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.resEmb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.subgroup_inf _root_.OAI.NumberTheory.Transcendence.Arith.Place.subring_inf _root_.OAI.NumberTheory.Transcendence.Arith.comap_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.fin_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.inf_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces _root_.OAI.NumberTheory.Transcendence.Artin.mem_above
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Basic facts on places in extensions -/

section
noncomputable section


open NumberField Function Filter Topology
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L M : Type*} [Field K] [NumberField K]
  [Field L] [NumberField L] [Field M] [NumberField M]

namespace Place

variable {i : K →+* L} {j : L →+* M} {v : Place K} {w : Place L} {u : Place M}

instance instNonemptyAbove (i : K →+* L) (v : Place K) : Nonempty (Above i v) := by
  obtain ⟨w, hw⟩ := comap_surjective i v
  exact ⟨w, hw⟩

lemma relDeg_comp (i : K →+* L) (j : L →+* M) (u : Place M) :
    u.relDeg (j.comp i) = (u.comap j).relDeg i * u.relDeg j := by
  apply Nat.eq_of_mul_eq_mul_left (u.comap (j.comp i)).deg_pos
  rw [← deg_eq (i := j.comp i) rfl, u.comap_comp, ← mul_assoc, ← deg_eq (i := i) rfl,
    ← deg_eq (i := j) rfl]

lemma relDeg_equiv (e : K ≃+* L) (w : Place L) : w.relDeg e.toRingHom = 1 := by
  have := relDeg_comp e.symm.toRingHom e.toRingHom w
  rw [show e.toRingHom.comp e.symm.toRingHom = RingHom.id L from
    RingHom.ext e.apply_symm_apply, relDeg_id] at this
  exact Nat.eq_one_of_mul_eq_one_left this.symm

lemma mapUnits_symm (e : K ≃+* L) (h : w.comap e.toRingHom = v) (x : v.Completionˣ) :
    mapUnits (comap_symm_eq e h) (mapUnits h x) = x :=
  Units.ext (map_symm_apply_apply e h x)

lemma normMap_mapUnits (h : w.comap i = v) (x : v.Completionˣ) :
    normMap h (mapUnits h x) = x ^ w.relDeg i := by
  let := mapAlgebra i h
  apply Units.ext
  rw [← finrank_eq h]
  exact Algebra.norm_algebraMap x.val

lemma mapAlgebra_comp_tower (h : w.comap i = v) (h' : u.comap j = w) :
    letI := mapAlgebra i h
    letI := mapAlgebra j h'
    letI := mapAlgebra (j.comp i) (comap_comp_eq h h')
    IsScalarTower v.Completion w.Completion u.Completion := by
  let := mapAlgebra i h
  let := mapAlgebra j h'
  let := mapAlgebra (j.comp i) (comap_comp_eq h h')
  exact IsScalarTower.of_algebraMap_eq (map_comp_apply i j h h')

lemma normMap_congr {k : K →+* L} (hik : i = k) (h : w.comap i = v) (h' : w.comap k = v) :
    normMap h = normMap h' := by subst k; rfl

lemma normMap_comp (h : w.comap i = v) (h' : u.comap j = w) (x : u.Completionˣ) :
    normMap (comap_comp_eq h h') x = normMap h (normMap h' x) := by
  let := mapAlgebra i h
  let := mapAlgebra j h'
  let := mapAlgebra (j.comp i) (comap_comp_eq h h')
  have := mapAlgebra_comp_tower h h'
  exact Units.ext Algebra.norm_norm.symm

@[simp] lemma normMap_id (v : Place K) (x : v.Completionˣ) :
    normMap v.comap_id x = x := by simpa using normMap_mapUnits v.comap_id x

lemma normMap_equiv (e : K ≃+* L) (h : w.comap e.toRingHom = v) :
    normMap h = mapUnits (comap_symm_eq e h) := by
  refine MonoidHom.ext fun x => ?_
  rw [← mapUnits_symm e.symm (comap_symm_eq e h) x]
  change normMap h (mapUnits h _) = mapUnits _ (mapUnits h _)
  rw [normMap_mapUnits, mapUnits_symm e, relDeg_equiv, pow_one]

lemma mapUnits_equiv (e : K ≃+* L) (h : w.comap e.toRingHom = v) :
    mapUnits h = normMap (comap_symm_eq e h) := (normMap_equiv e.symm _).symm

lemma normMap_mapEquiv {F : Type*} [Field F] [NumberField F]
    {k : M →+* F} {z : Place F} (e : K ≃+* M) (e' : L ≃+* F)
    (hi : w.comap i = v) (hk : z.comap k = u)
    (he : u.comap e.toRingHom = v) (he' : z.comap e'.toRingHom = w)
    (h : ∀ x, k (e x) = e' (i x)) (x : w.Completionˣ) :
    normMap hk (mapUnits he' x) = mapUnits he (normMap hi x) := by
  rw [mapUnits_equiv e', mapUnits_equiv e, ← normMap_comp, ← normMap_comp]
  refine DFunLike.congr_fun (normMap_congr (RingHom.ext fun y => ?_) _ _) x
  change e'.symm (k y) = i (e.symm y)
  apply e'.injective
  rw [← h, e'.apply_symm_apply, e.apply_symm_apply]

end Place

namespace FinPlace

open Place

variable (v : FinPlace K)

lemma ord_pow (x : (fin v).Completionˣ) (n : ℕ) : v.ord (x ^ n) = n * v.ord x :=
  map_pow v.ordHom x n

lemma ord_div (x y : (fin v).Completionˣ) : v.ord (x / y) = v.ord x - v.ord y :=
  map_div v.ordHom x y

lemma ord_eq_zero_iff (x : (fin v).Completionˣ) :
    v.ord x = 0 ↔ ‖(x : (fin v).Completion)‖ = 1 := by simp [ord_eq_iff]

open scoped nonZeroDivisors in
lemma ord_algebraUnits (x : Kˣ) :
    v.ord ((fin v).algebraUnits x) =
      FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ x.val) := by
  rw [ord_eq_iff, coe_algebraUnits, Place.norm_algebraMap, abv_fin, ← radius_span]
  exact radius_eq _ (FractionalIdeal.spanSingleton_ne_zero_iff.mpr x.ne_zero)

variable {v} {w : FinPlace L} {i : K →+* L}

omit [NumberField K] [NumberField L] in
lemma liesOver_iff [Algebra K L] :
    w.asIdeal.LiesOver v.asIdeal ↔ w.comap (algebraMap K L) = v :=
  ⟨fun h => IsDedekindDomain.HeightOneSpectrum.ext h.1.symm,
   fun h => ⟨congrArg _ h.symm⟩⟩

omit [NumberField L] in
lemma e_eq (h : w.comap i = v) : w.e = v.e * w.relE i := by
  let := i.toAlgebra
  have := liesOver_iff.mpr h
  exact Ideal.ramificationIdx_tower v.asIdeal w.asIdeal

omit [NumberField K] [NumberField L] in
lemma f_eq (h : w.comap i = v) : w.f = v.f * w.relF i := by
  let := i.toAlgebra
  have := liesOver_iff.mpr h
  exact Ideal.inertiaDeg_tower v.asIdeal w.asIdeal

omit [NumberField K] in
lemma relF_pos (i : K →+* L) (w : FinPlace L) : 0 < w.relF i :=
  Nat.pos_of_mul_pos_left ((f_eq (i := i) (w := w) rfl) ▸ w.f_pos)

lemma relDeg_fin (i : K →+* L) (w : FinPlace L) :
    (fin w).relDeg i = w.relE i * w.relF i := by
  apply Nat.eq_of_mul_eq_mul_left (w.comap i).deg_pos
  rw [show (w.comap i).deg = (fin (w.comap i)).deg from rfl,
    ← Place.deg_eq («over» (i := i) rfl), deg_fin, deg_fin, deg, deg,
    e_eq (i := i) rfl, f_eq (i := i) rfl]
  exact mul_mul_mul_comm ..

lemma step_pow_relE (h : w.comap i = v) : w.step ^ w.relE i = v.step := by
  apply pow_left_inj₀ (pow_nonneg w.step_pos.le _) v.step_pos.le v.e_pos.ne' |>.mp
  rw [← pow_mul', ← e_eq h, step_pow_e, step_pow_e, ← h, resPrime_comap]

lemma absNorm_relF (h : w.comap i = v) :
    w.asIdeal.absNorm = v.asIdeal.absNorm ^ w.relF i := by
  rw [absNorm_eq, absNorm_eq, ← pow_mul, ← f_eq h, ← h, resPrime_comap]

lemma ord_mapUnits (h : (fin w).comap i = fin v) (x : (fin v).Completionˣ) :
    w.ord (mapUnits h x) = w.relE i * v.ord x := by
  have he : w.comap i = v := Place.fin.inj h
  rw [ord_eq_iff, norm_mapUnits, norm_eq, ← mul_neg, zpow_mul, zpow_natCast,
    step_pow_relE he]

lemma ord_normMap (h : (fin w).comap i = fin v) (x : (fin w).Completionˣ) :
    v.ord (normMap h x) = w.relF i * w.ord x := by
  have he : w.comap i = v := Place.fin.inj h
  rw [ord_eq_iff, norm_normMap, norm_eq, relDeg_fin, ← zpow_natCast, ← zpow_mul',
    Nat.cast_mul, mul_assoc, zpow_mul, zpow_natCast, step_pow_relE he, mul_neg]

lemma eventually_relE (i : K →+* L) : ∀ᶠ w : FinPlace L in cofinite, w.relE i = 1 := by
  let := i.toAlgebra
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show differentIdeal (𝓞 K) (𝓞 L) ≠ ⊥ from differentIdeal_ne_bot)
  have hx' : (x : L) ≠ 0 := by exact_mod_cast hx0
  filter_upwards [eventually_iff_fin.mp (eventually_one hx')] with w hw
  have hunr : Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal :=
    not_dvd_differentIdeal_iff.mp fun hd =>
      (w.abv_eq_one_iff x).mp hw ((Ideal.dvd_iff_le.mp hd) hx)
  exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt

end FinPlace

namespace Place

variable [Algebra K L] (g : Gal(L/K)) (w : Place L)

omit [NumberField K] in
lemma comap_smul_self : (g • w).comap (g : L →+* L) = w :=
  show (g⁻¹ • g • w) = w from inv_smul_smul ..

omit [NumberField K] in
@[simp] lemma deg_smul : (g • w).deg = w.deg := by
  rw [deg_eq (comap_smul_self g w)]
  exact (congrArg (w.deg * ·) (relDeg_equiv g.toRingEquiv _)).trans (mul_one _)

omit [NumberField K] in
@[simp] lemma weight_smul : (g • w).weight = w.weight := by simp [weight]

@[simp] lemma relDeg_smul :
    (g • w).relDeg (algebraMap K L) = w.relDeg (algebraMap K L) := by simp [relDeg]

omit [NumberField K] in
lemma smul_fin (z : FinPlace L) : g • fin z = fin (g • z) := rfl

lemma normMap_gal {v : Place K} {y z : Place L}
    (hy : y.comap (algebraMap K L) = v) (hz : z.comap (algebraMap K L) = v)
    (h : z.comap (g : L →+* L) = y) (x : y.Completionˣ) :
    normMap hz (mapUnits h x) = normMap hy x :=
  (normMap_mapEquiv (.refl K) g.toRingEquiv hy hz (comap_id v) h
    (fun a => (g.commutes a).symm) x).trans (mapUnits_id ..)

end Place

namespace FinPlace

open Place

variable (i : K →+* L) (v : FinPlace K)

instance instNonemptyAbove : Nonempty (Above i v) := ⟨(aboveEquiv i v).symm (Classical.arbitrary _)⟩

lemma comap_surjective : Surjective (comap i) := fun _ =>
  ⟨_, (Classical.arbitrary (Above i _)).property⟩

omit [NumberField K] [NumberField L] in
lemma eventually_above {P : FinPlace L → Prop} (h : ∀ᶠ w in cofinite, P w) :
    ∀ᶠ a : FinPlace K in cofinite, ∀ w : Above i a, P w.val := by
  refine (Set.Finite.image (comap i) (show {w | ¬ P w}.Finite from h)).subset ?_
  intro a ha
  obtain ⟨w, hw⟩ := not_forall.mp ha
  exact ⟨w.val, hw, w.property⟩

variable [Algebra K L] (g : Gal(L/K)) (w : FinPlace L)

omit [NumberField K] in
lemma abv_smul (x : L) : (g • w).abv x = w.abv (g.symm x) := Place.abv_smul g (fin w) x

open scoped Pointwise in
omit [NumberField K] in
lemma asIdeal_smul : (g • w).asIdeal = g • w.asIdeal :=
  Ideal.ext fun _ => by
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    rfl

end FinPlace

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Adele_Norm
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsAddHaarMeasureCompletionDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsPretransitiveAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.Adele.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_diag _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_single _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.apply_diag _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.coe_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_div _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_mul _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_pow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_zpow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.div_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.inv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.mul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.one_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.orderOf_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.prod_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.twist_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.count_ideal _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_single _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_ratEquiv _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.ratEquiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Place.psi_ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.resEmb_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Functoriality of ideles

* `map` (extension): covariant, placewise.
* `normMap` (norm): contravariant, product over places above.
* Their functoriality, continuity, interaction with single-place
  elements; projection formula; action on level subgroups.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Filter Topology NumberField
open scoped RestrictedProduct Classical

variable {K : Type*} [Field K] [NumberField K]

variable {L M : Type*} [Field L] [NumberField L] [Field M] [NumberField M]
variable {v : Place K} {w : Place L}

namespace Idele

variable (i : K →+* L)

variable {i} in
lemma normMap_single (h : w.comap i = v) (y : w.Completionˣ) :
    normMap i (single w y) = single v (Place.normMap h y) := by
  apply ext
  intro u
  rw [normMap_apply]
  rcases eq_or_ne u v with rfl | hne
  · rw [Finset.prod_eq_single_of_mem (⟨w, h⟩ : Place.Above i u) (Finset.mem_univ _)]
    · simp
    intro z _ hne
    rw [single_ne (fun e => hne (Subtype.ext e)), map_one]
  rw [single_ne hne]
  refine Finset.prod_eq_one fun z _ => ?_
  have : z.val ≠ w := by rintro rfl; exact hne (z.property.symm.trans h)
  rw [single_ne this, map_one]

@[simp] lemma normMap_id : normMap (RingHom.id K) = MonoidHom.id _ := by
  refine hom_ext (continuous_normMap _) continuous_id ?_
  intro v x
  rw [normMap_single v.comap_id, Place.normMap_id]; rfl

lemma normMap_comp (j : L →+* M) :
    normMap (j.comp i) = (normMap i).comp (normMap j) := by
  refine hom_ext (continuous_normMap _) ((continuous_normMap _).comp (continuous_normMap _)) ?_
  intro v x
  rw [MonoidHom.comp_apply, normMap_single (Place.comap_comp ..), normMap_single rfl,
    normMap_single rfl, ← Place.normMap_comp]

lemma normMap_mem_level {S : Set (Place K)} {y : Idele L}
    (hy : y ∈ level (Place.comap i ⁻¹' S)) : normMap i y ∈ level S :=
  mem_level.mpr fun _ hv => normMap_apply_mem i y
    (fun w => mem_level.mp hy w.val (fun h => hv (w.property ▸ h)))

lemma preimage_places (s : Set Nat.Primes) :
    Place.comap i ⁻¹' (places K s) = places L s :=
  Set.ext fun w => comap_mem_places i w

lemma normMap_mem_restricted {s : Set Nat.Primes} {y : Idele L}
    (hy : y ∈ restricted L s) : normMap i y ∈ restricted K s :=
  normMap_mem_level i (preimage_places i s ▸ hy)

end Idele
end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Adele_Ideal
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalInertia _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsAddHaarMeasureCompletionDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsPretransitiveAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Adele.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_diag _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_single _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.apply_diag _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.coe_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_div _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_mul _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_pow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_zpow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.div_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.inv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.mul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.one_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.orderOf_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.prod_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.twist_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_single _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_ratEquiv _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.ratEquiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Place.psi_ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.resEmb_apply _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces _root_.OAI.NumberTheory.Transcendence.Artin.mem_above
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The ideal and ideal class maps; compact representatives; discreteness

Ideals obtained from valuations. S-ideles generate mod the diagonal when
S kills the class group, thus for S sufficiently large. Also, away from
the class-group obstruction, we can use S-ideles for arbitrary S after
taking the classNumber-th power.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Filter Topology NumberField
open scoped RestrictedProduct Classical

variable {K : Type*} [Field K] [NumberField K]

namespace Idele

open FractionalIdeal
open scoped nonZeroDivisors

lemma ideal_surjective : Function.Surjective (ideal (K := K)) := by
  intro I
  choose u hu using fun v : FinPlace K => v.ord_surjective (count K v I.val)
  let y (w : Place K) : w.Completionˣ :=
    match w with
    | .fin v => u v
    | .inf _ => 1
  have he : ∀ᶠ w in cofinite, y w ∈ w.subgroup :=
    Place.eventually_iff_fin.mpr ((finite_factors I.val).mono fun v hv =>
      mem_subgroup_ord.mp ((hu v).trans hv))
  exact ⟨⟨y, he⟩, ideal_ext fun v => (count_ideal _ v).trans (hu v)⟩

@[simp] lemma ideal_diag (a : Kˣ) :
    ideal (diag a) = toPrincipalIdeal (𝓞 K) K a := by
  apply ideal_ext
  intro v
  rw [count_ideal, coe_toPrincipalIdeal]
  exact FinPlace.ord_algebraUnits _ _

lemma ideal_eq_one (x : Idele K) : ideal x = 1 ↔ x ∈ level ∅ := by
  rw [mem_level]
  constructor
  · intro h w _
    cases w with
    | fin v =>
      rw [← mem_subgroup_ord, ← count_ideal, h]
      exact count_one ..
    | inf => simp
  · intro h
    refine ideal_ext (fun v => ?_)
    rw [count_ideal, Units.val_one, count_one, mem_subgroup_ord]
    exact h _ (by simp)

lemma classMap_surjective : Function.Surjective (classMap (K := K)) := by
  refine ClassGroup.induction K (fun I => ?_)
  obtain ⟨x, rfl⟩ := ideal_surjective I
  exact ⟨x, rfl⟩

lemma classMap_eq_one (x : Idele K) :
    classMap x = 1 ↔ ideal x ∈ (toPrincipalIdeal (𝓞 K) K).range := by
  rw [classMap, MonoidHom.comp_apply, ClassGroup.mk_eq_one_iff,
    FractionalIdeal.isPrincipal_iff, mem_principal_ideals_iff]
  exact exists_congr fun _ => eq_comm

@[simp] lemma classMap_diag (a : Kˣ) : classMap (diag a) = 1 :=
  (classMap_eq_one _).mpr ⟨a, (ideal_diag a).symm⟩

lemma ker_classMap : (classMap (K := K)).ker = level ∅ ⊔ diag.range := by
  apply le_antisymm
  · intro x hx
    obtain ⟨a, ha⟩ := (classMap_eq_one x).mp hx
    have : ideal (x / diag a) = 1 := by rw [map_div, ideal_diag, ha, div_self']
    exact Subgroup.mem_sup.mpr ⟨_, (ideal_eq_one _).mp this, _, ⟨a, rfl⟩, div_mul_cancel ..⟩
  · refine sup_le (fun x hx => ?_) ?_
    · change classMap x = 1
      rw [classMap, MonoidHom.comp_apply, (ideal_eq_one x).mpr hx, map_one]
    rintro _ ⟨a, rfl⟩
    exact classMap_diag a

lemma ker_classMap_le (S : Set (Place K)) :
    classMap.ker ≤ level S ⊔ diag.range := by
  rw [ker_classMap]
  exact sup_le_sup (level_mono (Set.empty_subset _)) le_rfl

variable (K) in
lemma exists_clears : ∃ s, s.Finite ∧ Clears K s := by
  choose x hx using (classMap_surjective (K := K))
  choose s hs hu using fun c => exists_restricted (x c)
  refine ⟨⋃ c, s c, Set.finite_iUnion hs, top_unique ?_⟩
  intro y _
  have he : y / x (classMap y) ∈ classMap.ker := by
    change classMap _ = 1
    rw [map_div, hx, div_self']
  rw [← div_mul_cancel y (x (classMap y))]
  exact mul_mem (ker_classMap_le _ he)
    (Subgroup.mem_sup_left (restricted_mono (Set.subset_iUnion _ _) (hu (classMap y))))

/-! ### Compact representatives modulo the diagonal and arbitrary open subgroups -/

variable (K) in
lemma isCompact_unitBall : IsCompact (unitBall K) := by
  apply isCompact_pi
  · intro v
    rw [Units.isOpenEmbedding_val.isEmbedding.isCompact_iff]
    have : Units.val '' {y : v.Completionˣ | ‖(y : v.Completion)‖ = 1}
        = Metric.sphere 0 1 := by
      ext a
      rw [Metric.mem_sphere, dist_zero_right]
      exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy,
        fun h => ⟨Units.mk0 a (norm_pos_iff.mp (by rw [h]; norm_num)), h, rfl⟩⟩
    rw [this]
    exact isCompact_sphere ..
  · exact .of_forall fun v y h => (v.mem_subgroup y).mpr fun _ => h

lemma exists_unitBall {x : Idele K} (hx : x ∈ level ∅) :
    ∃ y ∈ unitBall K, ∀ H : Subgroup (Idele K), IsOpen (H : Set (Idele K)) →
      x / y ∈ H := by
  have hm t v : radial x t v ∈ v.subgroup := by cases v <;> simp [radial]
  let f (t : ℝ) : Idele K := ⟨radial x t, .of_forall (hm t)⟩
  have hc : Continuous f := by
    refine continuous_of_eventually ?_ (.of_forall fun v t => hm t v)
    intro v
    change Continuous fun t => radial x t v
    cases v with
    | fin => exact continuous_const
    | inf w =>
      rw [Units.isOpenEmbedding_val.isEmbedding.isInducing.continuous_iff]
      simp only [Function.comp_def, radial, Units.coe_map, Units.val_mk0,
        RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
      fun_prop
  have h0 : f 0 = 1 := by
    apply ext; intro v
    change radial x 0 v = 1
    cases v with
    | fin => rfl
    | inf => ext; simp [radial]
  refine ⟨x / f 1, fun v => ?_, fun H hH => ?_⟩
  · change ‖(x v / radial x 1 v : v.Completionˣ).val‖ = 1
    cases v with
    | fin w =>
      simpa [radial] using (mem_level.mp hx (.fin w) (by simp))
    | inf w =>
      have hp := norm_pos_iff.mpr (x (.inf w)).ne_zero
      simp [radial, norm_algebraMap', Real.exp_log hp, hp.ne']
  · rw [div_div_cancel]
    have he : f ⁻¹' (H : Set (Idele K)) = Set.univ :=
      (IsClopen.preimage ⟨H.isClosed_of_isOpen hH, hH⟩ hc).eq_univ
        ⟨0, by simp [h0]⟩
    exact Set.eq_univ_iff_forall.mp he 1

open scoped Pointwise in
variable (K) in
lemma compact_reps :
    ∃ s, IsCompact s ∧ ∀ x : Idele K, ∃ y ∈ s, ∀ H : Subgroup (Idele K),
      IsOpen (H : Set (Idele K)) → diag.range ≤ H → x / y ∈ H := by
  choose g hg using (classMap_surjective (K := K))
  refine ⟨Set.range g * unitBall K, (Set.finite_range _).isCompact.mul (isCompact_unitBall K),
    fun x => ?_⟩
  have : x / g (classMap x) ∈ classMap.ker := by
    change classMap _ = 1
    rw [map_div, hg, div_self']
  rw [ker_classMap] at this
  obtain ⟨u, hu, a, ha, e⟩ := Subgroup.mem_sup.mp this
  obtain ⟨y, hy, h⟩ := exists_unitBall hu
  exact ⟨_, Set.mul_mem_mul (Set.mem_range_self (classMap x)) hy, fun H hH hd => by
    rw [← div_div, ← e, mul_div_right_comm]
    exact H.mul_mem (h H hH) (hd ha)⟩

lemma finiteIndex {H : Subgroup (Idele K)} (hH : IsOpen (H : Set (Idele K)))
    (hd : diag.range ≤ H) : H.FiniteIndex := by
  have : DiscreteTopology (Idele K ⧸ H) := QuotientGroup.discreteTopology_iff.mpr hH
  obtain ⟨s, hc, hs⟩ := compact_reps K
  have : CompactSpace (Idele K ⧸ H) := by
    have he : QuotientGroup.mk '' s = (Set.univ : Set (Idele K ⧸ H)) := by
      refine Set.eq_univ_of_forall fun q => ?_
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective H q
      obtain ⟨y, hy, hy'⟩ := hs x
      exact ⟨y, hy, (QuotientGroup.eq_iff_div_mem.mpr (hy' H hH hd)).symm⟩
    exact ⟨he ▸ hc.image QuotientGroup.continuous_mk⟩
  have : Finite (Idele K ⧸ H) := finite_of_compact_of_discrete
  exact ⟨Nat.card_pos.ne'⟩

end Idele

namespace Adele

lemma trivial_of_small (a : K) (ha : ∀ v : Place K, v.abv a ≤ 1)
    (ha' : ∃ v : Place K, v.abv a < 1) : a = 0 := by
  by_contra hne
  obtain ⟨w, hw⟩ := ha'
  let f (v : Place K) := v.weight * Real.log (v.abv a)
  have hn v : f v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos v.weight_pos.le
    (Real.log_nonpos (v.abv.nonneg _) (ha v))
  have hw' : f w < 0 := mul_neg_of_pos_of_neg w.weight_pos (Real.log_neg (w.abv.pos hne) hw)
  have hf : (Function.support f).Finite :=
    (Place.hasFiniteSupport_log a).subset (fun v hv h => hv (by simp [f, h]))
  have : ∑ᶠ v, f v < 0 := by
    rw [finsum_eq_sum_of_support_subset _ (s := hf.toFinset) (by simp)]
    exact Finset.sum_neg' (fun v _ => hn v) ⟨w, hf.mem_toFinset.mpr hw'.ne, hw'⟩
  exact this.ne (Place.product_formula a)

instance instDiscreteTopologySubtypeMemAddSubgroupPrincipal : DiscreteTopology (principal K) := by
  apply discreteTopology_of_isOpen_singleton_zero
  let U (v : Place K) := if v.IsInf then Metric.ball (0 : v.Completion) 1 else (v.subring : Set _)
  have ho : IsOpen (pi U) := by
    refine isOpen_pi (fun v => ?_) ?_
    · by_cases h : v.IsInf
      · simp [U, h]
      · simpa [U, h] using v.isOpen_subring
    · exact Place.eventually_not_isInf.mono fun v hv => by simp [U, hv]
  have he : Subtype.val ⁻¹' pi U = ({0} : Set (principal K)) := by
    apply Set.Subset.antisymm
    · rintro ⟨_, a, rfl⟩ hx
      have hv v : algebraMap K v.Completion a ∈ U v := hx v
      have : a = 0 := by
        apply trivial_of_small
        · intro v
          cases v with
          | fin w => simpa [U] using hv (.fin w)
          | inf w => exact le_of_lt (by simpa [U] using hv (.inf w))
        · let w : InfinitePlace K := Classical.ofNonempty
          exact ⟨.inf w, by simpa [U] using hv (.inf w)⟩
      exact Set.mem_singleton_iff.mpr (Subtype.ext (by simp [this]))
    · rw [Set.singleton_subset_iff]
      intro v
      change 0 ∈ U v
      cases v <;> simp [U]
  exact he ▸ ho.preimage continuous_subtype_val

end Adele

namespace Idele

instance instDiscreteTopologySubtypeMemSubgroupRangeUnitsDiag : DiscreteTopology (diag (K := K)).range := by
  let f (x : (diag (K := K)).range) : Adele.principal K :=
    ⟨toAdele x, by obtain ⟨_, a, rfl⟩ := x; exact ⟨_, (toAdele_diag a).symm⟩⟩
  have hc : Continuous f := (continuous_toAdele.comp continuous_subtype_val).subtype_mk _
  have hi : Function.Injective f := fun _ _ e => Subtype.ext (toAdele_injective (congrArg Subtype.val e))
  apply discreteTopology_of_isOpen_singleton_one
  rw [← Set.preimage_image_eq ({1} : Set (diag (K := K)).range) hi]
  exact (isOpen_discrete _).preimage hc

end Idele
end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Galois
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instFunLikeSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instMonoidHomClassSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsGaloisPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalInertia _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Absolute Galois groups

`GQ` is the Galois group of the algebraic numbers inside `ℂ`, with its Krull topology.
`GK K` is the subgroup fixing the algebraic numbers in a field `K` inside `ℂ`.

This file provides a few reusable lemmas about the topology and a convenience API for the
interaction between `IntermediateField ℚ ℂ` and `IntermediateField ℚ qbar`.

For the `.instances` diamond between the `Algebra ℚ _` instances on intermediate fields,
`attribute [local implicit_reducible] RingHom.codRestrict Rat.castHom` may help.
-/

section
noncomputable section

open IntermediateField Filter
open scoped Topology

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.Transcendence

/-! ### The Krull topology -/

/-! ### Global groups -/

variable (K : IntermediateField ℚ ℂ)

/-! ### Number fields inside `ℂ` -/

section Finite

variable [NumberField K]

theorem index_GK : (GK K).index = Module.finrank ℚ K :=
  ((equivQPart K).toLinearEquiv.finrank_eq.trans
    (IntermediateField.finrank_eq_fixingSubgroup_index qbar (qPart K))).symm

instance finiteIndex_GK : (GK K).FiniteIndex where
  index_ne_zero := by rw [index_GK]; exact Module.finrank_pos.ne'

variable (L : IntermediateField ℚ ℂ) [NumberField L]

theorem qPart_sup : qPart (K ⊔ L) = qPart K ⊔ qPart L := by
  conv_lhs => rw [← map_qPart K, ← map_qPart L]
  rw [← IntermediateField.map_sup, qPart_map]

theorem GK_sup : GK (K ⊔ L) = GK K ⊓ GK L := by
  unfold GK
  rw [qPart_sup, fixingSubgroup_sup]

end Finite

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_CFT_Char
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsGaloisPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalInertia _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Characters

Characters valued in the algebraic numbers (`qbar`) with open kernel.
Used for reciprocity; range not required to be finite (automatic over compact
domains).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT

open Filter Topology

namespace Char

variable {G H : Type*} [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H]

variable (χ : Char G)

variable [IsTopologicalGroup G]

lemma finiteIndex_ker [CompactSpace G] : χ.ker.FiniteIndex := by
  let := QuotientGroup.discreteTopology_iff.mpr χ.isOpen_ker
  have : Finite (G ⧸ χ.ker) := finite_of_compact_of_discrete
  exact ⟨Nat.card_pos.ne'⟩

omit [IsTopologicalGroup G] in
lemma isCyclic_quotient (h : χ.ker.FiniteIndex) : IsCyclic (G ⧸ χ.ker) := by
  apply isCyclic_of_injective_ringHom (QuotientGroup.lift χ.ker χ.toMonoidHom le_rfl)
  rw [injective_iff_map_eq_one]
  rintro x
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective _ x
  exact (QuotientGroup.eq_one_iff (N := χ.ker) g).mpr

lemma orderOf_eq (h : χ.ker.FiniteIndex) : orderOf χ = χ.ker.index := by
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    refine ext fun g => ?_
    rw [one_apply, pow_apply, ← map_pow]
    exact χ.ker.pow_index_mem g
  have := χ.isCyclic_quotient h
  obtain ⟨x,hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G ⧸ χ.ker)
  rw [Subgroup.index, ← hx]
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective _ x
  apply orderOf_dvd_of_pow_eq_one
  rw [← map_pow]
  apply (QuotientGroup.eq_one_iff _).mpr
  rw [χ.mem_ker, map_pow, ← pow_apply, pow_orderOf_eq_one, one_apply]

lemma orderOf_pos [CompactSpace G] : 0 < orderOf χ :=
  (χ.orderOf_eq χ.finiteIndex_ker).symm ▸ Nat.pos_of_ne_zero χ.finiteIndex_ker.index_ne_zero

end Char

end OAI.NumberTheory.Transcendence.Arith.CFT
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_CFT_Hecke
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instDiscreteTopologySubtypeMemAddSubgroupPrincipal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instDiscreteTopologySubtypeMemSubgroupRangeUnitsDiag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsGaloisPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalInertia _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsAddHaarMeasureCompletionDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsPretransitiveAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Adele.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_diag _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_single _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onH_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onRel_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.cycChar_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeHom_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_id _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.block_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.block_packs _root_.OAI.NumberTheory.Transcendence.Arith.Idele.classMap_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.count_ideal _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.diag_mem_restricted _root_.OAI.NumberTheory.Transcendence.Arith.Idele.extend_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.extend_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.ideal_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.map_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_single _root_.OAI.NumberTheory.Transcendence.Arith.Idele.normMap_id _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixedField_localGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixingSubgroup_localField _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.mem_localInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_ratEquiv _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.ratEquiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Above.val_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.base_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_mapUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.deg_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.normMap_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Place.psi_ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.rat_deg _root_.OAI.NumberTheory.Transcendence.Arith.Place.rat_weight _root_.OAI.NumberTheory.Transcendence.Arith.Place.relDeg_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.relDeg_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.resEmb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.weight_smul _root_.OAI.NumberTheory.Transcendence.Arith.apply_archConj _root_.OAI.NumberTheory.Transcendence.Arith.archConjK_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_one _root_.OAI.NumberTheory.Transcendence.Arith.coe_archConjK _root_.OAI.NumberTheory.Transcendence.Arith.coe_conjQ _root_.OAI.NumberTheory.Transcendence.Arith.comap_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.conjQ_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.fin_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.inf_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.dim_res _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.mem_above _root_.OAI.NumberTheory.Transcendence.Artin.res_refl _root_.OAI.NumberTheory.Transcendence.Artin.res_res _root_.OAI.NumberTheory.Transcendence.GKEquiv_apply _root_.OAI.NumberTheory.Transcendence.GK_apply_inclAlg _root_.OAI.NumberTheory.Transcendence.GKrel_self _root_.OAI.NumberTheory.Transcendence.GalLift.coe_pull _root_.OAI.NumberTheory.Transcendence.coe_inclAlg _root_.OAI.NumberTheory.Transcendence.coe_restrictRel _root_.OAI.NumberTheory.Transcendence.galRelEquiv_mk _root_.OAI.NumberTheory.Transcendence.inclAlg_restrictRel _root_.OAI.NumberTheory.Transcendence.ker_restrictRel _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite order Hecke characters

Characters of the idele class group with open kernel (in particular finite order),
valued in our fixed algebraic closure `qbar`.
Euler values use uniformizers (not inverse), at ramified places set to zero.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT

open Filter Topology NumberField
open scoped Classical

variable (K : Type*) [Field K] [NumberField K]

namespace Hecke

variable {K} (ψ : Hecke K)

lemma mem_ker {x : Idele K} : x ∈ ψ.ker ↔ ψ x = 1 := Iff.rfl

lemma locallyConstant : IsLocallyConstant ψ := ψ.toChar.locallyConstant

@[fun_prop] lemma continuous : Continuous ψ := ψ.locallyConstant.continuous

lemma component_apply (v : Place K) (x) : ψ.component v x = ψ (Idele.single v x) := rfl

lemma parity_eq_or (v : InfinitePlace K) :
    ψ.parity v = 1 ∨ ψ.parity v = -1 := by
  rw [parity, ← mul_self_eq_one_iff, ← map_mul]
  simp

open Place

section
variable {ψ} {v : FinPlace K}

lemma unramified_iff :
    ψ.Unramified v ↔ ∀ x, v.ord x = 0 → ψ.component (fin v) x = 1 := by
  simp [Unramified, FinPlace.ord_eq_iff]

lemma Unramified.euler_eq (h : ψ.Unramified v) :
    ψ.euler v = ψ.component (fin v) v.uniformizer := ite_eq_left h

lemma Unramified.component_eq (h : ψ.Unramified v) (x) :
    ψ.component (fin v) x = ψ.euler v ^ v.ord x := by
  rw [h.euler_eq, ← map_zpow, ← div_eq_one_iff_eq ((ψ.component _).ne_zero _), ← map_div]
  apply unramified_iff.mp h
  change Multiplicative.toAdd (v.ordHom _) = 0
  rw [map_div, map_zpow, toAdd_div, toAdd_zpow]
  change v.ord x - _ • v.ord v.uniformizer = 0
  simp

lemma Unramified.pow (h : ψ.Unramified v) (n : ℕ) : (ψ ^ n).Unramified v := by
  intro x hx; simp [h x hx]

lemma Unramified.euler_pow (h : ψ.Unramified v) (n : ℕ) :
    (ψ ^ n).euler v = ψ.euler v ^ n := by simp [euler, h, h.pow]

end

end Hecke
end OAI.NumberTheory.Transcendence.Arith.CFT
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_CFT_HeckeExt
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instDiscreteTopologySubtypeMemAddSubgroupPrincipal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instDiscreteTopologySubtypeMemSubgroupRangeUnitsDiag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsGaloisPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalInertia _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsAddHaarMeasureCompletionDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsPretransitiveAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Adele.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_diag _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_single _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onH_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onRel_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.cycChar_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeHom_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_id _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.classMap_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.count_ideal _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.ideal_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.map_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_single _root_.OAI.NumberTheory.Transcendence.Arith.Idele.normMap_id _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixedField_localGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixingSubgroup_localField _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.mem_localInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_ratEquiv _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.ratEquiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Above.val_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.base_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_mapUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.deg_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.normMap_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Place.psi_ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.rat_deg _root_.OAI.NumberTheory.Transcendence.Arith.Place.rat_weight _root_.OAI.NumberTheory.Transcendence.Arith.Place.relDeg_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.relDeg_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.resEmb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.weight_smul _root_.OAI.NumberTheory.Transcendence.Arith.apply_archConj _root_.OAI.NumberTheory.Transcendence.Arith.archConjK_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_one _root_.OAI.NumberTheory.Transcendence.Arith.coe_archConjK _root_.OAI.NumberTheory.Transcendence.Arith.coe_conjQ _root_.OAI.NumberTheory.Transcendence.Arith.conjQ_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.dim_res _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.mem_above _root_.OAI.NumberTheory.Transcendence.Artin.res_refl _root_.OAI.NumberTheory.Transcendence.Artin.res_res _root_.OAI.NumberTheory.Transcendence.GKEquiv_apply _root_.OAI.NumberTheory.Transcendence.GK_apply_inclAlg _root_.OAI.NumberTheory.Transcendence.GKrel_self _root_.OAI.NumberTheory.Transcendence.GalLift.coe_pull _root_.OAI.NumberTheory.Transcendence.coe_inclAlg _root_.OAI.NumberTheory.Transcendence.coe_restrictRel _root_.OAI.NumberTheory.Transcendence.galRelEquiv_mk _root_.OAI.NumberTheory.Transcendence.inclAlg_restrictRel _root_.OAI.NumberTheory.Transcendence.ker_restrictRel _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Uniqueness by almost-all Euler data
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT.Hecke

open Filter NumberField Place

variable {K : Type*} [Field K] [NumberField K] (ψ : Hecke K)

lemma le_ker_diag : Idele.diag.range ≤ ψ.ker := by
  rintro _ ⟨x, rfl⟩
  exact ψ.principal x

lemma eventually_unramified : ∀ᶠ v : FinPlace K in cofinite, ψ.Unramified v :=
  (Place.eventually_iff_fin.mp (Idele.eventually_single_le ψ.isOpen_ker)).mono
    (fun _ h _ hx => h hx)

lemma tail_le_ker_iff (S : Set (Place K)) (hs : ∀ v : InfinitePlace K, .inf v ∈ S) :
    Idele.tail S ≤ ψ.ker ↔ ∀ v : FinPlace K, .fin v ∉ S → ψ.Unramified v := by
  rw [Idele.tail_le_iff (ψ.ker.isClosed_of_isOpen ψ.isOpen_ker)]
  constructor
  · intro h v hv x hx
    exact h _ hv hx
  · rintro h (v|v) hv x hx
    · exact (hv (hs v)).elim
    · exact h v hv x hx

variable {ψ η : Hecke K}

lemma ext_uniformizer
    (h : ∀ᶠ v : FinPlace K in cofinite,
      ∃ x, v.ord x = 1 ∧ ψ.component (.fin v) x = η.component (.fin v) x) : ψ = η := by
  rw [← div_eq_one]
  suffices he : (ψ / η).ker = ⊤ from
    ext (fun _ => (ψ / η).mem_ker.mp <| he ▸ Subgroup.mem_top _)
  refine Idele.eq_top_of_uniformizers (ψ / η).isOpen_ker (ψ / η).le_ker_diag ?_
  filter_upwards [h] with v ⟨x,hx,h⟩
  refine ⟨x,hx, ?_⟩
  change (ψ/η).component _ x = 1
  simp [h]

end OAI.NumberTheory.Transcendence.Arith.CFT.Hecke
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Local_Action
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsGaloisPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalInertia _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixedField_localGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixingSubgroup_localField _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.mem_localInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local Galois action

The Krull-topological group `GQp p` acts continuously and isometrically on `Qpbar p`,
`ℂ_[p]` and their integer rings. We also define inertia, (geometric) Frobenius representatives,
the unramified part of `Qpbar p`, and the cyclotomic character.

Open `OAI.NumberTheory.Transcendence.Arith.Local` for scoped action instances; see also the header of
`Local.Basic`. For residue fields, combining the action by an element of a subgroup with
`ResidueField.residue_smul` may lead to an instance diamond that commutes definitionally,
but not at instances transparency; you may want to coerce to the ambient group first.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local

open Filter IsLocalRing
open scoped Topology

variable (p : ℕ) [Fact p.Prime]

/-! ### Isometric actions, completions -/

section Completion
open UniformSpace Completion

theorem continuousSMul_of_denseRange {G X I : Type*} [TopologicalSpace G]
    [PseudoMetricSpace X] [SMul G X] [IsIsometricSMul G X]
    {f : I → X} (hd : DenseRange f)
    (hc : ∀ i, Continuous (fun g : G => g • f i)) :
    ContinuousSMul G X := by
  refine ⟨continuous_iff_continuousAt.mpr fun x => Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨i, hi⟩ := hd.exists_dist_lt x.2 (show 0 < ε / 3 by positivity)
  filter_upwards [
    Metric.tendsto_nhds.mp (((hc i).comp continuous_fst).tendsto x) (ε / 3) (by positivity),
    (continuous_snd.tendsto x).eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr hi))]
    with y hy hy'
  apply (dist_triangle4 _ (y.1 • f i) (x.1 • f i) _).trans_lt
  rw [(isometry_smul X y.1).dist_eq, (isometry_smul X x.1).dist_eq, dist_comm (f i)]
  exact (add_lt_add (add_lt_add hy' hy) hi).trans_le (by linarith)

end Completion

/-! ### Galois action -/

section
variable (K L : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NormedField L] [NormedAlgebra K L] [Algebra.IsAlgebraic K L]

scoped instance instContinuousSMulAlgEquiv_solutions : ContinuousSMul Gal(L/K) L :=
  continuousSMul_of_denseRange (f := id) (denseRange_id) fun x =>
    continuous_iff_continuousAt.mpr fun g =>
      tendsto_const_nhds.congr'
        (EventuallyEq.symm (eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic x) g))

theorem norm_gal_apply (g : Gal(L/K)) (x : L) : ‖g x‖ = ‖x‖ :=
  (isometry_smul L g).norm_map_of_map_zero (smul_zero g) x

end

variable {p}

@[simp]
theorem norm_gqp_apply (g : GQp p) (x : Qpbar p) : ‖g x‖ = ‖x‖ :=
  norm_gal_apply _ _ g x

/-! ### Actions on integers and residue -/

section Integers

variable {G K : Type*} [Group G] [NormedField K] [IsUltrametricDist K]
  [MulSemiringAction G K] [IsIsometricSMul G K]

scoped instance instContinuousSMulSubtypeMemValuationSubringIntegers [TopologicalSpace G] [ContinuousSMul G K] : ContinuousSMul G (integers K) :=
  Topology.IsInducing.subtypeVal.continuousSMul (Y := integers K) continuous_id (fun {_ _} => rfl)

theorem eventually_smul_res [TopologicalSpace G] [ContinuousSMul G K] (g : G) (x : res K) :
    ∀ᶠ h in 𝓝 g, h • x = g • x := by
  obtain ⟨x, rfl⟩ := residue_surjective x
  filter_upwards [
    Metric.tendsto_nhds.mp ((continuous_id.smul (continuous_const (y := x))).tendsto g) 1
      zero_lt_one]
    with h hh
  rw [← ResidueField.residue_smul, ← ResidueField.residue_smul, residue_eq_iff_norm,
    ← dist_eq_norm]
  exact hh

end Integers

/-! ### Inertia and Frobenius -/

theorem mem_inertia {g : GQp p} :
    g ∈ inertia p ↔ ∀ x : res (Qpbar p), g • x = x := by
  rw [inertia, MonoidHom.mem_ker, Equiv.ext_iff]
  rfl

variable {g h : GQp p} {q r : ℕ}

theorem isGeoFrob_iff_res :
    IsGeoFrob g q ↔ ∀ x : res (Qpbar p), (g • x) ^ q = x := by
  rw [residue_surjective.forall]
  simp_rw [← ResidueField.residue_smul, ← map_pow, residue_eq_iff_norm]
  exact ⟨fun h x => h x x.prop, fun h x hx => h ⟨x, hx⟩⟩

@[simp]
theorem isGeoFrob_one : IsGeoFrob g 1 ↔ g ∈ inertia p := by
  simp [isGeoFrob_iff_res, mem_inertia]

theorem mem_inertia_iff_norm :
    g ∈ inertia p ↔ ∀ x : Qpbar p, ‖x‖ ≤ 1 → ‖g x - x‖ < 1 := by
  rw [← isGeoFrob_one, IsGeoFrob]
  simp

theorem isClosed_setOf_isGeoFrob (p : ℕ) [Fact p.Prime] (q : ℕ) :
    IsClosed {g : GQp p | IsGeoFrob g q} := by
  refine isClosed_iff_frequently.mpr fun g hg => isGeoFrob_iff_res.mpr fun x => ?_
  obtain ⟨h, hh, he⟩ := (hg.and_eventually (eventually_smul_res g x)).exists
  rw [← he]
  exact isGeoFrob_iff_res.mp hh x

variable (p) in
theorem isClosed_inertia : IsClosed (inertia p : Set (GQp p)) := by
  simpa using isClosed_setOf_isGeoFrob p 1

namespace IsGeoFrob

theorem res_eq (hg : IsGeoFrob g q) (x : res (Qpbar p)) :
    (g • x) ^ q = x := isGeoFrob_iff_res.mp hg x

theorem inv_res (hg : IsGeoFrob g q) (x : res (Qpbar p)) :
    g⁻¹ • x = x ^ q := by simpa using (hg.res_eq (g⁻¹ • x)).symm

theorem mul (hg : IsGeoFrob g q) (hh : IsGeoFrob h r) :
    IsGeoFrob (g * h) (q * r) :=
  isGeoFrob_iff_res.mpr fun x => by rw [mul_smul, pow_mul, hg.res_eq, hh.res_eq]

theorem pow (hg : IsGeoFrob g q) (n : ℕ) :
    IsGeoFrob (g ^ n) (q ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul hg

theorem inv_mul_mem_inertia (hg : IsGeoFrob g q) (hh : IsGeoFrob h q) :
    g⁻¹ * h ∈ inertia p :=
  mem_inertia.mpr fun x => by rw [mul_smul, hg.inv_res, hh.res_eq]

theorem mul_inertia (hg : IsGeoFrob g q) (hh : h ∈ inertia p) :
    IsGeoFrob (g * h) q := by simpa using hg.mul (isGeoFrob_one.mpr hh)

end IsGeoFrob

/-! ### Completed intermediate fields -/

/-! ### G-stable intermediate fields -/

/-! ### Unramified extension -/

open IntermediateField

variable (p)

@[simp]
theorem fixingSubgroup_unram : (unram p).fixingSubgroup = inertia p :=
  InfiniteGalois.fixingSubgroup_fixedField ⟨_, isClosed_inertia p⟩

instance instIsGaloisPadicSubtypeQpbarMemIntermediateFieldUnram : IsGalois ℚ_[p] (unram p) :=
  (InfiniteGalois.normal_iff_isGalois _).mp (by rw [fixingSubgroup_unram]; infer_instance)

/-! ### Cyclotomic character -/

end OAI.NumberTheory.Transcendence.Arith.Local
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Local_Defs
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instFunLikeSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instMonoidHomClassSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local-global Galois theory: definitions

We encode *pointed* p-adic places of a number field inside `ℂ` via embeddings of
the full `qbar` into `Qpbar p`. The associated Frobenius elements are **geometric**
(inverse acts by a positive power on residue); we do not choose a distinguished one.

See also headers of `Local.Basic` and `Local.Action` for scoped instances.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local

open IntermediateField Filter
open scoped Topology

variable {p : ℕ} [Fact p.Prime]

/-! ### Restriction to qbar -/

section
variable (ι : qbar →+* Qpbar p)

scoped instance instNonemptyRingHomSubtypeComplexMemIntermediateFieldRatQbarQpbar : Nonempty (qbar →+* Qpbar p) :=
  ⟨(IsAlgClosed.lift (R := ℚ)).toRingHom⟩

/-! ### Global cyclotomic character -/

end

/-! ### Associated local fields and Galois groups -/

variable (K L : IntermediateField ℚ ℂ) (ι : qbar →+* Qpbar p)

theorem isClosed_localGal : IsClosed (localGal K ι : Set (GQp p)) :=
  (isClosed_GK K).preimage (continuous_resQ ι)

instance instCompactSpaceSubtypeGQpMemSubgroupLocalGal : CompactSpace (localGal K ι) :=
  isCompact_iff_compactSpace.mp (isClosed_localGal K ι).isCompact

theorem localGal_antitone : Antitone (localGal · ι) :=
  fun _ _ h _ hg => GK_antitone h hg

theorem localField_monotone : Monotone (localField · ι) :=
  fun _ _ h => (localField_le _ _).mpr fun x hx => emb_mem_localField _ _ x (h hx)

section Finite
variable [NumberField K]

theorem isOpen_localGal : IsOpen (localGal K ι : Set (GQp p)) :=
  (isOpen_GK K).preimage (continuous_resQ ι)

instance instFiniteDimensionalPadicSubtypeQpbarMemIntermediateFieldLocalField : FiniteDimensional ℚ_[p] (localField K ι) :=
  (InfiniteGalois.isOpen_iff_finite _).mp (by
    rw [fixingSubgroup_localField]; exact isOpen_localGal K ι)

omit [NumberField K] in
theorem index_localGal :
    (localGal K ι).index = Module.finrank ℚ_[p] (localField K ι) := by
  rw [← fixingSubgroup_localField, finrank_eq_fixingSubgroup_index]

instance instFiniteIndexGQpLocalGal : (localGal K ι).FiniteIndex :=
  ⟨by rw [index_localGal]; exact Module.finrank_pos.ne'⟩

end Finite

/-! ### Residue cardinality and degree -/

section Finite
variable [NumberField K]

theorem resCard_eq_pow_finrank :
    resCard K ι = p ^ Module.finrank (res ℚ_[p]) (res (localField K ι)) := by
  rw [resCard, localResCard, Module.natCard_eq_pow_finrank (K := res ℚ_[p]), card_res_qp]

theorem resDeg_eq_finrank :
    resDeg K ι = Module.finrank (res ℚ_[p]) (res (localField K ι)) := by
  rw [resDeg, resCard_eq_pow_finrank, Nat.log_pow (Fact.out : p.Prime).one_lt]

theorem resCard_eq_pow :
    resCard K ι = p ^ resDeg K ι := by rw [resDeg_eq_finrank, resCard_eq_pow_finrank]

theorem resDeg_pos : 0 < resDeg K ι := by
  rw [resDeg_eq_finrank]
  exact Module.finrank_pos

variable {K L} [NumberField L]

theorem resDeg_dvd (h : K ≤ L) : resDeg K ι ∣ resDeg L ι := by
  let := inclusionAlgebra (localField_monotone ι h)
  haveI : Module.Free (res (localField K ι)) (res (localField L ι)) := Module.Free.of_divisionRing _ _
  rw [resDeg_eq_finrank, resDeg_eq_finrank]
  exact ⟨_, (Module.finrank_mul_finrank _ (res (localField K ι)) _).symm⟩

end Finite

theorem card_res_congr {F L : Type*} [NormedField F] [NormedField L]
    [IsUltrametricDist F] [IsUltrametricDist L]
    (e : F ≃+* L) (he : Isometry e) :
    Nat.card (res F) = Nat.card (res L) := by
  let f := mapRes e.toRingHom he
  refine Nat.card_congr (Equiv.ofBijective f ⟨f.injective, fun x => ?_⟩)
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective x
  have h : ‖e.symm x‖ ≤ 1 := by
    rw [← he.norm_map_of_map_zero (map_zero e), e.apply_symm_apply]
    exact x.prop
  exact ⟨IsLocalRing.residue _ ⟨e.symm x, h⟩,
    congrArg (IsLocalRing.residue _) (show mapInt e.toRingHom he _ = x from
      Subtype.ext (e.apply_symm_apply x))⟩

/-! ### Frobenius -/

/-! ### Place relation -/

/-! ### Topological Chebotarev interface -/

end OAI.NumberTheory.Transcendence.Arith.Local
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Place_Residue
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instDiscreteTopologySubtypeMemAddSubgroupPrincipal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instSecondCountableTopology _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instDiscreteTopologySubtypeMemSubgroupRangeUnitsDiag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instSecondCountableTopology _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsAddHaarMeasureCompletionDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instSecondCountableTopologyUnitsCompletion _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Residue field of a completion -/

section
noncomputable section

open NumberField IsLocalRing

namespace OAI.NumberTheory.Transcendence.Arith
open Local

variable {K : Type*} [Field K] [NumberField K]

namespace FinPlace

variable (v : FinPlace K)

lemma card_res : Nat.card (res v.place.Completion) = v.asIdeal.absNorm :=
  Nat.card_congr v.residueEquiv.toEquiv.symm

end FinPlace

lemma PPlace.card_res {p : ℕ} (v : PPlace K p) :
    Nat.card (res v.place.Completion) = v.val.asIdeal.absNorm :=
  v.val.card_res

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Local_Place
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instDiscreteTopologySubtypeMemAddSubgroupPrincipal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instSecondCountableTopology _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instFunLikeSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instMonoidHomClassSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instDiscreteTopologySubtypeMemSubgroupRangeUnitsDiag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instSecondCountableTopology _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsAddHaarMeasureCompletionDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instSecondCountableTopologyUnitsCompletion _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.Adele.algebraMap_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_diag _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_single _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Adele.smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.coe_toMonoidHom _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.coe_toUnits _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.comp_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.div_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.inv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.ker_toUnits _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.ker_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.mul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onH_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onRel_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.one_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.prod_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.restrict_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.twist_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.cycChar_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.GalChar.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.apply_diag _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.coe_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_div _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_mul _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_pow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_zpow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.div_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.inv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.mul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.one_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.orderOf_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.prod_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.twist_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeHom_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_mul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_one _root_.OAI.NumberTheory.Transcendence.Arith.Idele.block_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.block_packs _root_.OAI.NumberTheory.Transcendence.Arith.Idele.classMap_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.count_ideal _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.diag_apply_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.diag_mem_restricted _root_.OAI.NumberTheory.Transcendence.Arith.Idele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.extend_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.extend_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.ideal_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.map_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_single _root_.OAI.NumberTheory.Transcendence.Arith.Idele.normMap_id _root_.OAI.NumberTheory.Transcendence.Arith.Idele.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_ratEquiv _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.ratEquiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_mapUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subgroup_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subring_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.normMap_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Place.psi_ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.resEmb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.subgroup_inf _root_.OAI.NumberTheory.Transcendence.Arith.Place.subring_inf _root_.OAI.NumberTheory.Transcendence.Arith.apply_archConj _root_.OAI.NumberTheory.Transcendence.Arith.archConjK_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_one _root_.OAI.NumberTheory.Transcendence.Arith.coe_archConjK _root_.OAI.NumberTheory.Transcendence.Arith.coe_conjQ _root_.OAI.NumberTheory.Transcendence.Arith.conjQ_mul_self _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.dim_res _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.res_refl _root_.OAI.NumberTheory.Transcendence.Artin.res_res _root_.OAI.NumberTheory.Transcendence.GKEquiv_apply _root_.OAI.NumberTheory.Transcendence.GK_apply_inclAlg _root_.OAI.NumberTheory.Transcendence.GKrel_self _root_.OAI.NumberTheory.Transcendence.GalLift.coe_pull _root_.OAI.NumberTheory.Transcendence.coe_inclAlg _root_.OAI.NumberTheory.Transcendence.coe_restrictRel _root_.OAI.NumberTheory.Transcendence.galRelEquiv_mk _root_.OAI.NumberTheory.Transcendence.inclAlg_restrictRel _root_.OAI.NumberTheory.Transcendence.ker_restrictRel _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The place of a p-adic embedding

Relates the completion, degree and residue field. Two embeddings have
the same place iff they are related by pre- and post-composition with Galois.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local

open IntermediateField

variable (K L : IntermediateField ℚ ℂ) {p : ℕ} [Fact p.Prime]

section
variable [NumberField K] (ι ι' : qbar →+* Qpbar p)

variable {K L} in
theorem comap_pPlace [NumberField L] (h : K ≤ L) :
    (pPlace L ι).comap (inclusion h).toRingHom = pPlace K ι :=
  PPlace.comap_ofHom _ _

variable {K L} in
theorem comap_finPlace [NumberField L] (h : K ≤ L) :
    (finPlace L ι).comap (inclusion h).toRingHom = finPlace K ι :=
  congrArg Subtype.val (comap_pPlace ι h)

theorem isometry_completionEquiv : Isometry (completionEquiv K ι) :=
  isometry_algHom (completionEquiv K ι).toAlgHom

@[simp]
theorem norm_completionEquiv (x) : ‖completionEquiv K ι x‖ = ‖x‖ :=
  (isometry_completionEquiv K ι).norm_map_of_map_zero (map_zero _) x

theorem finrank_localField : Module.finrank ℚ_[p] (localField K ι) = (finPlace K ι).deg := by
  rw [← (completionEquiv K ι).toLinearEquiv.finrank_eq, PPlace.finrank, val_pPlace]

theorem resCard_eq_absNorm : resCard K ι = (finPlace K ι).asIdeal.absNorm :=
  (card_res_congr (completionEquiv K ι).toRingEquiv (isometry_completionEquiv K ι)).symm.trans
    (pPlace K ι).card_res

theorem resDeg_eq_f : resDeg K ι = (finPlace K ι).f := by
  rw [resDeg, resCard_eq_absNorm, FinPlace.absNorm_eq,
    resPrime_finPlace, Nat.log_pow (Fact.out : p.Prime).one_lt]

theorem finrank_localField_eq : Module.finrank ℚ_[p] (localField K ι) =
    (finPlace K ι).e * resDeg K ι := by
  rw [finrank_localField, resDeg_eq_f]
  rfl

end

/-! ### Invariance of local fields and groups under change of embedding -/

/-! ### Density of algebraic numbers -/

end OAI.NumberTheory.Transcendence.Arith.Local
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_CFT_Spec
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instDiscreteTopologySubtypeMemAddSubgroupPrincipal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instDiscreteTopologySubtypeMemSubgroupRangeUnitsDiag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsAddHaarMeasureCompletionDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsPretransitiveAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.Adele.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_diag _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_single _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onH_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onRel_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.cycChar_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.block_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.block_packs _root_.OAI.NumberTheory.Transcendence.Arith.Idele.classMap_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.count_ideal _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.diag_mem_restricted _root_.OAI.NumberTheory.Transcendence.Arith.Idele.extend_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.extend_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.ideal_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.map_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_single _root_.OAI.NumberTheory.Transcendence.Arith.Idele.normMap_id _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_ratEquiv _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.ratEquiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Above.val_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.base_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_mapUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.deg_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.normMap_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Place.psi_ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.rat_deg _root_.OAI.NumberTheory.Transcendence.Arith.Place.rat_weight _root_.OAI.NumberTheory.Transcendence.Arith.Place.relDeg_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.relDeg_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.resEmb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.weight_smul _root_.OAI.NumberTheory.Transcendence.Arith.comap_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.fin_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.inf_mem_places _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.dim_res _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.res_refl _root_.OAI.NumberTheory.Transcendence.Artin.res_res _root_.OAI.NumberTheory.Transcendence.GKEquiv_apply _root_.OAI.NumberTheory.Transcendence.GK_apply_inclAlg _root_.OAI.NumberTheory.Transcendence.GKrel_self _root_.OAI.NumberTheory.Transcendence.GalLift.coe_pull _root_.OAI.NumberTheory.Transcendence.coe_inclAlg _root_.OAI.NumberTheory.Transcendence.coe_restrictRel _root_.OAI.NumberTheory.Transcendence.galRelEquiv_mk _root_.OAI.NumberTheory.Transcendence.inclAlg_restrictRel _root_.OAI.NumberTheory.Transcendence.ker_restrictRel _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Class field theory: character correspondence

`Match χ ψ` means values of a continuous Galois character χ on arithmetic
Frobenii agree with values of a finite order Hecke character ψ on
uniformizers away from some finite set of primes.

`Reciprocity` is the assembly node that every χ has a match; uniqueness
(both sides); and local compatibility. `Existence` is that every ψ has a
match. We bundle the main interface into class `Full`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT

open Filter NumberField Local Place

variable {K : IntermediateField ℚ ℂ} [NumberField K]

lemma Full.assemblyStep [Reciprocity] [Existence] : Full := {}

namespace Match

variable {χ χ' : GalChar K} {ψ ψ' : Hecke K}

lemma inv (h : Match χ ψ) : Match χ⁻¹ ψ⁻¹ := by
  filter_upwards [h] with p h ι g hg x hx
  simp [h ι g hg x hx]

lemma div (h : Match χ ψ) (h' : Match χ' ψ') : Match (χ / χ') (ψ / ψ') := by
  simpa only [div_eq_mul_inv] using h.mul h'.inv

lemma pow (h : Match χ ψ) (n : ℕ) : Match (χ ^ n) (ψ ^ n) := by
  filter_upwards [h] with p h ι g hg x hx
  simp [h ι g hg x hx]

variable [Reciprocity]

lemma localInfo (h : Match χ ψ) {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) :
    LocalInfo χ ψ ι := (Reciprocity.atField K).fin_loc h ι

variable {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)

lemma unramified_iff (h : Match χ ψ) :
    ψ.Unramified (finPlace K ι) ↔
    ∀ g : localGal K ι, (g : GQp p) ∈ inertia p → χ (resK K ι g) = 1 := by
  have h' := (h.localInfo ι).ramification
  exact (Set.image_subset_iff (t := {1})).symm.trans
    ((h' ▸ Set.image_subset_iff))

end Match

variable [Reciprocity] (χ : GalChar K) (ψ : Hecke K)

lemma GalChar.injective_hecke : Function.Injective (hecke (K := K)) :=
  fun χ _ h => χ.match_hecke.unique_left ((match_iff _ _).mpr h.symm)

end OAI.NumberTheory.Transcendence.Arith.CFT
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Local_Adic
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Box.instNonemptySubtypeMemFinsetW _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Box.instNonemptySubtypeMemFinsetZ _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Schanuel.Cube.boxPointNonempty _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instNonemptySubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arithmetic of normed fields

For an ultrametric normed field, we show that the topology on its valuation ring is adic
(for the ideal generated by any element of norm strictly between 0 and 1). We develop
some Hensel, integrality, DVR and residue APIs.

Open `OAI.NumberTheory.Transcendence.Arith.Local` for scoped instances, e.g. finite-module and
residue algebraicity results; see `Local.Basic`. A reminder about a Mathlib diamond:
when specializing an extension of residue fields `res K → res L` to the self-case,
the quotient `algebraMap` won't be defeq to the identity. Avoid this specialization,
or use `mapRes`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local

open Filter IsLocalRing
open scoped Topology

/-! ### Adic topology -/

variable (p : ℕ) [Fact p.Prime]

/-! ### Integrality -/

/-! ### Residue and rank -/

section Orthogonal

variable {K L : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedField L] [IsUltrametricDist L] [NormedAlgebra K L]
  {ι : Type*} {x : ι → integers L}
  (hx : LinearIndependent (res K) (fun i => residue _ (x i)))

include hx

variable [FiniteDimensional K L]

theorem exists_sum_int_of_res [Fintype ι] (he : Fintype.card ι = Module.finrank K L)
    (y : integers L) :
    ∃ c : ι → integers K, ∑ i, c i • x i = y ∧ ∀ i, ‖c i‖ ≤ ‖y‖ := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (he.symm ▸ Module.finrank_pos)
  obtain ⟨a, ha⟩ : ∃ a : ι → K, ∑ i, a i • (x i : L) = (y : L) := by
    rw [← Submodule.mem_span_range_iff_exists_fun,
      (linearIndependent_of_res hx).span_eq_top_of_card_eq_finrank he]
    trivial
  have hn i : ‖a i‖ ≤ ‖y‖ :=
    (le_norm_sum_of_res hx _ a i (Finset.mem_univ i)).trans (by rw [ha]; exact le_rfl)
  refine ⟨fun i => ⟨a i, (hn i).trans (norm_le_one y)⟩, ?_, hn⟩
  apply Subtype.ext
  change algebraMap (integers L) L _ = _
  rw [map_sum]
  exact ha

omit hx
variable (K L)

theorem finrank_res_le : Module.finrank (res K) (res L) ≤ Module.finrank K L := by
  obtain ⟨x, hx⟩ := exists_lifted_basis K L
  rw [Module.finrank_eq_card_basis (Module.Free.chooseBasis (res K) (res L))]
  exact (linearIndependent_of_res hx).fintype_card_le_finrank

theorem map_maximalIdeal_of_finrank_res_eq
    (he : Module.finrank (res K) (res L) = Module.finrank K L) :
    (maximalIdeal (integers K)).map (algebraMap (integers K) (integers L)) =
      maximalIdeal (integers L) := by
  apply le_antisymm
  · exact map_maximalIdeal_le _
  · obtain ⟨x, hx⟩ := exists_lifted_basis K L
    rw [Module.finrank_eq_card_basis (Module.Free.chooseBasis (res K) (res L))] at he
    intro y hy
    obtain ⟨c, hc, hn⟩ := exists_sum_int_of_res hx he y
    rw [← hc]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (mem_maximalIdeal_iff_norm.mpr
      ((hn i).trans_lt (mem_maximalIdeal_iff_norm.mp hy))))

end Orthogonal

section Residue

variable {K L : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedField L] [IsUltrametricDist L]

open IntermediateField

open Polynomial

/-- Monic polynomials on the integers in an algebraically closed normed field split there. -/
theorem splits_of_monic [IsAlgClosed K] {f : Polynomial (integers K)} (hf : f.Monic) :
    f.Splits := by
  let σ := algebraMap (integers K) K
  refine Splits.of_splits_map_of_injective (i := σ) Subtype.val_injective
    (IsAlgClosed.splits _) (fun x hx => ?_)
  have hx' : IsIntegral (integers K) x :=
    ⟨f, hf, (eval_map _ _).symm.trans ((mem_roots (hf.map σ).ne_zero).mp hx)⟩
  exact ⟨⟨x, valuation_integers.mem_of_integral hx'⟩, rfl⟩

instance instIsAlgClosedRes [IsAlgClosed K] : IsAlgClosed (res K) := by
  refine IsAlgClosed.of_exists_root _ fun f hf hi => ?_
  have hs : f.Splits := by
    obtain ⟨g, rfl, -, hg⟩ := lifts_and_natDegree_eq_and_monic
      (map_surjective _ residue_surjective f) hf
    exact (splits_of_monic hg).map _
  exact hs.exists_eval_eq_zero hi.degree_pos.ne'

theorem exists_lift_of_monic [IsAlgClosed K] {f : Polynomial (integers K)}
    (hf : f.Monic) (x : integers K) (hx : f.eval x ∈ maximalIdeal _) :
    ∃ y, f.eval y = 0 ∧ y - x ∈ maximalIdeal _ := by
  have hr : residue _ x ∈ (f.map (residue _)).roots := by
    rwa [mem_roots (hf.map _).ne_zero, Polynomial.IsRoot, eval_map_apply,
      IsLocalRing.residue_eq_zero_iff]
  rw [(splits_of_monic hf).roots_map_of_ne_zero (hf.map _).ne_zero,
    Multiset.mem_map] at hr
  obtain ⟨y, hy, e⟩ := hr
  exact ⟨y, (mem_roots hf.ne_zero).mp hy,
    (IsLocalRing.residue_eq_zero_iff _).mp (by rw [map_sub, e, sub_self])⟩

instance (priority := 100) instHenselianLocalRingSubtypeMemValuationSubringIntegersOfIsAlgClosed [IsAlgClosed K] : HenselianLocalRing (integers K) where
  is_henselian _ hf x hx _ := exists_lift_of_monic hf x hx

/-! ### Effect of a dense embedding -/

end Residue

/-! ### Discreteness and the unramified norm condition -/

section Discrete

open IsDiscreteValuationRing

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem dvr_of_maximalIdeal {π : integers K}
    (hπ : π ≠ 0) (hm : maximalIdeal (integers K) = Ideal.span {π}) :
    IsDiscreteValuationRing (integers K) := by
  refine ofHasUnitMulPowIrreducibleFactorization
    ⟨π, irreducible_of_span_eq_maximalIdeal _ hπ hm, fun {x} hx => ?_⟩
  have hlt : ‖π‖ < 1 := mem_maximalIdeal_iff_norm.mp (hm.symm ▸ Ideal.mem_span_singleton_self _)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr hx) hlt
  have hf : FiniteMultiplicity π x := by
    refine ⟨n, fun h => ?_⟩
    have hd := dvd_trans (pow_dvd_pow π (Nat.le_succ n)) h
    rw [dvd_iff_norm_le, norm_pow] at hd
    exact hn.not_ge hd
  obtain ⟨c, hc, hnd⟩ := hf.exists_eq_pow_mul_and_not_dvd
  have hu : IsUnit c := by
    rwa [← notMem_maximalIdeal, hm, Ideal.mem_span_singleton]
  exact ⟨_, hu.unit, hc.symm⟩

theorem exists_norm_zpow [IsDiscreteValuationRing (integers K)] {π : integers K}
    (hπ : Irreducible π) {x : K} (hx : x ≠ 0) :
    ∃ n : ℤ, ‖x‖ = ‖π‖ ^ n := by
  obtain ⟨n, u, rfl⟩ := exists_units_eq_smul_zpow_of_irreducible hπ hx
  refine ⟨n, ?_⟩
  change ‖(↑(u : integers K) : K) * (π : K) ^ n‖ = _
  rw [norm_mul, norm_coe_unit, one_mul, norm_zpow]
  rfl

end Discrete

section UnramNorm

variable {p} {K L : Type*} [NormedField K] [NormedField L]

variable [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]

variable (p K) in
theorem p_int_ne_zero : (p : integers K) ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_p_integers]
  have := (Fact.out : p.Prime).pos
  positivity

theorem unramNorm_iff_maximalIdeal :
    UnramNorm p K ↔ maximalIdeal (integers K) = Ideal.span {(p : integers K)} := by
  constructor
  · intro h
    refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem ..).mpr (p_mem_maximalIdeal p K))
    intro x hx
    rw [mem_span_iff_norm_le, norm_p_integers]
    by_cases hx' : (x : K) = 0
    · change ‖(x : K)‖ ≤ _
      rw [hx', norm_zero]
      positivity
    obtain ⟨n, hn : ‖x‖ = _⟩ := h x hx'
    have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    rw [mem_maximalIdeal_iff_norm, hn, ← zpow_zero (p : ℝ), zpow_lt_zpow_iff_right₀ hp] at hx
    rw [hn, ← zpow_neg_one, zpow_le_zpow_iff_right₀ hp]
    omega
  · intro hm x hx
    have := dvr_of_maximalIdeal (p_int_ne_zero p K) hm
    obtain ⟨n, hn⟩ := exists_norm_zpow
      ((IsDiscreteValuationRing.irreducible_iff_uniformizer ..).mpr hm) hx
    exact ⟨-n, by rw [hn, norm_p_integers, zpow_neg, inv_zpow]⟩

theorem UnramNorm.maximalIdeal_eq (h : UnramNorm p K) :
    maximalIdeal (integers K) = Ideal.span {(p : integers K)} :=
  unramNorm_iff_maximalIdeal.mp h

variable (p) in
theorem unramNorm_qp : UnramNorm p ℚ_[p] :=
  unramNorm_iff_maximalIdeal.mpr (PadicInt.maximalIdeal_eq_span_p ..)

theorem unramNorm_of_finrank_res [FiniteDimensional ℚ_[p] K]
    (he : Module.finrank (res ℚ_[p]) (res K) = Module.finrank ℚ_[p] K) :
    UnramNorm p K := by
  rw [unramNorm_iff_maximalIdeal, ← map_maximalIdeal_of_finrank_res_eq _ _ he,
    (unramNorm_qp p).maximalIdeal_eq, Ideal.map_span, Set.image_singleton, map_natCast]

end UnramNorm

/-! ### Root lifting -/

section Hensel

variable {R : Type*} [CommRing R] [IsLocalRing R]

open Polynomial

/-- In a local ring, a simple residue root has at most one lift. -/
lemma eq_of_simple {f : R[X]} {x y : R} (hx : f.eval x = 0) (hy : f.eval y = 0)
    (he : residue _ x = residue _ y) (hu : IsUnit (f.derivative.eval x)) : x = y :=
  eq_of_eval_eq_zero_of_not_isUnit_sub hx hy
    ((IsLocalRing.residue_eq_zero_iff _).mp (by rw [map_sub, he, sub_self])) hu

lemma root_of_unity_ext {n : ℕ} (hn : IsUnit (n : R)) {x y : R}
    (hx : x ^ n = 1) (hy : y ^ n = 1) (he : residue _ x = residue _ y) : x = y := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hu : IsUnit x := IsUnit.of_pow_eq_one hx hn0
  exact eq_of_simple (f := X ^ n - 1) (by simp [hx]) (by simp [hy]) he (by
    simpa [derivative_X_pow] using hn.mul (hu.pow (n - 1)))

end Hensel

section Lift

variable {R : Type*} [CommRing R] [HenselianLocalRing R]

open Polynomial

lemma exists_simple_lift {f : R[X]} (hf : f.Monic) (x : ResidueField R)
    (hx : aeval x f = 0) (hu : aeval x f.derivative ≠ 0) :
    ∃ y : R, f.eval y = 0 ∧ residue _ y = x :=
  ((HenselianLocalRing.TFAE R).out (1-1) (2-1) rfl rfl).mp
    (inferInstance : HenselianLocalRing R) f hf x hx hu

lemma exists_root_of_unity_lift {n : ℕ} (hn : IsUnit (n : R)) (x : ResidueField R)
    (hx : x ^ n = 1) :
    ∃ y : R, y ^ n = 1 ∧ residue _ y = x := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hu : IsUnit x := IsUnit.of_pow_eq_one hx hn0
  have h := exists_simple_lift (R := R) (monic_X_pow_sub_C 1 hn0) x (by simp [hx])
    (by simpa [derivative_X_pow] using
      ((hn.map (residue R)).mul (hu.pow (n - 1))).ne_zero)
  simpa [sub_eq_zero] using h

end Lift

section Padic

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]

variable (K) in
lemma isUnit_natCast (n : ℕ) : IsUnit (n : integers K) ↔ ¬ p ∣ n := by
  have := charP_res p K
  rw [← notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff, map_natCast, CharP.cast_eq_zero_iff _ p]

variable {p}

omit [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] in
lemma norm_one_of_pow_one {x : K} {n : ℕ} (hx : x ^ n = 1) (hn : n ≠ 0) : ‖x‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg x) hn).mp (by rw [← norm_pow, hx, norm_one])

lemma eq_of_pow_eq_one {n : ℕ} (hn : ¬ p ∣ n) {x y : K}
    (hx : x ^ n = 1) (hy : y ^ n = 1) (h : ‖x - y‖ < 1) : x = y := by
  have n0 : n ≠ 0 := by rintro rfl; simp at hn
  let a : integers K := ⟨x, (norm_one_of_pow_one hx n0).le⟩
  let b : integers K := ⟨y, (norm_one_of_pow_one hy n0).le⟩
  have : a = b := root_of_unity_ext ((isUnit_natCast p K n).mpr hn)
    (Subtype.ext hx) (Subtype.ext hy) (residue_eq_iff_norm.mpr h)
  exact congrArg Subtype.val this

variable (p)

lemma exists_pow_eq_one_res [Algebra.IsAlgebraic (res ℚ_[p]) (res K)] {x : res K}
    (hx : x ≠ 0) :
    ∃ n : ℕ, ¬ p ∣ n ∧ x ^ n = 1 := by
  let E := IntermediateField.adjoin (res ℚ_[p]) {x}
  have : FiniteDimensional (res ℚ_[p]) E :=
    IntermediateField.adjoin.finiteDimensional
      (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have : Finite E := Module.finite_of_finite (res ℚ_[p])
  let y : E := ⟨x, IntermediateField.mem_adjoin_simple_self _ x⟩
  have hy : y ≠ 0 := fun h => hx (congrArg Subtype.val h)
  have hp : p ∣ Nat.card E := by
    rw [Module.natCard_eq_pow_finrank (K := res ℚ_[p]), card_res_qp]
    exact dvd_pow_self _ Module.finrank_pos.ne'
  refine ⟨Nat.card E - 1, fun hd => ?_, ?_⟩
  · have := Nat.dvd_sub hp hd
    rw [Nat.sub_sub_self Nat.card_pos] at this
    exact (Fact.out : p.Prime).not_dvd_one this
  · let := Fintype.ofFinite E
    rw [Nat.card_eq_fintype_card]
    exact congrArg Subtype.val (FiniteField.pow_card_sub_one_eq_one y hy)

lemma exists_teich_res [Algebra.IsAlgebraic (res ℚ_[p]) (res K)] [HenselianLocalRing (integers K)]
    {x : res K} (hx : x ≠ 0) :
    ∃ (n : ℕ) (y : integers K), ¬ p ∣ n ∧ y ^ n = 1 ∧ residue _ y = x := by
  obtain ⟨n, hn, he⟩ := exists_pow_eq_one_res p hx
  obtain ⟨y, hy⟩ := exists_root_of_unity_lift ((isUnit_natCast p K n).mpr hn) x he
  exact ⟨n, y, hn, hy⟩

end Padic

end OAI.NumberTheory.Transcendence.Arith.Local
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Local_Frob
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.instFactPrimeQ _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instFunLikeSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instMonoidHomClassSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.coe_toMonoidHom _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.coe_toUnits _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.comp_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.div_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.inv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.ker_toUnits _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.ker_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.mul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onH_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onRel_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.one_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.prod_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.restrict_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.twist_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.cycChar_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.GalChar.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.apply_diag _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.coe_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.div_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.inv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.mul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.one_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.prod_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.twist_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeHom_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_id _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_mul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_one _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_uniformizer _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime_smul _root_.OAI.NumberTheory.Transcendence.Arith.Idele.count_ideal _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_ratEquiv _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.ratEquiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subgroup_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subring_fin _root_.OAI.NumberTheory.Transcendence.Arith.apply_archConj _root_.OAI.NumberTheory.Transcendence.Arith.archConjK_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_one _root_.OAI.NumberTheory.Transcendence.Arith.coe_archConjK _root_.OAI.NumberTheory.Transcendence.Arith.coe_conjQ _root_.OAI.NumberTheory.Transcendence.Arith.conjQ_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.fin_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.dim_res _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.mem_above _root_.OAI.NumberTheory.Transcendence.Artin.res_refl _root_.OAI.NumberTheory.Transcendence.Artin.res_res _root_.OAI.NumberTheory.Transcendence.GKEquiv_apply _root_.OAI.NumberTheory.Transcendence.GK_apply_inclAlg _root_.OAI.NumberTheory.Transcendence.GKrel_self _root_.OAI.NumberTheory.Transcendence.GalLift.coe_pull _root_.OAI.NumberTheory.Transcendence.coe_inclAlg _root_.OAI.NumberTheory.Transcendence.coe_restrictRel _root_.OAI.NumberTheory.Transcendence.galRelEquiv_mk _root_.OAI.NumberTheory.Transcendence.inclAlg_restrictRel _root_.OAI.NumberTheory.Transcendence.ker_restrictRel _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Inertia and Frobenius

We prove existence of geometric Frobenius and the fact that it
generates the decomposition group modulo inertia. The key input
is surjectivity onto the residue Galois group, via lifting roots
of unity and infinite Galois theory; we also compute the index
after passage to the residue Galois group.

See headers `Local.Basic`, `Local.Action` for scoped instances.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local

open IntermediateField IsLocalRing Filter
open scoped Topology


/-! ### Residue action -/

variable (p : ℕ) [Fact p.Prime]

@[fun_prop]
theorem continuous_residueAction : Continuous (residueAction p) :=
  continuous_krull_iff.mpr fun x _ g => eventually_smul_res g x

theorem ker_residueAction : (residueAction p).ker = inertia p := by
  ext g
  rw [MonoidHom.mem_ker, AlgEquiv.ext_iff, mem_inertia]
  rfl

-- Cache to avoid potentially expensive topology instance searches.
scoped instance instT2SpaceResidueGal : T2Space (ResidueGal p) := krullTopology_t2

scoped instance instIsAlgClosureResPadicQpbar : IsAlgClosure (res ℚ_[p]) (res (Qpbar p)) :=
  ⟨inferInstance, inferInstance⟩

scoped instance instIsGaloisResPadicQpbar : IsGalois (res ℚ_[p]) (res (Qpbar p)) := ⟨⟩

variable {p}

theorem residueAction_apply (g : GQp p) (x : res (Qpbar p)) :
    residueAction p g x = g • x := rfl

variable (F : IntermediateField ℚ_[p] (Qpbar p))

theorem mem_residueImage {x : res (Qpbar p)} :
    x ∈ residueImage F ↔ ∃ y, algebraMap (res F) (res (Qpbar p)) y = x :=
  Iff.rfl

theorem residueImage_eq_fixedField :
    residueImage F = fixedField (F.fixingSubgroup.map (residueAction p)) := by
  apply le_antisymm
  · rintro x ⟨y, rfl⟩
    refine (mem_fixedField_iff ..).mpr ?_
    rintro _ ⟨g, hg, rfl⟩
    exact smul_res_algebraMap p g
      (fun z : F => (F.mem_fixingSubgroup_iff g).mp hg z z.prop) y
  · intro x hx
    obtain rfl | h0 := eq_or_ne x 0
    · exact zero_mem _
    obtain ⟨n, y, hn, hy, rfl⟩ := exists_teich_res p h0
    have hF : (y : Qpbar p) ∈ F := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup F, mem_fixedField_iff]
      intro g hg
      suffices g • y = y from congrArg Subtype.val this
      apply root_of_unity_ext ((isUnit_natCast p _ n).mpr hn) _ hy
      · rw [ResidueField.residue_smul]
        exact (mem_fixedField_iff ..).mp hx _ ⟨g, hg, rfl⟩
      · rw [← smul_pow', hy, smul_one]
    let z : integers F := ⟨⟨y, hF⟩, y.prop⟩
    exact (mem_residueImage _).mpr ⟨residue _ z, ResidueField.algebraMap_residue ..⟩

theorem map_fixingSubgroup_residueAction :
    F.fixingSubgroup.map (residueAction p) = (residueImage F).fixingSubgroup := by
  rw [residueImage_eq_fixedField]
  exact (InfiniteGalois.fixingSubgroup_fixedField
    ⟨_, ((InfiniteGalois.fixingSubgroup_isClosed F).isCompact.image (continuous_residueAction p)).isClosed⟩).symm

theorem finrank_residueImage :
    Module.finrank (res ℚ_[p]) (residueImage F) =
      Module.finrank (res ℚ_[p]) (res F) :=
  (residueImageEquiv F).symm.toLinearEquiv.finrank_eq

variable (p) in
@[simp]
theorem residueImage_bot :
    residueImage (⊥ : IntermediateField ℚ_[p] (Qpbar p)) = ⊥ := by
  rw [← IntermediateField.finrank_eq_one_iff, finrank_residueImage]
  exact le_antisymm
    ((finrank_res_le ..).trans (IntermediateField.finrank_eq_one_iff.mpr rfl).le)
    Module.finrank_pos

variable (p) in
theorem residueAction_surjective : Function.Surjective (residueAction p) := by
  intro σ
  obtain ⟨g, -, hg⟩ : σ ∈ (⊤ : Subgroup (GQp p)).map (residueAction p) := by
    rw [← fixingSubgroup_bot, map_fixingSubgroup_residueAction, residueImage_bot, fixingSubgroup_bot]
    trivial
  exact ⟨g, hg⟩

theorem index_fixingSubgroup_sup_inertia :
    (F.fixingSubgroup ⊔ inertia p).index = Module.finrank (res ℚ_[p]) (res F) := by
  rw [← ker_residueAction, ← Subgroup.comap_map_eq,
    Subgroup.index_comap_of_surjective _ (residueAction_surjective p),
    map_fixingSubgroup_residueAction, ← finrank_eq_fixingSubgroup_index, finrank_residueImage]

/-! ### Frobenius existence -/

theorem exists_geoFrob_mem_fixingSubgroup [Finite (res F)] :
    ∃ g ∈ F.fixingSubgroup, IsGeoFrob g (localResCard F) := by
  let := Fintype.ofFinite (res F)
  have : Algebra.IsAlgebraic (res F) (res (Qpbar p)) :=
    Algebra.IsAlgebraic.tower_top (K := res ℚ_[p]) _
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic (res F) (res (Qpbar p))
  obtain ⟨g, hg, hφ⟩ : φ.symm.restrictScalars (res ℚ_[p]) ∈
      F.fixingSubgroup.map (residueAction p) := by
    rw [map_fixingSubgroup_residueAction, IntermediateField.mem_fixingSubgroup_iff]
    rintro _ ⟨y, rfl⟩
    exact φ.symm.commutes y
  refine ⟨g, hg, isGeoFrob_iff_res.mpr fun x => ?_⟩
  rw [← residueAction_apply, hφ, localResCard, Nat.card_eq_fintype_card]
  exact φ.apply_symm_apply x

variable (K : IntermediateField ℚ ℂ) (ι : qbar →+* Qpbar p)

theorem exists_geoFrobAt [NumberField K] : ∃ g, IsGeoFrobAt K ι g := by
  simpa only [IsGeoFrobAt, resCard, fixingSubgroup_localField] using exists_geoFrob_mem_fixingSubgroup (localField K ι)

theorem exists_geoFrobK [NumberField K] : ∃ σ, IsGeoFrobK K ι σ :=
  let ⟨g, hg⟩ := exists_geoFrobAt K ι
  ⟨resK K ι ⟨g, hg.1⟩, g, hg, rfl⟩

/-! ### Frobenius generation -/

open Polynomial in
theorem pow_card_eq_iff {k L : Type*} [Field k] [Field L] [Finite k]
    (f : k →+* L) (x : L) : x ^ Nat.card k = x ↔ ∃ y, f y = x := by
  constructor
  · intro h
    exact splits_X_pow_nat_card_sub_X.mem_range_of_isRoot
      (FiniteField.X_pow_card_sub_X_ne_zero _ Finite.one_lt_card)
      (i := f) (by simp [IsRoot, h])
  · rintro ⟨y, rfl⟩
    let := Fintype.ofFinite k
    rw [← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]

theorem pow_card_eq_iff_mem_residueImage [Finite (res F)] (x : res (Qpbar p)) :
    x ^ localResCard F = x ↔ x ∈ residueImage F :=
  pow_card_eq_iff (algebraMap (res F) (res (Qpbar p))) x

variable {K ι}

/-- Frobenius together with inertia topologically generates the
local Galois group: a closed subgroup containing both also contains
that group. -/
theorem fixingSubgroup_le_of_geoFrob [Finite (res F)]
    (H : Subgroup (GQp p)) (hH : IsClosed (H : Set (GQp p)))
    (hi : inertia p ⊓ F.fixingSubgroup ≤ H) {g : GQp p}
    (hg : IsGeoFrob g (localResCard F)) (hF : g ∈ F.fixingSubgroup) (h : g ∈ H) :
    F.fixingSubgroup ≤ H := by
  let J := (H ⊓ F.fixingSubgroup).map (residueAction p)
  have hJ : IsClosed (J : Set (ResidueGal p)) :=
    ((hH.inter (InfiniteGalois.fixingSubgroup_isClosed F)).isCompact.image
      (continuous_residueAction p)).isClosed
  have le : fixedField J ≤ residueImage F := by
    intro x hx
    have hx' : g • x = x :=
      (mem_fixedField_iff ..).mp hx _ ⟨g, ⟨h, hF⟩, rfl⟩
    apply (pow_card_eq_iff_mem_residueImage F _).mp
    simpa only [hx'] using hg.res_eq x
  have le' : F.fixingSubgroup.map (residueAction p) ≤ J := by
    rw [map_fixingSubgroup_residueAction]
    exact (fixingSubgroup_antitone le).trans
      (InfiniteGalois.fixingSubgroup_fixedField ⟨_, hJ⟩).le
  intro x hx
  obtain ⟨y, ⟨hy, hyF⟩, he⟩ := le' (Subgroup.mem_map_of_mem _ hx)
  rw [← mul_inv_cancel_left y x]
  refine H.mul_mem hy (hi ⟨?_, F.fixingSubgroup.mul_mem (F.fixingSubgroup.inv_mem hyF) hx⟩)
  change y⁻¹ * x ∈ inertia p
  rw [← ker_residueAction, MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]

theorem IsGeoFrobAt.localGal_le [NumberField K] {g : GQp p}
    (hg : IsGeoFrobAt K ι g)
    (H : Subgroup (GQp p)) (hH : IsClosed (H : Set (GQp p)))
    (hi : localInertia K ι ≤ H) (h : g ∈ H) :
    localGal K ι ≤ H := by
  rw [← fixingSubgroup_localField]
  exact fixingSubgroup_le_of_geoFrob _ H hH (by rwa [fixingSubgroup_localField]) hg.2
    (by rw [fixingSubgroup_localField]; exact hg.1) h

theorem IsGeoFrobAt.factor [NumberField K] {g x : GQp p}
    (hg : IsGeoFrobAt K ι g) (hx : x ∈ localGal K ι) :
    ∃ y ∈ closure (Set.range fun n : ℕ => g ^ n),
      ∃ i ∈ localInertia K ι, y * i = x := by
  let Z := (Subgroup.zpowers g).topologicalClosure
  let ρ := residueAction p
  have hZ : IsClosed (Z : Set (GQp p)) := Subgroup.isClosed_topologicalClosure _
  have le : localGal K ι ≤ (Z.map ρ).comap ρ := by
    refine hg.localGal_le _ ?_ ?_ ?_
    · exact (hZ.isCompact.image (continuous_residueAction p)).isClosed.preimage
        (continuous_residueAction p)
    · rw [Subgroup.comap_map_eq]
      simp only [ρ, ker_residueAction]
      exact inf_le_left.trans le_sup_right
    · rw [Subgroup.comap_map_eq]
      exact (show Z ≤ Z ⊔ ρ.ker from le_sup_left)
        ((Subgroup.le_topologicalClosure _) (Subgroup.mem_zpowers g))
  obtain ⟨y, hy, he⟩ := le hx
  have leZ : Z ≤ localGal K ι := Subgroup.topologicalClosure_minimal _
    (Subgroup.zpowers_le.mpr hg.1) (isClosed_localGal K ι)
  refine ⟨y, ?_, y⁻¹ * x, (mem_localInertia K ι).mpr ⟨?_, mul_mem (inv_mem (leZ hy)) hx⟩, by simp⟩
  · rw [← closure_range_zpow_eq_pow, ← Subgroup.coe_zpowers, ← Subgroup.topologicalClosure_coe]
    exact hy
  · rw [← ker_residueAction, MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]

theorem IsGeoFrobAt.mem_closure [NumberField K] {g x : GQp p}
    (hg : IsGeoFrobAt K ι g) (hx : x ∈ localGal K ι) :
    x ∈ closure {h | ∃ n : ℕ, ∃ i ∈ localInertia K ι, g ^ n * i = h} := by
  obtain ⟨_, hy, i, hi, rfl⟩ := hg.factor hx
  refine Set.MapsTo.closure (f := (· * i)) ?_ (by fun_prop) hy
  rintro _ ⟨n, rfl⟩; exact ⟨n, i, hi, rfl⟩

theorem dense_localGal {g : localGal K ι} [NumberField K]
    (hg : IsGeoFrob (g : GQp p) (resCard K ι)) :
    Dense {h : localGal K ι | ∃ n : ℕ, ∃ i : localGal K ι, (i : GQp p) ∈ inertia p ∧ g ^ n * i = h} := by
  intro x
  rw [closure_subtype]
  have hg' : IsGeoFrobAt K ι g := ⟨g.prop, hg⟩
  refine closure_mono ?_ (hg'.mem_closure x.prop)
  rintro _ ⟨n, i, hi, rfl⟩
  exact ⟨_, ⟨n, ⟨i, hi.2⟩, hi.1, rfl⟩, rfl⟩

theorem IsGeoFrobK.range_le [NumberField K] {σ : GK K}
    (hσ : IsGeoFrobK K ι σ)
    (H : Subgroup (GK K)) (hH : IsClosed (H : Set (GK K)))
    (hi : ∀ i : localGal K ι, (i : GQp p) ∈ inertia p → resK K ι i ∈ H) (h : σ ∈ H) :
    (resK K ι).range ≤ H := by
  obtain ⟨g, hg, rfl⟩ := (isGeoFrobK_iff ..).mp hσ
  rintro _ ⟨x, rfl⟩
  refine closure_minimal ?_ (hH.preimage (continuous_resK K ι)) (dense_localGal hg x)
  rintro _ ⟨n, i, hi', rfl⟩
  change resK K ι (_ * _) ∈ H
  rw [map_mul, map_pow]
  exact H.mul_mem (H.pow_mem h _) (hi i hi')

/-! ### Changing Frobenius at a fixed place -/

theorem IsGeoFrobK.iff {σ τ : GK K} (hσ : IsGeoFrobK K ι σ) :
    IsGeoFrobK K ι τ ↔
      ∃ i : localGal K ι, (i : GQp p) ∈ inertia p ∧ σ * resK K ι i = τ := by
  obtain ⟨g, hg, rfl⟩ := (isGeoFrobK_iff ..).mp hσ
  rw [isGeoFrobK_iff]
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact ⟨g⁻¹ * h, hg.inv_mul_mem_inertia hh, by rw [← map_mul, mul_inv_cancel_left]⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨g * i, hg.mul_inertia hi, map_mul ..⟩

variable {ι' : qbar →+* Qpbar p}

/-! ### Base change -/

theorem IsGeoFrob.dvd [Finite (res F)] {n : ℕ} {g : GQp p}
    (hg : IsGeoFrob g (p ^ n)) (h : g ∈ F.fixingSubgroup) :
    Module.finrank (res ℚ_[p]) (res F) ∣ n := by
  let := Fintype.ofFinite (res ℚ_[p])
  rw [← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic,
    orderOf_dvd_iff_pow_eq_one]
  refine AlgEquiv.ext fun x => ?_
  rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
    ← Nat.card_eq_fintype_card, card_res_qp]
  apply (algebraMap (res F) (res (Qpbar p))).injective
  rw [map_pow]
  have hx := smul_res_algebraMap p g
    (fun z : F => (F.mem_fixingSubgroup_iff g).mp h z z.prop) x
  simpa only [AlgEquiv.one_apply, hx] using hg.res_eq (algebraMap (res F) (res (Qpbar p)) x)

section BaseChange

variable {L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
  {g : GQp p} {σ : GK K}

theorem IsGeoFrob.resDeg_dvd {n : ℕ} (hg : IsGeoFrob g (p ^ n))
    (h : g ∈ localGal K ι) :
    resDeg K ι ∣ n := by
  rw [resDeg_eq_finrank]; exact hg.dvd _ (by simpa)

theorem IsGeoFrobAt.resDeg_eq (hg : IsGeoFrobAt K ι g)
    (h : K ≤ L) (hL : g ∈ localGal L ι) :
    resDeg L ι = resDeg K ι :=
  Nat.dvd_antisymm
    (IsGeoFrob.resDeg_dvd (by rw [← resCard_eq_pow]; exact hg.2) hL)
    (resDeg_dvd ι h)

theorem IsGeoFrobAt.baseChange (hg : IsGeoFrobAt K ι g)
    (h : K ≤ L) (hL : g ∈ localGal L ι) :
    IsGeoFrobAt L ι g :=
  ⟨hL, by rw [resCard_eq_pow, hg.resDeg_eq h hL, ← resCard_eq_pow]; exact hg.2⟩

theorem IsGeoFrobK.resDeg_eq (hσ : IsGeoFrobK K ι σ)
    (h : K ≤ L) (hL : (σ : GQ) ∈ GK L) :
    resDeg L ι = resDeg K ι := by
  obtain ⟨g, hg, he⟩ := hσ
  exact hg.resDeg_eq h (by rw [mem_localGal, he]; exact hL)

theorem IsGeoFrobK.baseChange (hσ : IsGeoFrobK K ι σ)
    (h : K ≤ L) (hL : (σ : GQ) ∈ GK L) :
    IsGeoFrobK L ι ⟨σ, hL⟩ := by
  obtain ⟨g, hg, he⟩ := hσ
  exact ⟨g, hg.baseChange h (by rw [mem_localGal, he]; exact hL), he⟩

end BaseChange

/-! ### Inertia index -/

theorem relIndex_sup {G : Type*} [Group G] (H N : Subgroup G) [N.Normal] :
    H.relIndex N = H.relIndex (H ⊔ N) := by
  rw [sup_comm]
  let f := Subgroup.quotientSubgroupOfEmbeddingOfLE H (show N ≤ N ⊔ H from le_sup_left)
  refine Nat.card_eq_of_bijective f ⟨f.injective, ?_⟩
  rintro ⟨⟨x, hx⟩⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hx
  refine ⟨QuotientGroup.mk (⟨y, hy⟩ : N), ?_⟩
  apply QuotientGroup.eq.mpr
  change y⁻¹ * (y * z) ∈ H
  simpa using hz

theorem relIndex_inertia_mul_finrank :
    F.fixingSubgroup.relIndex (inertia p) * Module.finrank (res ℚ_[p]) (res F) =
      Module.finrank ℚ_[p] F := by
  rw [relIndex_sup, ← index_fixingSubgroup_sup_inertia,
    Subgroup.relIndex_mul_index le_sup_left, finrank_eq_fixingSubgroup_index]

section
variable (K) [NumberField K] (ι)

theorem relIndex_localGal_inertia :
    (localGal K ι).relIndex (inertia p) = (finPlace K ι).e := by
  refine Nat.eq_of_mul_eq_mul_right (resDeg_pos K ι) ?_
  rw [← finrank_localField_eq, ← fixingSubgroup_localField,
    resDeg_eq_finrank, relIndex_inertia_mul_finrank]

theorem inertia_le_localGal_iff :
    inertia p ≤ localGal K ι ↔ (finPlace K ι).e = 1 := by
  rw [← relIndex_localGal_inertia, Subgroup.relIndex_eq_one]

end

/-! ### Good primes -/

open NumberField

variable (p K) [NumberField K]

theorem not_dvd_discr_iff :
    ¬(p : ℤ) ∣ discr K ↔ ∀ ι : qbar →+* Qpbar p, inertia p ≤ localGal K ι := by
  have hp := (Fact.out : p.Prime)
  rw [not_dvd_discr_iff_isUnramifiedIn K (𝓞 K) (Nat.prime_iff_prime_int.mp hp),
    Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
  simp only [inertia_le_localGal_iff]
  constructor
  · intro h ι
    apply h
    exact ⟨by rw [FinPlace.under_int, resPrime_finPlace]⟩
  · intro h P hP hlo
    have pne : Ideal.span {(p : ℤ)} ≠ ⊥ := by
      simp [hp.ne_zero]
    let v : FinPlace K := ⟨P, hP, Ideal.ne_bot_of_liesOver_of_ne_bot pne P⟩
    have hv : v.resPrime.val = p := by
      change Ideal.absNorm (P.under ℤ) = p
      rw [← hlo.over, Ideal.absNorm_span_natCast]
      simp
    obtain ⟨ι, hi⟩ := pPlace_surjective K p ⟨v, hv⟩
    have he : finPlace K ι = v := congrArg Subtype.val hi
    change v.e = 1
    rw [← he, h]

theorem eventually_inertia_le :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ ι : qbar →+* Qpbar p, inertia p ≤ localGal K ι := by
  rw [eventually_cofinite]
  have h := (Set.finite_Iic (discr K).natAbs).preimage
    (f := fun p : Nat.Primes => p.val) (Subtype.val_injective.injOn)
  refine h.subset fun p hp => Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero _)) ?_
  rw [← Int.natCast_dvd]
  exact not_not.mp (mt (not_dvd_discr_iff p K).mp hp)

end OAI.NumberTheory.Transcendence.Arith.Local
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_CFT_FrobMatch
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.instFactPrimeQ _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instDiscreteTopologySubtypeMemAddSubgroupPrincipal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instDiscreteTopologySubtypeMemSubgroupRangeUnitsDiag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsAddHaarMeasureCompletionDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsPretransitiveAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.Adele.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_diag _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_single _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onH_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onRel_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.cycChar_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.classMap_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.count_ideal _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.ideal_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.map_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_single _root_.OAI.NumberTheory.Transcendence.Arith.Idele.normMap_id _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_ratEquiv _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.ratEquiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Above.val_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.base_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_mapUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.deg_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.normMap_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Place.psi_ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.rat_deg _root_.OAI.NumberTheory.Transcendence.Arith.Place.rat_weight _root_.OAI.NumberTheory.Transcendence.Arith.Place.relDeg_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.relDeg_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.resEmb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.weight_smul _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.dim_res _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.res_refl _root_.OAI.NumberTheory.Transcendence.Artin.res_res _root_.OAI.NumberTheory.Transcendence.GKEquiv_apply _root_.OAI.NumberTheory.Transcendence.GK_apply_inclAlg _root_.OAI.NumberTheory.Transcendence.GKrel_self _root_.OAI.NumberTheory.Transcendence.GalLift.coe_pull _root_.OAI.NumberTheory.Transcendence.coe_inclAlg _root_.OAI.NumberTheory.Transcendence.coe_restrictRel _root_.OAI.NumberTheory.Transcendence.galRelEquiv_mk _root_.OAI.NumberTheory.Transcendence.inclAlg_restrictRel _root_.OAI.NumberTheory.Transcendence.ker_restrictRel _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Matching at one unramified prime
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT

open Filter NumberField Local Place

variable {K : IntermediateField ℚ ℂ} [NumberField K]

variable {χ : GalChar K} {ψ : Hecke K} {p : ℕ} [Fact p.Prime]
  {ι : qbar →+* Qpbar p}

lemma match_iff_frobMatch : Match χ ψ ↔
    ∀ᶠ p : Nat.Primes in cofinite, ∀ ι : qbar →+* Qpbar p, FrobMatch χ ψ ι := Iff.rfl

lemma exists_inverse_frob (K : IntermediateField ℚ ℂ) [NumberField K]
    (ι : qbar →+* Qpbar p) :
    ∃ g : GK K, IsGeoFrobK K ι g⁻¹ := by
  obtain ⟨g,h⟩ := exists_geoFrobK K ι
  exact ⟨g⁻¹, by rwa [inv_inv]⟩

namespace FrobMatch

variable (h : FrobMatch χ ψ ι)
include h

lemma unramified : ψ.Unramified (finPlace K ι) := by
  rw [Hecke.unramified_iff]
  intro x hx
  obtain ⟨g,hg⟩ := exists_inverse_frob K ι
  have ha := h g hg _ (finPlace K ι).ord_uniformizer
  have hb := h g hg ((finPlace K ι).uniformizer * x) (by rw [FinPlace.ord_mul]; simp [hx])
  rw [map_mul, ← ha] at hb
  exact (mul_eq_left₀ (χ.ne_zero _)).mp hb.symm

lemma at_frob {g : localGal K ι} (hg : IsGeoFrob (g : GQp p) (resCard K ι)) :
    χ (resK K ι g) = (ψ.euler (finPlace K ι))⁻¹ := by
  rw [← inv_inj, inv_inv, ← map_inv, h.unramified.euler_eq]
  apply h _ _ _ (finPlace K ι).ord_uniformizer
  rw [inv_inv, isGeoFrobK_iff]
  exact ⟨_,hg,rfl⟩

lemma inertia_trivial {g : localGal K ι} (hg : (g : GQp p) ∈ inertia p) :
    χ (resK K ι g) = 1 := by
  obtain ⟨f,hf,hf'⟩ := exists_geoFrobAt K ι
  let s : localGal K ι := ⟨f,hf⟩
  have hh := h.at_frob (g := s * g) (hf'.mul_inertia hg)
  rw [map_mul, map_mul, ← h.at_frob (g := s) hf'] at hh
  exact (mul_eq_left₀ (χ.ne_zero _)).mp hh

lemma at_frob_pow {n : ℕ} {g : localGal K ι}
    (hg : IsGeoFrob (g : GQp p) (resCard K ι ^ n)) :
    χ (resK K ι g) = (ψ.euler (finPlace K ι))⁻¹ ^ n := by
  obtain ⟨f,hf,hf'⟩ := exists_geoFrobAt K ι
  let s : localGal K ι := ⟨f,hf⟩
  have he := h.inertia_trivial (g := (s ^ n)⁻¹ * g)
    ((hf'.pow n).inv_mul_mem_inertia hg)
  calc
    _ = χ (resK K ι (s ^ n * ((s ^ n)⁻¹ * g))) := by simp
    _ = _ := by rw [map_mul, map_mul, he, mul_one, map_pow, map_pow, h.at_frob (g := s) hf']

lemma at_frob_pow' {n : ℕ} {g : localGal K ι}
    (hg : IsGeoFrob (g : GQp p) (resCard K ι ^ n))
    {x} (hx : (finPlace K ι).ord x = n) :
    χ (resK K ι g)⁻¹ = ψ.component (fin (finPlace K ι)) x := by
  rw [h.unramified.component_eq, hx, map_inv, h.at_frob_pow hg, inv_pow, inv_inv, zpow_natCast]

end FrobMatch

lemma eventually_finPlace {P : FinPlace K → Prop} :
    (∀ᶠ v in cofinite, P v) ↔
      ∀ᶠ p : Nat.Primes in cofinite, ∀ ι : qbar →+* Qpbar p, P (finPlace K ι) := by
  constructor
  · intro h
    apply ((eventually_cofinite.mp h).image FinPlace.resPrime).subset
    intro p hp
    obtain ⟨ι, hi⟩ := not_forall.mp hp
    exact ⟨_, hi, Subtype.ext (resPrime_finPlace K ι)⟩
  · intro h
    have : Tendsto (fun v : FinPlace K => v.resPrime) cofinite cofinite :=
      fun _ hs => Set.Finite.preimage' hs fun p _ =>
        (FinPlace.finite_resPrime K p.val).subset fun _ he => congrArg Subtype.val he
    filter_upwards [this.eventually h] with v hv
    obtain ⟨ι, hi⟩ := exists_finPlace K v
    exact hi ▸ hv ι

lemma Match.eq_right (h : Match χ ψ) {ψ' : Hecke K} (h' : Match χ ψ') : ψ = ψ' := by
  apply Hecke.ext_uniformizer
  rw [eventually_finPlace]
  filter_upwards [h, h'] with p h h' ι
  obtain ⟨g,hg⟩ := exists_inverse_frob K ι
  refine ⟨_, (finPlace K ι).ord_uniformizer, ?_⟩
  exact (h ι g hg _ (finPlace K ι).ord_uniformizer).symm.trans
    (h' ι g hg _ (finPlace K ι).ord_uniformizer)

end OAI.NumberTheory.Transcendence.Arith.CFT
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Place_LocalGlobal
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instDiscreteTopologySubtypeMemAddSubgroupPrincipal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instSecondCountableTopology _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instDiscreteTopologySubtypeMemSubgroupRangeUnitsDiag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instSecondCountableTopology _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsAddHaarMeasureCompletionDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instSecondCountableTopologyUnitsCompletion _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local-global decompositions and stabilizers -/

section
noncomputable section

open NumberField Function
open scoped Classical TensorProduct

namespace OAI.NumberTheory.Transcendence.Arith.Place

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    {v : Place K}

variable [Algebra K L]

section
attribute [local instance] Above.algebra Above.finite

variable [IsGalois K L]

lemma exists_smul {y z : Place L}
    (h : y.comap (algebraMap K L) = z.comap (algebraMap K L)) :
    ∃ g : Gal(L/K), g • y = z := by
  let v := z.comap (algebraMap K L)
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq Gal(L/K)
    (⟨y,h⟩ : Above (algebraMap K L) v) ⟨z,rfl⟩
  exact ⟨g, congrArg Subtype.val hg⟩

lemma range_normMap_eq {y z : Place L}
    (hy : y.comap (algebraMap K L) = v) (hz : z.comap (algebraMap K L) = v) :
    (normMap hy).range = (normMap hz).range := by
  suffices ∀ (u w : Place L) (hu : u.comap (algebraMap K L) = v)
      (hw : w.comap (algebraMap K L) = v), (normMap hu).range ≤ (normMap hw).range from
    le_antisymm (this ..) (this ..)
  intro u w hu hw
  obtain ⟨g,rfl⟩ := exists_smul (hu.trans hw.symm)
  rintro _ ⟨x,rfl⟩
  exact ⟨_, normMap_gal g hu hw (comap_smul_self ..) x⟩

end

open MulAction

end OAI.NumberTheory.Transcendence.Arith.Place

namespace OAI.NumberTheory.Transcendence.Arith.FinPlace
open Place

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L]

lemma exists_smul {y z : FinPlace L}
    (h : y.comap (algebraMap K L) = z.comap (algebraMap K L)) :
    ∃ g : Gal(L/K), g • y = z := by
  have hp : (fin y).comap _ = (fin z).comap _ := «over» h
  obtain ⟨g,hg⟩ := Place.exists_smul hp
  exact ⟨g, Place.fin.inj hg⟩

end OAI.NumberTheory.Transcendence.Arith.FinPlace
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Place_BaseField
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instDiscreteTopologySubtypeMemAddSubgroupPrincipal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instSecondCountableTopology _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instDiscreteTopologySubtypeMemSubgroupRangeUnitsDiag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instSecondCountableTopology _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsAddHaarMeasureCompletionDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instSecondCountableTopologyUnitsCompletion _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.Adele.algebraMap_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_diag _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_single _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Adele.smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.apply_diag _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.coe_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_div _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_mul _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_pow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_zpow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.orderOf_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.block_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.block_packs _root_.OAI.NumberTheory.Transcendence.Arith.Idele.classMap_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.count_ideal _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.diag_apply_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.diag_mem_restricted _root_.OAI.NumberTheory.Transcendence.Arith.Idele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.extend_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.extend_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.ideal_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.map_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_single _root_.OAI.NumberTheory.Transcendence.Arith.Idele.normMap_id _root_.OAI.NumberTheory.Transcendence.Arith.Idele.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.norm_completionEquiv _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subgroup_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subring_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Place.psi_ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.subgroup_inf _root_.OAI.NumberTheory.Transcendence.Arith.Place.subring_inf _root_.OAI.NumberTheory.Transcendence.Arith.comap_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.fin_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.inf_mem_places
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local norms and traces to ℝ, ℚ_p; signs -/

section
noncomputable section

open NumberField Function
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

namespace Place.Infinity

variable {v : InfinitePlace K} {w : InfinitePlace L} {i : K →+* L}

lemma map_tower (h : (inf w).comap i = inf v) :
    letI := mapAlgebra i h
    IsScalarTower ℝ (inf v).Completion (inf w).Completion :=
  letI := mapAlgebra i h
  IsScalarTower.of_algebraMap_eq (fun x => (map_commutes_real i h x).symm)

variable (v)

lemma exists_pow (x : (inf v).Completionˣ) (hx : sign v x = 1) {n : ℕ} (hn : n ≠ 0) :
    ∃ y, y ^ n = x := by
  obtain ⟨f, _, h0, h1, hadd⟩ := exists_path v x ((sign_eq_one_iff ..).mp hx)
  have hp (a : ℝ) (k : ℕ) : f a ^ k = f (k * a) := by
    induction k with
    | zero => simp [h0]
    | succ k ih => rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, hadd]
  exact ⟨f (n : ℝ)⁻¹, by rw [hp, mul_inv_cancel₀ (by exact_mod_cast hn), h1]⟩

lemma sign_square_iff (x : (inf v).Completionˣ) :
    sign v x = 1 ↔ ∃ y, y ^ 2 = x :=
  ⟨fun hx => exists_pow v x hx (by decide), by rintro ⟨y,rfl⟩; exact sign_sq ..⟩

variable {v}

lemma sign_real (hv : v.IsReal) (x : (inf v).Completionˣ) :
    sign v x = 1 ↔ 0 < equivReal hv x.val := by rw [sign_eq_one, norm_isReal hv]

lemma sign_surjective (hv : v.IsReal) : Surjective (sign v) := by
  intro u
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨1,map_one _⟩
  · exact ⟨-1, sign_neg_one hv⟩

lemma sign_normMap (h : (inf w).comap i = inf v) (x : (inf w).Completionˣ) :
    sign v (normMap h x) = sign w x := by
  let := mapAlgebra i h
  have := map_tower h
  have he : Algebra.norm ℝ (normMap h x).val = Algebra.norm ℝ x.val :=
    Algebra.norm_norm (S := (inf v).Completion)
  simp [sign, he]

lemma ker_sign_le_range (h : (inf w).comap i = inf v) :
    (sign v).ker ≤ (normMap h).range := by
  intro x hx
  obtain ⟨y, rfl⟩ := exists_pow v x hx ((inf w).relDeg_pos i).ne'
  exact ⟨_, normMap_mapUnits h y⟩

lemma range_normMap_complex (h : (inf w).comap i = inf v) (hw : w.IsComplex) :
    (normMap h).range = (sign v).ker := by
  refine le_antisymm ?_ (ker_sign_le_range h)
  rintro _ ⟨x,rfl⟩
  exact (sign_normMap h x).trans (sign_complex hw x)

omit [NumberField K] [NumberField L] in
lemma relDeg_inf (h : (inf w).comap i = inf v) :
    (inf w).relDeg i = if v.IsReal ∧ w.IsComplex then 2 else 1 := by
  rw [relDeg, h, deg_inf, deg_inf, InfinitePlace.mult, InfinitePlace.mult]
  by_cases hw : w.IsReal
  · have hv : v.IsReal := Place.inf.inj h ▸ hw.comap i
    simp [hw,hv,← InfinitePlace.not_isReal_iff_isComplex]
  · by_cases hv : v.IsReal <;> simp [hw,hv,← InfinitePlace.not_isReal_iff_isComplex]

lemma mem_range_normMap (h : (inf w).comap i = inf v) (x : (inf v).Completionˣ) :
    x ∈ (normMap h).range ↔ (w.IsComplex → sign v x = 1) := by
  by_cases hw : w.IsComplex
  · rw [range_normMap_complex h hw, imp_iff_right hw]; rfl
  · simp only [hw, false_implies, iff_true]
    exact ⟨mapUnits h x, by rw [normMap_mapUnits, relDeg_inf h, ite_eq_right (by simp [hw]), pow_one]⟩

lemma index_ker_sign (v : InfinitePlace K) :
    (sign v).ker.index = if v.IsReal then 2 else 1 := by
  split
  · rename_i hv
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr (sign_surjective hv), Subgroup.card_top]
    simp
  · rename_i hv
    rw [show (sign v).ker = ⊤ from top_unique (fun x _ =>
      sign_complex (InfinitePlace.not_isReal_iff_isComplex.mp hv) x), Subgroup.index_top]

lemma index_range_normMap (h : (inf w).comap i = inf v) :
    (normMap h).range.index = (inf w).relDeg i := by
  rw [relDeg_inf h]
  by_cases hw : w.IsComplex
  · simp [hw, range_normMap_complex h hw, index_ker_sign]
  · have htop : (normMap h).range = ⊤ :=
      top_unique fun x _ => (mem_range_normMap h x).mpr (fun hc => (hw hc).elim)
    simp [htop, hw]

lemma isOpen_range_normMap (h : (inf w).comap i = inf v) :
    IsOpen ((normMap h).range : Set (inf v).Completionˣ) :=
  Subgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset
    ((isOpen_ker_sign v).mem_nhds (sign v).ker.one_mem)
    (ker_sign_le_range h))

end Place.Infinity

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_CFT_HeckeFinite
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCompactSpaceSubtypeGQpMemSubgroupLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteDimensionalPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteIndexGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsGaloisPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalInertia _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsAddHaarMeasureCompletionDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Adele.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_diag _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_single _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onH_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onRel_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.cycChar_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeHom_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_single _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixedField_localGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixingSubgroup_localField _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.mem_localInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.norm_completionEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Place.psi_ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.apply_archConj _root_.OAI.NumberTheory.Transcendence.Arith.archConjK_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_one _root_.OAI.NumberTheory.Transcendence.Arith.coe_archConjK _root_.OAI.NumberTheory.Transcendence.Arith.coe_conjQ _root_.OAI.NumberTheory.Transcendence.Arith.conjQ_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.dim_res _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.mem_above _root_.OAI.NumberTheory.Transcendence.Artin.res_refl _root_.OAI.NumberTheory.Transcendence.Artin.res_res _root_.OAI.NumberTheory.Transcendence.GKEquiv_apply _root_.OAI.NumberTheory.Transcendence.GK_apply_inclAlg _root_.OAI.NumberTheory.Transcendence.GKrel_self _root_.OAI.NumberTheory.Transcendence.GalLift.coe_pull _root_.OAI.NumberTheory.Transcendence.coe_inclAlg _root_.OAI.NumberTheory.Transcendence.coe_restrictRel _root_.OAI.NumberTheory.Transcendence.galRelEquiv_mk _root_.OAI.NumberTheory.Transcendence.inclAlg_restrictRel _root_.OAI.NumberTheory.Transcendence.ker_restrictRel _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite order and archimedean components
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT.Hecke

open Place NumberField

variable {K : Type*} [Field K] [NumberField K] (ψ : Hecke K)

lemma finiteIndex_ker : ψ.ker.FiniteIndex :=
  Idele.finiteIndex ψ.isOpen_ker ψ.le_ker_diag

lemma orderOf_eq : orderOf ψ = ψ.ker.index :=
  (orderOf_toChar ψ).symm.trans (ψ.toChar.orderOf_eq ψ.finiteIndex_ker)

lemma orderOf_pos : 0 < orderOf ψ := by
  rw [orderOf_eq]
  exact Nat.pos_of_ne_zero ψ.finiteIndex_ker.index_ne_zero

lemma apply_pow_orderOf (x : Idele K) : ψ x ^ orderOf ψ = 1 := by
  rw [← pow_apply, pow_orderOf_eq_one, one_apply]

lemma norm_map_apply {k : Type*} [NormedField k] (i : qbar →+* k) (x : Idele K) :
    ‖i (ψ x)‖ = 1 := by
  apply pow_left_inj₀ (norm_nonneg _) zero_le_one ψ.orderOf_pos.ne' |>.mp
  rw [← norm_pow, ← map_pow, apply_pow_orderOf, map_one, norm_one, one_pow]

lemma norm_apply (x : Idele K) : ‖ψ x‖ = 1 :=
  ψ.norm_map_apply (RingHom.id _) x

@[simp] lemma norm_coe_apply (x : Idele K) : ‖(ψ x : ℂ)‖ = 1 :=
  ψ.norm_apply x

lemma norm_component (v : Place K) (x) : ‖ψ.component v x‖ = 1 :=
  ψ.norm_apply _

@[simp] lemma norm_coe_component (v : Place K) (x) : ‖(ψ.component v x : ℂ)‖ = 1 :=
  ψ.norm_component v x

lemma norm_euler_le (v : FinPlace K) : ‖ψ.euler v‖ ≤ 1 := by
  by_cases h : ψ.Unramified v <;> simp [euler, h]

open Infinity

end OAI.NumberTheory.Transcendence.Arith.CFT.Hecke
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_CFT_HeckeNorm
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCompactSpaceSubtypeGQpMemSubgroupLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteDimensionalPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteIndexGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsGaloisPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalInertia _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsAddHaarMeasureCompletionDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.Adele.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_diag _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_single _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onH_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onRel_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.cycChar_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeHom_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_single _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixedField_localGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixingSubgroup_localField _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.mem_localInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.norm_completionEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Place.psi_ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.apply_archConj _root_.OAI.NumberTheory.Transcendence.Arith.archConjK_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_one _root_.OAI.NumberTheory.Transcendence.Arith.coe_archConjK _root_.OAI.NumberTheory.Transcendence.Arith.coe_conjQ _root_.OAI.NumberTheory.Transcendence.Arith.conjQ_mul_self _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.dim_res _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.res_refl _root_.OAI.NumberTheory.Transcendence.Artin.res_res _root_.OAI.NumberTheory.Transcendence.GKEquiv_apply _root_.OAI.NumberTheory.Transcendence.GK_apply_inclAlg _root_.OAI.NumberTheory.Transcendence.GKrel_self _root_.OAI.NumberTheory.Transcendence.GalLift.coe_pull _root_.OAI.NumberTheory.Transcendence.coe_inclAlg _root_.OAI.NumberTheory.Transcendence.coe_restrictRel _root_.OAI.NumberTheory.Transcendence.galRelEquiv_mk _root_.OAI.NumberTheory.Transcendence.inclAlg_restrictRel _root_.OAI.NumberTheory.Transcendence.ker_restrictRel _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Base change by norm, restriction by idèle inclusion
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT.Hecke

open Filter NumberField Place

variable {K L M : Type*} [Field K] [Field L] [Field M]
  [NumberField K] [NumberField L] [NumberField M] (i : K →+* L)

section Norm
variable (ψ : Hecke K)

lemma baseChange_comp (j : L →+* M) :
    ψ.baseChange (j.comp i) = (ψ.baseChange i).baseChange j := by
  ext; simp [Idele.normMap_comp]

lemma baseChange_eq_one :
    ψ.baseChange i = 1 ↔ (Idele.normMap i).range ≤ ψ.ker := by
  constructor
  · rintro h _ ⟨x,rfl⟩; exact DFunLike.congr_fun h x
  · intro h; exact ext fun x => h ⟨x,rfl⟩

variable {i}

lemma component_baseChange {v : Place K} {w : Place L} (h : w.comap i = v) (x) :
    (ψ.baseChange i).component w x = ψ.component v (normMap h x) := by
  rw [component_apply, component_apply, baseChange_apply, Idele.normMap_single h]

lemma parity_baseChange {v : InfinitePlace K} {w : InfinitePlace L}
    (h : (Place.inf w).comap i = .inf v) (hw : w.IsReal) :
    (ψ.baseChange i).parity w = ψ.parity v := by
  rw [parity, component_baseChange ψ h, component_inf, Infinity.sign_normMap, Infinity.sign_neg_one hw]
  simp

end Norm

end OAI.NumberTheory.Transcendence.Arith.CFT.Hecke
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Relative
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instFunLikeSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instMonoidHomClassSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCompactSpaceSubtypeGQpMemSubgroupLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteDimensionalPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteIndexGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsGaloisPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalInertia _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Relative Galois groups

Group-centric wrappers for extensions of algebraic subfields of the
complex numbers. For `K ≤ L` and `(GKrel K L).Normal`, use
`GK K ⧸ GKrel K L` to reason about the relative group; to access
the natural action on the bigger field turn on `letI := incAlg h`
and use `galRelEquiv`.
-/

section
noncomputable section


namespace OAI.NumberTheory.Transcendence

open IntermediateField Topology

variable {K L M : IntermediateField ℚ ℂ}

lemma isOpen_GKrel [NumberField L] : IsOpen (GKrel K L : Set (GK K)) :=
  (isOpen_GK L).preimage continuous_subtype_val

lemma GKrel_sup [NumberField L] [NumberField M] :
    GKrel K (L ⊔ M) = GKrel K L ⊓ GKrel K M := by rw [GKrel, GK_sup]; rfl

lemma index_GKrel [NumberField K] [NumberField L] (h : K ≤ L) :
    letI := incAlg h
    (GKrel K L).index = Module.finrank K L := by
  let := incAlg h
  apply mul_right_cancel₀ (Subgroup.FiniteIndex.index_ne_zero (H := GK K))
  rw [GKrel, ← Subgroup.relIndex, Subgroup.relIndex_mul_index (GK_antitone h),
    index_GK, index_GK, mul_comm, Module.finrank_mul_finrank ℚ]

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_GalLift
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instFunLikeSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instMonoidHomClassSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCompactSpaceSubtypeGQpMemSubgroupLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteDimensionalPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteIndexGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsGaloisPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalInertia _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.coe_toMonoidHom _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.coe_toUnits _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.comp_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.div_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.inv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.ker_toUnits _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.ker_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.mul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onH_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onRel_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.one_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.prod_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.restrict_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.twist_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.cycChar_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.GalChar.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.apply_diag _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.coe_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.div_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.inv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.mul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.norm_coe_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.norm_coe_component _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.one_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.prod_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.twist_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeHom_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixedField_localGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixingSubgroup_localField _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.mem_localInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.norm_completionEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.apply_archConj _root_.OAI.NumberTheory.Transcendence.Arith.archConjK_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_one _root_.OAI.NumberTheory.Transcendence.Arith.coe_archConjK _root_.OAI.NumberTheory.Transcendence.Arith.coe_conjQ _root_.OAI.NumberTheory.Transcendence.Arith.conjQ_mul_self _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.dim_res _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.mem_above _root_.OAI.NumberTheory.Transcendence.Artin.res_refl _root_.OAI.NumberTheory.Transcendence.Artin.res_res _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Lifts of field embeddings and conjugation
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

variable {K L M : IntermediateField ℚ ℂ}
  [Algebra.IsAlgebraic ℚ K] [Algebra.IsAlgebraic ℚ L] [Algebra.IsAlgebraic ℚ M]

namespace GalLift

variable {g g' : GQ} {i : K →+* L}

lemma restrictRel (h : K ≤ L) [(GKrel K L).Normal] (g : GK K) :
    GalLift (g : GQ) (OAI.NumberTheory.Transcendence.restrictRel h g : L →+* L) :=
  inclAlg_restrictRel h g

lemma pull_one (h : K ≤ L) (σ : GK L) :
    (one h).pull σ = Subgroup.inclusion (GK_antitone h) σ :=
  Subtype.ext (by simp)

end GalLift
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Local_GalLift
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instFunLikeSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instMonoidHomClassSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local data under lifts
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.GalLift

open Arith Local


variable {K L : IntermediateField ℚ ℂ} {σ : GQ} {i : K →+* L} {p : ℕ} [Fact p.Prime]
  (ι : qbar →+* Qpbar p)

section Algebraic

variable [Algebra.IsAlgebraic ℚ K] [Algebra.IsAlgebraic ℚ L]

lemma pull_resK (h : GalLift σ i) (g : localGal L ι) :
    h.pull (resK L ι g) =
      resK K (ι.comp σ.toRingHom) (Subgroup.inclusion (h.localGal_le ι) g) := by
  ext : 1
  simp only [coe_pull, coe_resK, resQ_pre, Subgroup.coe_inclusion]

end Algebraic

variable [NumberField K] [NumberField L]

lemma comap_finPlace (h : GalLift σ i) :
    (finPlace L ι).comap i = finPlace K (ι.comp σ.toRingHom) := by
  apply FinPlace.abv_injective
  apply AbsoluteValue.ext
  intro x
  rw [FinPlace.abv_comap, abv_finPlace, abv_finPlace]
  change ‖ι (inclAlg L (i x))‖ = _
  rw [h]
  rfl

end OAI.NumberTheory.Transcendence.GalLift
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_CFT_BaseChange
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.instFactPrimeQ _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsAddHaarMeasureCompletionDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Adele.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_diag _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_single _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onH_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onRel_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.cycChar_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_single _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Place.psi_ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.dim_res _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.mem_above _root_.OAI.NumberTheory.Transcendence.Artin.res_refl _root_.OAI.NumberTheory.Transcendence.Artin.res_res _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Match is stable under base change
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT

open Filter NumberField Local Place

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L] {χ : GalChar K}
  {ψ : Hecke K} {i : K →+* L} {σ : GQ}

lemma FrobMatch.pull {p : ℕ} [Fact p.Prime] (hi : GalLift σ i) (ι : qbar →+* Qpbar p)
    (h : FrobMatch χ ψ (ι.comp σ.toRingHom)) :
    FrobMatch (χ.comp hi.pull hi.pull.continuous) (ψ.baseChange i) ι := by
  intro g hg x hx
  obtain ⟨s,hs,he⟩ := (isGeoFrobK_iff ..).mp hg
  have hv := hi.comap_finPlace ι
  change χ (hi.pull g) = _
  rw [show g = (resK L ι s)⁻¹ by simp [he], map_inv, hi.pull_resK,
    Hecke.component_baseChange ψ ((comap_fin ..).trans (congrArg fin hv))]
  have hc : resCard L ι =
      resCard K (ι.comp σ.toRingHom) ^ (finPlace L ι).relF i := by
    rw [resCard_eq_absNorm, resCard_eq_absNorm]
    exact FinPlace.absNorm_relF hv
  rw [hc] at hs
  exact h.at_frob_pow' (g := Subgroup.inclusion (hi.localGal_le ι) s) (n := (finPlace L ι).relF i)
    -- explicit rewrite: avoid expensive kernel comparison of localGal groups
    (by rw [Subgroup.coe_inclusion]; exact hs)
    (by rw [FinPlace.ord_normMap, hx, mul_one])

lemma Match.pull (h : Match χ ψ) (hi : GalLift σ i) :
    Match (χ.comp hi.pull hi.pull.continuous) (ψ.baseChange i) := by
  rw [match_iff_frobMatch] at h ⊢
  filter_upwards [h] with p hp ι
  exact FrobMatch.pull hi ι (hp _)

lemma Match.baseChange (h : Match χ ψ) (hi : K ≤ L) :
    Match (χ.baseChange hi) (ψ.baseChange (inc hi)) := by
  convert h.pull (GalLift.one hi) using 1
  all_goals try with_reducible_and_instances rfl
  refine Char.ext fun g => ?_
  change χ (Subgroup.inclusion (GK_antitone hi) g) = χ ((GalLift.one hi).pull g)
  rw [GalLift.pull_one]

lemma GalChar.hecke_baseChange [Reciprocity] (χ : GalChar K) (hi : K ≤ L) :
    (χ.baseChange hi).hecke = χ.hecke.baseChange (inc hi) :=
  (match_iff ..).mp (χ.match_hecke.baseChange hi)

lemma Match.trivial_norm (h : Match χ ψ) (hi : K ≤ L) (hk : GKrel K L ≤ χ.ker) :
    (Idele.normMap (inc hi)).range ≤ ψ.ker := by
  have he : χ.baseChange hi = 1 :=
    Char.ext fun g => hk (show Subgroup.inclusion (GK_antitone hi) g ∈ GKrel K L from g.prop)
  exact (ψ.baseChange_eq_one _).mp ((h.baseChange hi).eq_right (he.symm ▸ Match.one))

end OAI.NumberTheory.Transcendence.Arith.CFT
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_CFT_Dual
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instDiscreteTopologySubtypeMemAddSubgroupPrincipal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instDiscreteTopologySubtypeMemSubgroupRangeUnitsDiag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCompactSpaceSubtypeGQpMemSubgroupLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteDimensionalPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteIndexGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsAlgClosedRes _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsGaloisPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalInertia _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsAddHaarMeasureCompletionDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsPretransitiveAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onH_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onRel_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.cycChar_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.norm_coe_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.norm_coe_component _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeHom_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixedField_localGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixingSubgroup_localField _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.mem_localInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.norm_completionEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.apply_archConj _root_.OAI.NumberTheory.Transcendence.Arith.archConjK_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_one _root_.OAI.NumberTheory.Transcendence.Arith.coe_archConjK _root_.OAI.NumberTheory.Transcendence.Arith.coe_conjQ _root_.OAI.NumberTheory.Transcendence.Arith.conjQ_mul_self _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.dim_res _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.res_refl _root_.OAI.NumberTheory.Transcendence.Artin.res_res _root_.OAI.NumberTheory.Transcendence.GKEquiv_apply _root_.OAI.NumberTheory.Transcendence.GK_apply_inclAlg _root_.OAI.NumberTheory.Transcendence.GKrel_self _root_.OAI.NumberTheory.Transcendence.GalLift.coe_pull _root_.OAI.NumberTheory.Transcendence.coe_inclAlg _root_.OAI.NumberTheory.Transcendence.coe_restrictRel _root_.OAI.NumberTheory.Transcendence.galRelEquiv_mk _root_.OAI.NumberTheory.Transcendence.inclAlg_restrictRel _root_.OAI.NumberTheory.Transcendence.ker_restrictRel _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local instance] OAI.starSubalgebraCommCStarAlgebra

/-!
# Character duality helpers
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT

open Filter Topology NumberField

section Algebraic

variable {A B : Type*} [CommGroup A] [Finite A] [Group B]

lemma exists_hom_of_surjective {G G' M : Type*} [Group G] [Group G'] [Group M]
    (f : G →* G') (hs : Function.Surjective f) (g : G →* M) (h : f.ker ≤ g.ker) :
    ∃ g' : G' →* M, ∀ x, g' (f x) = g x := by
  let g' := f.liftOfSurjective hs ⟨g,h⟩
  have he : g'.comp f = g := congrArg Subtype.val
    ((f.liftOfSurjective hs).symm_apply_apply ⟨g,h⟩)
  exact ⟨g', DFunLike.congr_fun he⟩

lemma extends_char (f : B →* A) (g : B →* qbar) (h : f.ker ≤ g.ker) :
    ∃ g' : A →* qbar, ∀ x, g' (f x) = g x := by
  obtain ⟨e,he⟩ := exists_hom_of_surjective f.rangeRestrict f.rangeRestrict_surjective
    g.toHomUnits (by
      rw [MonoidHom.ker_rangeRestrict]
      exact fun _ hx => MonoidHom.mem_ker.mpr (Units.ext (h hx)))
  obtain ⟨e',he'⟩ := MonoidHom.domRestrict_surjective qbar f.range e
  refine ⟨(Units.coeHom _).comp e', fun x => ?_⟩
  have : e' (f x) = g.toHomUnits x :=
    (DFunLike.congr_fun he' (f.rangeRestrict x)).trans (he x)
  exact congrArg Units.val this

lemma exists_char_eq (a : A) {z : qbar} (hz : z ^ orderOf a = 1) :
    ∃ χ : A →* qbar, χ a = z := by
  have hz0 : z ≠ 0 := by intro he; rw [he, zero_pow (orderOf_pos a).ne'] at hz; simp at hz
  let u := Units.mk0 z hz0
  have hu : u ^ orderOf a = 1 := Units.ext (by simpa [u] using hz)
  obtain ⟨χ,hχ⟩ := extends_char (zpowersHom _ a) ((Units.coeHom _).comp (zpowersHom _ u)) (by
    intro i hi
    obtain ⟨j,hj⟩ := orderOf_dvd_iff_zpow_eq_one.mpr (show a ^ i.toAdd = 1 from hi)
    have : u ^ i.toAdd = 1 := by rw [hj, zpow_mul, zpow_natCast, hu, one_zpow]
    exact congrArg Units.val this)
  exact ⟨χ, by simpa [u] using hχ (.ofAdd 1)⟩

end Algebraic

namespace Char

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable {U : Subgroup G} [U.Normal]

variable [IsMulCommutative (G ⧸ U)] [U.FiniteIndex]

open scoped IsMulCommutative
lemma card_ann (h : IsOpen (U : Set G)) : Nat.card (ann U) = U.index := by
  rw [← Nat.card_congr (dualEquiv h).toEquiv]
  exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (G ⧸ U) qbar

end Char

namespace Char

variable {A : Type*} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
variable {U : Subgroup A} [U.FiniteIndex]

lemma card_ann' (h : IsOpen (U : Set A)) : Nat.card (ann U) = U.index := by
  have : IsMulCommutative (A ⧸ U) := IsMulCommutative.of_comm mul_comm
  exact card_ann h

end Char

namespace Hecke

variable {K : Type*} [Field K] [NumberField K]

lemma mem_ann {U : Subgroup (Idele K)} {ψ : Hecke K} :
    ψ ∈ ann U ↔ U ≤ ψ.ker := Iff.rfl

variable {U : Subgroup (Idele K)}

variable [U.FiniteIndex]

lemma card_ann (h : IsOpen (U : Set (Idele K))) (hd : Idele.diag.range ≤ U) :
    Nat.card (ann U) = U.index :=
  (Nat.card_congr (annEquiv hd).toEquiv).trans (Char.card_ann' h)

end Hecke

end OAI.NumberTheory.Transcendence.Arith.CFT
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_SUnitDirichlet
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instDiscreteTopologySubtypeMemAddSubgroupPrincipal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instSecondCountableTopology _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instDiscreteTopologySubtypeMemSubgroupRangeUnitsDiag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instSecondCountableTopology _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsAlgClosedRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instFiniteDimensionalRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsAddHaarMeasureCompletionDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsPretransitiveAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instProperSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instSecondCountableTopologyUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Adele.algebraMap_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_diag _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_single _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Adele.smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.apply_diag _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.coe_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_div _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_mul _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_pow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_zpow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.norm_coe_component _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.orderOf_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_twist _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_id _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_mul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_one _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_uniformizer _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.radius_span _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.block_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.block_packs _root_.OAI.NumberTheory.Transcendence.Arith.Idele.classMap_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.count_ideal _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.diag_apply_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.diag_mem_restricted _root_.OAI.NumberTheory.Transcendence.Arith.Idele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.extend_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.extend_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.ideal_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.map_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_single _root_.OAI.NumberTheory.Transcendence.Arith.Idele.normMap_id _root_.OAI.NumberTheory.Transcendence.Arith.Idele.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Above.val_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_equivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivReal_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.base_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_mapUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.deg_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.map_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.map_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subgroup_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subring_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.normMap_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_map _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Place.psi_ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.relDeg_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.relDeg_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.resEmb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.subgroup_inf _root_.OAI.NumberTheory.Transcendence.Arith.Place.subring_inf _root_.OAI.NumberTheory.Transcendence.Arith.Place.weight_smul _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces _root_.OAI.NumberTheory.Transcendence.Artin.mem_above
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Equivariant S-unit theorem

For number fields, the S-units tensored with ℚ give the augmentation representation
on the S-places. We provide a family of S-units with logarithmic sign conditions
proving this; at infinity we use the ordinary units of the Mathlib proof of Dirichlet's
unit theorem. The upper bound on rank (and finite generation) follows by mapping to
divisors, with kernel the ordinary units.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith

section

open NumberField Module TensorProduct Function
open scoped Classical

variable {K : Type*} [Field K] [NumberField K] {S : Set Nat.Primes}

namespace SUnits

private lemma upper (K : Type*) [Field K] [NumberField K] (S : Set Nat.Primes)
    [_root_.Finite (places K S)] :
    Module.Finite ℤ (Additive (SUnits K S)) ∧
    finrank ℤ (Additive (SUnits K S)) + 1 ≤ Nat.card (places K S) := by
  let J := {v : FinPlace K // v.resPrime ∈ S}
  let e : InfinitePlace K ⊕ J ≃ places K S :=
    { toFun
      | .inl v => ⟨_, inf_mem_places v⟩
      | .inr w => ⟨.fin w.1, w.2⟩
      invFun
      | ⟨.inf v, _⟩ => .inl v
      | ⟨.fin v, hv⟩ => .inr ⟨v, hv⟩
      left_inv := by rintro (_|_) <;> rfl
      right_inv := by rintro ⟨_|_,_⟩ <;> rfl }
  have : _root_.Finite (InfinitePlace K ⊕ J) := Finite.of_equiv _ e.symm
  have : _root_.Finite J := Finite.of_injective Sum.inr (Sum.inr_injective (α := InfinitePlace K))
  let d₀ (x : Additive (SUnits K S)) (w : J) :=
    (w.1.valuation K x.toMul.val.val).log
  have hd₀ (x) (w : J) : w.1.abv x.toMul.val = w.1.step ^ d₀ x w :=
    w.1.abv_eq_step (Units.ne_zero _)
  have hd₁ (x y) : d₀ (x+y) = d₀ x + d₀ y := by
    ext w
    apply (zpow_right_strictMono₀ w.1.one_lt_step).injective
    beta_reduce
    rw [Pi.add_apply, zpow_add₀ w.1.step_pos.ne', ← hd₀, ← hd₀, ← hd₀]
    exact map_mul _ _ _
  let d := (AddMonoidHom.mk' d₀ hd₁).toIntLinearMap
  have hmem (x : d.ker) : x.val.toMul.val ∈ SUnits K ∅ := by
    intro v _
    by_cases hv : v.resPrime ∈ S
    · have hd : d₀ x.val = 0 := x.property
      simpa [hd] using hd₀ x.val ⟨v,hv⟩
    exact x.val.toMul.property _ hv
  let f : d.ker →ₗ[ℤ] Additive (SUnits K ∅) :=
    (AddMonoidHom.mk' (fun x ↦ Additive.ofMul ⟨_, hmem x⟩) (by intros; rfl)).toIntLinearMap
  have hf : Injective f :=
    fun _ _ h ↦ Subtype.ext (Additive.toMul.injective
      (Subtype.ext (congrArg (fun x ↦ x.toMul.val) h)))
  let i : Additive (SUnits K ∅) ≃ₗ[ℤ] Additive (𝓞 K)ˣ :=
    AddEquiv.toIntLinearEquiv (MulEquiv.toAdditive (emptyEquiv (K := K)))
  let F := i.toLinearMap.comp f
  have hF : Injective F := i.injective.comp hf
  have : Module.Finite ℤ d.ker := Module.Finite.of_injective F hF
  have h : Module.Finite ℤ (Additive (SUnits K S)) :=
    Module.Finite.of_exact (f := d.ker.subtype) (by
      intro x; simp [Subtype.ext_iff]) d.surjective_rangeRestrict
  refine ⟨h, ?_⟩
  let := Fintype.ofFinite J
  rw [← d.ker.finrank_quotient_add_finrank, d.quotKerEquivRange.finrank_eq,
    ← Nat.card_congr e, Nat.card_sum]
  have h₁ := LinearMap.finrank_le_finrank_of_injective hF
  rw [Units.finrank_eq, Units.rank] at h₁
  have h₂ := d.range.finrank_le
  rw [finrank_fintype_fun_eq_card] at h₂
  have h₃ := Fintype.card_pos (α := InfinitePlace K)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  omega

instance finite [_root_.Finite (places K S)] : Module.Finite ℤ (Additive (SUnits K S)) :=
  (upper K S).1

lemma logMap_apply (x : Additive (SUnits K S)) (w : places K S) :
    logMap x w = w.val.deg * Real.log (w.val.abv x.toMul.val) := rfl

lemma sum_logMap [Fintype (places K S)] (x : Additive (SUnits K S)) :
    ∑ w, logMap x w = 0 := by
  have h := congrArg Real.log (Place.finprod_abv_pow_deg x.toMul.val.ne_zero)
  rw [Real.log_one, Real.log_finprod (fun w ↦ pow_pos (w.abv.pos x.toMul.val.ne_zero) _)] at h
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.univ.map
    (Function.Embedding.subtype (· ∈ places K S))), Finset.sum_map] at h
  · simpa [Real.log_pow, logMap_apply] using h
  intro w hw
  have : w ∈ places K S := by
    cases w with
    | inf => trivial
    | fin w =>
      by_contra hn
      apply hw
      simp [x.toMul.property w hn]
  exact Finset.mem_map.mpr ⟨⟨_, this⟩, Finset.mem_univ _, rfl⟩

lemma family_equivariant (g : K ≃+* K) {v w : places K S}
    (h : w.val.comap g.toRingHom = v.val) :
    map g.toRingHom (family v) = family w := by
  rw [← show down g w = v from Subtype.ext h]
  exact congrArg Additive.toMul ((existsFamily K S).choose_spec.2 g w)

variable [Fintype (places K S)]

lemma kernel_family (x : places K S → ℝ) (hx : ∑ v, x v = 0)
    (h : ∑ v, x v • logMap (Additive.ofMul (family v)) = 0) :
    x = 0 := by
  let A (v w : places K S) := logMap (Additive.ofMul (family v)) w
  have hneg (v w) (r : negRel v w) : A v w < 0 :=
    mul_neg_of_pos_of_neg (Nat.cast_pos.mpr w.val.deg_pos)
      (((existsFamily K S).choose_spec.1 v w).1 r)
  have hz (v w) (r : zeroRel v w) : A v w = 0 :=
    mul_eq_zero_of_right _ (((existsFamily K S).choose_spec.1 v w).2 r)
  have hr (w) : ∑ v, x v * A v w = 0 := by
    simpa [Finset.sum_apply] using congrFun h w
  have hi (v) (hv : x v ≠ 0) : v.val.IsInf := by
    by_contra hn
    specialize hr v
    rw [Finset.sum_eq_single_of_mem v (Finset.mem_univ _) (fun w _ hw ↦
      mul_eq_zero_of_right _ (hz w v ⟨hn, hw.symm⟩))] at hr
    exact mul_ne_zero hv (hneg v v (.inr ⟨hn, rfl⟩)).ne hr
  suffices ∀ v, x v ≤ 0 from funext (fun v ↦
    (Finset.sum_eq_zero_iff_of_nonpos (fun v _ ↦ this v)).mp hx v (Finset.mem_univ _))
  intro p
  by_contra! hp
  obtain ⟨q,hq⟩ : ∃ q, x q < 0 := by
    by_contra! hn
    exact (Finset.sum_pos' (fun i _ ↦ hn i) ⟨p,Finset.mem_univ _,hp⟩).ne' hx
  have hoff (v w) (hv : x v ≠ 0) (hw : w ≠ v) : A v w ≤ 0 := by
    by_cases hw' : w.val.IsInf
    · exact (hneg v w (.inl ⟨hw',hi v hv,hw⟩)).le
    exact (hz v w ⟨hw',hw⟩).le
  let r v := max (x v) 0
  have hr₀ (w) (hw : x w ≤ 0) (v) : r v * A v w ≤ 0 := by
    rcases le_or_gt (x v) 0 with hv | hv
    · simp [r, hv]
    exact mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _)
      (hoff v w hv.ne' (ne_of_apply_ne x (hw.trans_lt hv).ne))
  have hr₁ (w) : ∑ v, r v * A v w ≤ 0 := by
    rcases le_or_gt (x w) 0 with hw | hw
    · exact Finset.sum_nonpos (fun v _ ↦ hr₀ w hw v)
    rw [← hr w]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    rcases lt_or_ge (x v) 0 with hv | hv
    · exact mul_le_mul_of_nonpos_right (le_max_left _ _)
        (hoff v w hv.ne (ne_of_apply_ne x (hv.trans hw).ne'))
    · simp [r, hv]
  have hr₂ : ∑ v, r v * A v q < 0 :=
    Finset.sum_neg' (fun v _ ↦ hr₀ _ hq.le v) ⟨p, Finset.mem_univ _,
      mul_neg_of_pos_of_neg (hp.trans_le (le_max_left _ _))
        (hneg _ _ (.inl ⟨hi q hq.ne, hi p hp.ne', ne_of_apply_ne x (hq.trans hp).ne⟩))⟩
  apply (Finset.sum_neg' (fun w _ ↦ hr₁ w) ⟨q,Finset.mem_univ _,hr₂⟩).ne
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum, A, sum_logMap]

lemma augmented_apply (x : places K S → ℤ) :
    augmented x = (∑ v, x v • Additive.ofMul (family v), ∑ v, x v) := rfl

lemma augmented_injective :
    Injective (augmented (K := K) (S := S)) := by
  refine (injective_iff_map_eq_zero augmented).mpr (fun x h ↦ ?_)
  rw [augmented_apply, Prod.ext_iff] at h
  have he := congrArg ⇑logMap h.1
  have e : (fun v ↦ (x v : ℝ)) = 0 := by
    apply kernel_family
    · exact_mod_cast h.2
    simpa only [map_sum, map_smul, Prod.fst_zero, map_zero, Int.cast_smul_eq_zsmul] using he
  ext v
  simpa using congrFun e v

end SUnits

set_option backward.isDefEq.respectTransparency.types false in
lemma rank_rationalize (A : Type*) [AddCommGroup A] :
    finrank ℚ (ℚ ⊗[ℤ] A) = finrank ℤ A := by
  rw [finrank, IsLocalization.rank_eq _ (nonZeroDivisors ℤ) le_rfl]
  have h := IsLocalization.tensorProduct_isLocalizedModule (M := A) (nonZeroDivisors ℤ) ℚ
  exact @IsLocalizedModule.finrank_eq ℤ A (ℚ ⊗[ℤ] A) _ _ _ _ _ _ _ h le_rfl

lemma rank_int_prod (A B : Type*) [AddCommGroup A] [AddCommGroup B]
    [Module.Finite ℤ A] [Module.Finite ℤ B] :
    finrank ℤ (A × B) = finrank ℤ A + finrank ℤ B := by
  rw [← rank_rationalize, (prodRight ℤ ℚ ℚ A B).finrank_eq,
    finrank_prod, rank_rationalize, rank_rationalize]

lemma finite_quotient_of_rank {A : Type*} [AddCommGroup A] [Module.Finite ℤ A]
    (B : Submodule ℤ A) (h : finrank ℤ B = finrank ℤ A) :
    _root_.Finite (A ⧸ B) := by
  have : Module.Finite ℤ (A ⧸ B) := Module.Finite.of_surjective B.mkQ B.mkQ_surjective
  apply finite_of_fg_torsion
  apply finrank_eq_zero_iff_isTorsion.mp
  apply Nat.add_right_cancel
  exact B.finrank_quotient_add_finrank.trans (h.symm.trans (Nat.zero_add _).symm)

namespace SUnits

lemma rank (K : Type*) [Field K] [NumberField K] (S : Set Nat.Primes)
    [_root_.Finite (places K S)] :
    finrank ℤ (Additive (SUnits K S)) + 1 = Nat.card (places K S) := by
  let := Fintype.ofFinite (places K S)
  apply (upper K S).2.antisymm
  have := LinearMap.finrank_le_finrank_of_injective
    (augmented_injective (K := K) (S := S))
  rwa [rank_int_prod, finrank_self, finrank_fintype_fun_eq_card,
    ← Nat.card_eq_fintype_card] at this

variable [Fintype (places K S)]

lemma augmented_cokernel_finite :
    _root_.Finite ((Additive (SUnits K S) × ℤ) ⧸ (augmented (K := K) (S := S)).range) := by
  apply finite_quotient_of_rank
  rw [LinearMap.finrank_range_of_inj (augmented_injective (K := K) (S := S)),
    finrank_fintype_fun_eq_card, rank_int_prod, finrank_self, rank, Nat.card_eq_fintype_card]

end SUnits
end
end OAI.NumberTheory.Transcendence.Arith
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_CFT_Kummer
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.instFactPrimeQ _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instDiscreteTopologySubtypeMemAddSubgroupPrincipal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instDiscreteTopologySubtypeMemSubgroupRangeUnitsDiag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsAddHaarMeasureCompletionDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsPretransitiveAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Adele.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_diag _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_single _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.norm_coe_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.norm_coe_component _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.classMap_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.count_ideal _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.ideal_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.map_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_single _root_.OAI.NumberTheory.Transcendence.Arith.Idele.normMap_id _root_.OAI.NumberTheory.Transcendence.Arith.Local.residueImage_bot _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_ratEquiv _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.ratEquiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Place.psi_ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.resEmb_apply _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces _root_.OAI.NumberTheory.Transcendence.Artin.mem_above
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Kummer tests

The characters of GK furnished by nth roots, assuming μ_n is already
in K. We give the elementary unramifiedness test (also stated for
individual roots, not assuming that containment). From reciprocity,
nth powers are detected by their images at finite places, since the
associated Kummer character otherwise matches the trivial Hecke character.

Then we prove an enlargement lemma: finite sets of primes S can be
chosen so the S-units mod n embed in the S-local multiplicative groups
mod n. Here S denotes rational primes and we use all places above.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT.Kummer

open Local Place Filter Topology


variable {K : IntermediateField ℚ ℂ} [NumberField K] {p n : ℕ}
  [Fact p.Prime] (ι : qbar →+* Qpbar p)

/-! ## Local inertia -/

lemma fix_localMap (x : (fin (finPlace K ι)).Completion) {g : GQp p}
    (hg : g ∈ localGal K ι) : g (localMap K ι x) = localMap K ι x :=
  (mem_localField K ι).mp (Local.completionEquiv K ι x).property g hg

lemma norm_localMap (x : (fin (finPlace K ι)).Completion) :
    ‖localMap K ι x‖ = ‖x‖ :=
  norm_completionEquiv K ι x

lemma localMap_algebra (x : K) :
    localMap K ι (algebraMap K _ x) = ι (inclQbar K x) :=
  congrArg Subtype.val (Local.completionEquiv_apply K ι x)

lemma inertia_fix_of_unit (hn : ¬p ∣ n) {g : GQp p} (hg : g ∈ inertia p)
    {x : Qpbar p} (hx : ‖x ^ n‖ = 1) (he : g (x^n) = x^n) : g x = x := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hx' : ‖x‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg x) hn0).mp
    (by rwa [← norm_pow])
  have hx0 : x ≠ 0 := norm_pos_iff.mp (by rw [hx']; exact zero_lt_one)
  apply (div_eq_one_iff_eq hx0).mp
  apply eq_of_pow_eq_one hn _ (one_pow n)
  · rw [div_sub_one hx0, norm_div, hx', div_one]
    exact mem_inertia_iff_norm.mp hg x hx'.le
  · rw [div_pow, ← map_pow, he, div_self (pow_ne_zero n hx0)]

lemma inertia_fix (hn : ¬p ∣ n) (t : Kˣ)
    (ht : (n : ℤ) ∣ (finPlace K ι).ord ((fin (finPlace K ι)).algebraUnits t))
    {x : qbar} (hx : x^n = inclQbar K t) {g : GQp p} (hg : g ∈ localInertia K ι) :
    resQ ι g x = x := by
  let v := finPlace K ι
  obtain ⟨m,hm⟩ := ht
  obtain ⟨y,hy⟩ := v.ord_surjective m
  let z := (fin v).algebraUnits t / y^n
  have hz : ‖z.val‖ = 1 := by
    rw [← v.ord_eq_zero_iff]
    unfold z
    rw [v.ord_div, v.ord_pow, hy]
    exact sub_eq_zero.mpr hm
  have he : (ι x / localMap K ι y)^n = localMap K ι z := by
    unfold z
    rw [div_pow, ← map_pow, hx, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val,
      coe_algebraUnits, map_div₀, map_pow, localMap_algebra]
  have h : g (ι x / localMap K ι y) = ι x / localMap K ι y := by
    apply inertia_fix_of_unit hn hg.1
    · rw [he, norm_localMap]; exact hz
    · rw [he]
      exact fix_localMap ι _ hg.2
  rw [map_div₀, fix_localMap ι _ hg.2] at h
  apply ι.injective
  rw [resQ_apply]
  exact (div_left_inj' ((map_ne_zero (localMap K ι)).mpr y.ne_zero)).mp h

/-! ## Kummer symbol -/

variable [NeZero n]

variable {ζ : K} (hζ : IsPrimitiveRoot ζ n)

lemma symbol_apply (t : Kˣ) (g : GK K) :
    symbol hζ t g = g.val (root n t) / root n t := rfl

lemma symbol_pow (t : Kˣ) : symbol hζ t ^ n = 1 := by
  apply Char.ext
  intro g
  rw [Char.pow_apply, Char.one_apply, symbol_apply, div_pow, ← map_pow, root_pow,
    apply_inclQbar, div_self ((map_ne_zero _).mpr t.ne_zero)]

lemma symbol_eq_one (t : Kˣ) :
    symbol hζ t = 1 ↔ ∃ y, y^n = t := by
  constructor
  · intro h
    have hx : (root n t : ℂ) ∈ K := by
      rw [← forall_GK_apply_eq_iff]
      intro g hg
      apply (div_eq_one_iff_eq (root_ne t)).mp
      change symbol hζ t ⟨g,hg⟩ = 1
      rw [h, Char.one_apply]
    let y : K := ⟨_,hx⟩
    have hy : y ≠ 0 := by
      intro he
      exact root_ne t (show inclQbar K y = 0 from by rw [he, map_zero])
    refine ⟨Units.mk0 y hy, Units.ext ((inclQbar K).injective ?_)⟩
    rw [Units.val_pow_eq_pow_val, map_pow]
    exact root_pow t
  · rintro ⟨y,rfl⟩
    rw [map_pow, symbol_pow]

lemma symbol_inertia (hn : ¬p ∣ n) (t : Kˣ)
    (ht : (n : ℤ) ∣ (finPlace K ι).ord ((fin (finPlace K ι)).algebraUnits t))
    (g : localGal K ι) (hg : g.val ∈ inertia p) :
    symbol hζ t (resK K ι g) = 1 := by
  rw [symbol_apply]
  exact (div_eq_one_iff_eq (root_ne t)).mpr
    (inertia_fix ι hn t ht (root_pow t) ⟨hg,g.property⟩)

lemma symbol_local (t : Kˣ) (g : localGal K ι)
    (ht : ∃ y, y ^ n = (fin (finPlace K ι)).algebraUnits t) :
    symbol hζ t (resK K ι g) = 1 := by
  obtain ⟨y,hy⟩ := ht
  let v := fin (finPlace K ι)
  have hζ' := (hζ.map_of_injective (algebraMap K v.Completion).injective).map_of_injective
    (localMap K ι).injective
  have he : (ι (root n t)) ^ n = (localMap K ι y)^n := by
    rw [← map_pow, root_pow, ← map_pow, ← Units.val_pow_eq_pow_val, hy,
      coe_algebraUnits, localMap_algebra]
  have hne := (map_ne_zero (localMap K ι)).mpr y.ne_zero
  rw [symbol_apply]
  apply ι.injective
  rw [map_div₀, coe_resK, resQ_apply, map_one]
  have h := ratio_eq hζ' g.val.toRingEquiv.toRingHom
    (fix_localMap ι _ g.property) hne he
  calc
    _ = g.val (localMap K ι y) / localMap K ι y := h
    _ = 1 := by rw [fix_localMap ι _ g.property, div_self hne]

variable [Reciprocity]

lemma symbol_unramified (t : Kˣ) (v : FinPlace K)
    (hn : ¬v.resPrime.val ∣ n)
    (ht : (n : ℤ) ∣ v.ord ((fin v).algebraUnits t)) :
    (GalChar.hecke (symbol hζ t)).Unramified v := by
  obtain ⟨ι,hι⟩ := exists_finPlace K v
  rw [← hι, Match.unramified_iff ι (GalChar.match_hecke (symbol hζ t))]
  exact symbol_inertia ι hζ hn t (by rw [hι]; exact ht)

include hζ in
lemma pow_of_local (t : Kˣ)
    (ht : ∀ v : FinPlace K, ∃ y, y ^ n = (fin v).algebraUnits t) : ∃ y, y^n = t := by
  have h : Match (symbol hζ t) 1 := by
    apply Eventually.of_forall
    intro p ι g hg x hx
    obtain ⟨a,_,ha⟩ := (isGeoFrobK_iff K ι).mp hg
    have he : resK K ι a⁻¹ = g := by rw [map_inv, ha, inv_inv]
    rw [← he, symbol_local ι hζ _ _ (ht _)]
    rfl
  exact (symbol_eq_one hζ t).mp (h.unique_left Match.one)

/-! ## S-unit detection -/

variable {s : Set Nat.Primes}

omit [Reciprocity] in
lemma unit_pow {a : SUnits K s} :
    (∃ y, y^n = a) ↔ ∃ y, y^n = (a : Kˣ) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨y,rfl⟩; exact ⟨y,rfl⟩
  · rintro ⟨y,hy⟩
    refine ⟨⟨y, mem_SUnits.mpr (fun v hv => ?_)⟩,Subtype.ext hy⟩
    apply (pow_left_strictMonoOn₀ (NeZero.ne n)).injOn (v.abv.nonneg _) zero_le_one
    have h := mem_SUnits.mp a.property v hv
    rw [← hy] at h
    simpa using h

include hζ in
lemma finite_detect (hs : s.Finite) :
    ∃ t : Set Nat.Primes, t.Finite ∧
      ∀ a : SUnits K s,
        (∀ v : FinPlace K, v.resPrime ∈ t → ∃ y, y^n = (fin v).algebraUnits a) →
        ∃ y, y^n = a := by
  have : Finite (places K s) := places_finite hs
  have : Group.FG (SUnits K s) :=
    GroupFG.iff_add_fg.mpr (Module.Finite.iff_addGroup_fg.mp inferInstance)
  let U := (powMonoidHom (α := SUnits K s) n).range
  have : U.FiniteIndex := Subgroup.finiteIndex_range_powMonoidHom_of_fg _ (NeZero.ne n)
  let Q := {x : (SUnits K s) ⧸ U // x ≠ 1}
  have h (x : Q) : ∃ v : FinPlace K, ∀ a : SUnits K s, (a : _ ⧸ U) = x.val →
      ¬ ∃ y, y^n = (fin v).algebraUnits a := by
    obtain ⟨b,hb⟩ := QuotientGroup.mk'_surjective U x.val
    have : ¬ ∀ v : FinPlace K, ∃ y, y^n = (fin v).algebraUnits b := by
      intro he
      exact x.property (hb.symm.trans ((QuotientGroup.eq_one_iff _).mpr
        (unit_pow.mpr (pow_of_local hζ b he))))
    obtain ⟨v,hv⟩ := not_forall.mp this
    refine ⟨v, ?_⟩
    rintro a ha ⟨y,hy⟩
    obtain ⟨z,hz⟩ : b / a ∈ U := QuotientGroup.eq_iff_div_mem.mp (hb.trans ha.symm)
    have he : (b : Kˣ) = (z : Kˣ)^n * a := congrArg Subtype.val (div_eq_iff_eq_mul.mp hz.symm)
    exact hv ⟨(fin v).algebraUnits z * y, by rw [he, map_mul, map_pow, mul_pow, hy]⟩
  choose v hv using h
  refine ⟨_, Set.finite_range (fun x => (v x).resPrime), fun a ha => ?_⟩
  by_contra he
  let x : Q := ⟨a, (QuotientGroup.eq_one_iff _).not.mpr he⟩
  exact hv x a rfl (ha _ ⟨x,rfl⟩)

open Idele

include hζ in
theorem exists_detects (hs : s.Finite) (hc : Clears K s) :
    ∃ t, t.Finite ∧ s ⊆ t ∧ Detects K n t := by
  obtain ⟨u,hu,h⟩ := finite_detect hζ hs
  let t := s ∪ u
  have ht : (places K t).Finite := places_finite (hs.union hu)
  refine ⟨t, hs.union hu, Set.subset_union_left, ?_⟩
  rintro a ⟨x,hx⟩
  -- Use a packed nth root. Modulo old level it is diagonal.
  let z := packs (places K t) ht x
  obtain ⟨y,hy,b,hb⟩ := hc.factor z
  have ha := (diag_mem_restricted t _).mpr a.property
  have htail : diag a / z^n ∈ tail (places K t) := by
    unfold z
    rw [← map_pow, hx]
    exact div_packs_block_mem_tail ht ha
  have hd : a.val / b^n ∈ SUnits K s := by
    rw [← diag_mem_restricted, map_div, map_pow]
    have he : diag a / z^n ∈ restricted K s := tail_le_level _ _ htail
    have := (restricted K s).mul_mem he ((restricted K s).pow_mem hy n)
    rw [hb, mul_pow, mul_comm, ← mul_div_assoc] at this
    simpa using this
  obtain ⟨c,hc'⟩ : ∃ c, c^n = (⟨_,hd⟩ : SUnits K s) := by
    apply h
    intro v hv
    let w : places K t := ⟨fin v,(fin_mem_places v).mpr (.inr hv)⟩
    have hw : (x w)^n = (fin v).algebraUnits a := congrFun hx w
    refine ⟨x w / (fin v).algebraUnits b, ?_⟩
    change _ = (fin v).algebraUnits (a / b^n)
    rw [div_pow, hw, map_div, map_pow]
  refine unit_pow.mpr ⟨c * b, ?_⟩
  rw [mul_pow]
  exact (div_eq_iff_eq_mul.mp (congrArg Subtype.val hc').symm).symm

end OAI.NumberTheory.Transcendence.Arith.CFT.Kummer
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Herbrand
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# An elementary Herbrand quotient calculation

For abelian groups with a finite cyclic action we study the index of the
norm image in the invariants. For the applications here, H¹ vanishes,
and we show directly the invariance of this index when enlarging by
finite index. We also calculate the index on permutation modules.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Function Subgroup

variable {A B G : Type*} [CommGroup A] [CommGroup B] [Group G]

namespace MAction

variable (ρ : MAction G A)

lemma mem_fixed (x : A) : x ∈ ρ.fixed ↔ ∀ g, ρ g x = x := Iff.rfl

lemma D_apply (g : G) (x : A) : ρ.D g x = x / ρ g x := rfl

variable [Fintype G]

lemma N_apply (x : A) : ρ.N x = ∏ g, ρ g x := rfl

lemma range_N : ρ.N.range ≤ ρ.fixed := by
  rintro _ ⟨x, rfl⟩ g
  rw [N_apply, map_prod]
  exact Fintype.prod_equiv (Equiv.mulLeft g) _ _ (fun h ↦ by simp)

lemma range_D (g : G) : (ρ.D g).range ≤ ρ.N.ker := by
  rintro _ ⟨x, rfl⟩
  rw [MonoidHom.mem_ker, D_apply, map_div, div_eq_one, N_apply, N_apply]
  exact (Fintype.prod_equiv (Equiv.mulRight g) _ _ (fun h ↦ by simp)).symm

lemma ker_N_eq {g : G} (h90 : ρ.H90 g) : ρ.N.ker = (ρ.D g).range :=
  le_antisymm h90 (range_D ρ g)
lemma ker_D {g : G} (hg : ∀ a, a ∈ zpowers g) : (ρ.D g).ker = ρ.fixed := by
  ext x
  rw [mem_fixed, MonoidHom.mem_ker, D_apply, div_eq_one]
  refine ⟨fun e a ↦ ?_, fun h ↦ (h g).symm⟩
  obtain ⟨n,rfl⟩ := mem_powers_iff_mem_zpowers.mpr (hg a)
  change ρ (g ^ n) x = x
  induction n with
  | zero => simp
  | succ n ih => simpa [pow_succ, ← e] using ih

lemma h0_eq (i : B →* A) (hi : Injective i) (hf : i.range = ρ.fixed)
    (f : A →* B) (he : ∀ x, ρ.N x = i (f x)) :
    ρ.h0 = f.range.index := by
  rw [h0, ← hf, ← index_comap]
  congr 1
  ext x
  simp [he, hi.eq_iff]

private lemma cat (i : A →* B) (hi : Injective i)
    (D : A →* A) (E : B →* B) (h : ∀ x, E (i x) = i (D x)) :
    (D.ker.map i).relIndex E.ker * (D.range.map i).relIndex E.range = i.range.index := by
  have h₁ : D.ker.map i = i.range ⊓ E.ker := by
    ext x
    simp only [mem_map, mem_inf, MonoidHom.mem_range, MonoidHom.mem_ker]
    rw [← exists_and_right]
    exact exists_congr (fun a ↦ by
      by_cases e : i a = x
      · simp [← e, h, map_eq_one_iff i hi]
      · simp [e])
  have h₂ : D.range.map i = i.range.map E := by
    ext
    simp [h]
  rw [h₁, inf_relIndex_right, h₂, ← index_comap, comap_map_eq,
    ← relIndex_sup_left]
  exact relIndex_mul_index le_sup_left

variable (σ : MAction G B)

/-- Finite-index invariance of the Herbrand quotient in the H¹-acyclic case. -/
lemma transfer {g : G} (hg : ∀ a, a ∈ zpowers g)
    (ha : ρ.H90 g) (hb : σ.H90 g)
    (i : A →* B) (hi : Injective i) (hf : i.range.index ≠ 0)
    (he : ∀ a x, σ a (i x) = i (ρ a x)) :
    ρ.h0 = σ.h0 := by
  have e (x) : σ.N (i x) = i (ρ.N x) := by simp [N_apply, he]
  have h₁ := cat i hi (ρ.D g) (σ.D g) (by simp [D_apply, he])
  rw [ker_D ρ hg, ker_D σ hg, mul_comm] at h₁
  have h₂ := cat i hi _ _ e
  rw [ker_N_eq ρ ha, ker_N_eq σ hb] at h₂
  rw [← h₁, mul_ne_zero_iff] at hf
  have k := mul_left_cancel₀ hf.1 (h₁.trans h₂.symm)
  have hf' : ρ.fixed.map i ≤ σ.fixed := by
    rintro _ ⟨x,hx,rfl⟩ a
    rw [he, hx]
  have hn : ρ.N.range.map i ≤ σ.N.range := by
    rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨_, e x⟩
  apply mul_right_cancel₀ hf.2
  rw [h0, h0, ← relIndex_map_map_of_injective _ _ hi,
    relIndex_mul_relIndex _ _ _ (map_mono ρ.range_N) hf', k, mul_comm,
    relIndex_mul_relIndex _ _ _ hn σ.range_N]

lemma N_prod (x : A × B) :
    (prod ρ σ).N x = (ρ.N x.1, σ.N x.2) := by
  rw [N_apply]
  apply Prod.ext
  · exact map_prod (MonoidHom.fst A B) _ _
  · exact map_prod (MonoidHom.snd A B) _ _

lemma H90_prod {g : G} (h : ρ.H90 g) (k : σ.H90 g) :
    (prod ρ σ).H90 g := by
  intro x hx
  rw [MonoidHom.mem_ker, N_prod, Prod.ext_iff] at hx
  obtain ⟨a,ha⟩ := h hx.1
  obtain ⟨b,hb⟩ := k hx.2
  exact ⟨(a,b),Prod.ext ha hb⟩

lemma h0_prod : (prod ρ σ).h0 = ρ.h0 * σ.h0 := by
  let i := ρ.fixed.subtype.prodMap σ.fixed.subtype
  have hf : (prod ρ σ).fixed = i.range := by
    ext ⟨a,b⟩
    simp [prod, mem_fixed, i, mem_prod]
    rw [← forall_and]
    exact forall_congr' (fun _ ↦ Prod.ext_iff)
  rw [h0, hf, ← index_comap, h0, h0, relIndex, relIndex, ← index_prod]
  congr 1
  ext ⟨a,b⟩
  simp [i, N_prod]
  rfl

lemma index_pow_Z (n : ℕ) :
    (powMonoidHom (α := Multiplicative ℤ) n).range.index = n := by
  have e : (powMonoidHom (α := Multiplicative ℤ) n).range =
      (AddSubgroup.zmultiples (n : ℤ)).toSubgroup := by
    ext x
    change (∃ y : ℤ, n • y = x.toAdd) ↔ (∃ y : ℤ, y • (n : ℤ) = x.toAdd)
    simp [mul_comm]
  rw [e, AddSubgroup.index_toSubgroup, Int.index_zmultiples, Int.natAbs_natCast]

lemma N_Z (x) : (Z G).N x = x ^ Fintype.card G := by
  rw [N_apply]
  change ∏ _g : G, x = _
  simp

lemma H90_Z (g : G) : (Z G).H90 g := by
  intro x hx
  rw [MonoidHom.mem_ker, N_Z] at hx
  have : x = 1 := pow_left_injective (Fintype.card_pos (α := G)).ne'
    (hx.trans (one_pow _).symm)
  rw [this]
  exact one_mem _

lemma h0_Z : (Z G).h0 = Fintype.card G := by
  have hf : (Z G).fixed = ⊤ := top_unique (fun _ _ _ ↦ rfl)
  have e : (Z G).N = powMonoidHom (Fintype.card G) := MonoidHom.ext N_Z
  rw [h0, hf, relIndex_top_right, e, index_pow_Z]

/-! ### Permutation modules -/

open scoped Classical

variable {I J : Type*} [MulAction G I]

omit [Fintype G] in
lemma perm_apply (g : G) (x : I → A) (i : I) :
    perm G I A g x i = x (g⁻¹ • i) := rfl

lemma div_mem_D {g : G} (hg : ∀ a, a ∈ zpowers g) (x : A) (a : G) :
    x / ρ a x ∈ (ρ.D g).range := by
  obtain ⟨n,rfl⟩ := mem_powers_iff_mem_zpowers.mpr (hg a)
  change x / ρ (g ^ n) x ∈ _
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', map_mul, ← div_mul_div_cancel x (ρ (g ^ n) x)]
    exact mul_mem ih ⟨_,rfl⟩

private lemma sparse [Fintype I] {g : G} (hg : ∀ a, a ∈ zpowers g)
    (rep : I → Prop) (hr : ∀ i, ∃ a : G, rep (a • i)) (x : I → A) :
    ∃ y : I → A, (∀ i, ¬ rep i → y i = 1) ∧ x / y ∈ ((perm G I A).D g).range := by
  choose a ha using hr
  refine ⟨∏ i, perm G I A (a i) (Pi.mulSingle i (x i)), ?_, ?_⟩
  · intro j hj
    rw [Finset.prod_apply]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [perm_apply, Pi.mulSingle_eq_of_ne]
    intro e
    exact hj (by rw [inv_smul_eq_iff.mp e]; exact ha i)
  · have e : x = ∏ i : I, (Pi.mulSingle i (x i) : I → A) := by
      ext j
      simp [Finset.prod_apply, Pi.mulSingle_apply]
    nth_rw 1 [e]
    rw [← Finset.prod_div_distrib]
    exact prod_mem (fun i _ ↦ div_mem_D _ hg _ _)

/-- For a permutation module on I, h0 is a product over orbits J. -/
lemma herbrand_perm (A : Type*) [CommGroup A] [Fintype I] [Fintype J]
    {g : G} (hg : ∀ a, a ∈ zpowers g)
    (b : I → J) (r : J → I) (hb : ∀ a : G, ∀ i, b (a • i) = b i)
    (hr : ∀ j, b (r j) = j)
    (ho : ∀ i, ∃ a : G, a • i = r (b i))
    (d : J → ℕ) (hd : ∀ j, d j = Nat.card (MulAction.stabilizer G (r j)))
    (hi : ∀ j, Injective (fun x : A ↦ x ^ d j)) :
    (perm G I A).H90 g ∧
    (perm G I A).h0 = ∏ j, (powMonoidHom (α := A) (d j)).range.index := by
  let t := perm G I A
  let f : (J → A) →* (I → A) := ⟨⟨fun x i ↦ x (b i), rfl⟩, fun _ _ ↦ rfl⟩
  have hfix {y} (hy : y ∈ t.fixed) (i) : y (r (b i)) = y i := by
    obtain ⟨a,ha⟩ := ho i
    simpa [t, perm_apply, ha] using congrFun (hy a⁻¹) i
  have hf : t.fixed = f.range := by
    apply le_antisymm
    · exact fun y hy ↦ ⟨fun j ↦ y (r j), funext (hfix hy)⟩
    · rintro _ ⟨x,rfl⟩ a
      ext i
      exact congrArg x (hb a⁻¹ i)
  have comp (y : I → A) (hy : ∀ i, r (b i) ≠ i → y i = 1) (j) :
      t.N y (r j) = y (r j) ^ d j := by
    let S := MulAction.stabilizer G (r j)
    rw [N_apply, Finset.prod_apply, hd]
    simp only [t, perm_apply]
    have e (a : G) : y (a⁻¹ • r j) = if a ∈ S then y (r j) else 1 := by
      split_ifs with h
      · rw [show a⁻¹ • r j = _ from S.inv_mem h]
      · apply hy
        rw [hb, hr]
        intro e
        exact h (inv_smul_eq_iff.mp e.symm).symm
    simp_rw [e]
    rw [← Finset.prod_filter, Finset.prod_const]
    congr 1
    exact (Fintype.card_subtype _).symm.trans (Nat.card_eq_fintype_card (α := S)).symm
  have rep (x : I → A) : ∃ y, x / y ∈ (t.D g).range ∧
      (∀ i, r (b i) ≠ i → y i = 1) ∧ ∀ j, t.N x (r j) = y (r j) ^ d j := by
    obtain ⟨y,hy,h⟩ := sparse hg (fun i ↦ r (b i) = i) (by
      intro i; obtain ⟨a,ha⟩ := ho i; exact ⟨a, by rw [hb, ha]⟩) x
    have e := range_D t g h
    rw [MonoidHom.mem_ker, map_div, div_eq_one] at e
    exact ⟨y,h,hy, e.symm ▸ comp y hy⟩
  constructor
  · intro x (hx : t.N x = 1)
    obtain ⟨y,h,hy,k⟩ := rep x
    have : y = 1 := by
      ext i
      by_cases e : r (b i) = i
      · specialize k (b i)
        rw [hx, e] at k
        exact hi (b i) (k.symm.trans (one_pow _).symm)
      exact hy i e
    rwa [this, div_one] at h
  · rw [h0, hf, ← index_comap, ← index_pi]
    congr 1
    ext x
    rw [mem_comap, mem_pi]
    constructor
    · rintro ⟨y,e⟩ j -
      obtain ⟨z,-,-,k⟩ := rep y
      specialize k j
      rw [e] at k
      change x (b (r j)) = _ at k
      rw [hr] at k
      exact ⟨_,k.symm⟩
    intro h
    choose z hz using fun j ↦ (show ∃ w, w ^ d j = x j from h j trivial)
    let y (i) := if r (b i) = i then z (b i) else 1
    refine ⟨y, funext (fun i ↦ ?_)⟩
    change t.N y i = x (b i)
    rw [← hfix (range_N t ⟨y,rfl⟩), comp y (fun i h ↦ ite_eq_right h)]
    simp [y, hr, hz]

lemma regular (G A : Type*) [Group G] [Fintype G] [CommGroup A]
    {g : G} (hg : ∀ a, a ∈ zpowers g) :
    (perm G G A).H90 g ∧ (perm G G A).h0 = 1 := by
  have hd : 1 = Nat.card (MulAction.stabilizer G (1 : G)) := by
    simp
  have hi : (powMonoidHom (α := A) 1).range = ⊤ :=
    top_unique (fun x _ ↦ ⟨x,pow_one x⟩)
  simpa [hi] using herbrand_perm A hg (fun _ : G ↦ ()) (fun _ ↦ 1)
    (by intros; rfl) (by intros; rfl) (fun i ↦ ⟨i⁻¹, inv_mul_cancel i⟩)
    (fun _ ↦ 1) (fun _ ↦ hd) (by simp [Injective])

end MAction

namespace MAction

/-! ### Field action -/

variable (K L : Type) [Field K] [Field L] [Algebra K L]

variable [FiniteDimensional K L] [IsGalois K L]

lemma field_fixed :
    (field K L).fixed = (Units.map (algebraMap K L).toMonoidHom).range := by
  apply le_antisymm
  · intro x hx
    obtain ⟨a,ha⟩ := (IsGalois.mem_bot_iff_fixed (F := K) x.val).mpr
      (fun g ↦ congrArg Units.val (hx g))
    have ne : a ≠ 0 := fun e ↦ x.ne_zero (by rw [← ha, e, map_zero])
    exact ⟨Units.mk0 _ ne, Units.ext ha⟩
  · rintro _ ⟨a,rfl⟩ g
    exact Units.ext (g.commutes _)

lemma field_N (x : Lˣ) :
    (field K L).N x = Units.map (algebraMap K L).toMonoidHom
      (Units.map (Algebra.norm K) x) := by
  apply Units.ext
  rw [N_apply]
  refine (map_prod (Units.coeHom L) _ _).trans ?_
  exact (Algebra.norm_eq_prod_automorphisms K x.val).symm

lemma field_h0 :
    (field K L).h0 = (Units.map (Algebra.norm K (S := L))).range.index :=
  h0_eq _ _ (Units.map_injective (algebraMap K L).injective)
    (field_fixed K L).symm _ (field_N K L)

lemma field_H90 [IsCyclic Gal(L/K)] {g : Gal(L/K)} (hg : ∀ a, a ∈ zpowers g) :
    (field K L).H90 g := by
  intro x hx
  rw [MonoidHom.mem_ker, field_N,
    (map_eq_one_iff _ (Units.map_injective (algebraMap K L).injective))] at hx
  obtain ⟨y,hy⟩ := groupCohomology.exists_div_of_norm_eq_one hg
    (x := x.val) (congrArg Units.val hx)
  refine ⟨y,Units.ext ?_⟩
  rw [D_apply, Units.val_div_eq_div_val]
  exact hy

end MAction
end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_PadicLogarithms_Log_Series
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The local logarithm via a limit of powers

On the open unit disc around 1 the logarithm series equals the limit
of (x^(p^n) - 1) / p^n as n tends to infinity. We prove this directly
by the binomial formula and dominated convergence. This also makes
the homomorphism property transparent.
-/

noncomputable section
namespace PadicComplex

open Topology Filter

namespace LogTheory
variable (p : ℕ) [hp : Fact p.Prime] (K : Type*) [NormedField K]
  [NormedAlgebra ℚ_[p] K]
include p

lemma norm_p : ‖(p : K)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap', Padic.norm_p]

end LogTheory
end PadicComplex
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_PadicLogarithms_Log_Approximation
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Approaching one by balanced powers

Any nonzero Cp element has a positive power that, rebalanced by a
power of p, lies as close as desired to one. By density and the
ultra inequality, it suffices to treat elements of finite extensions,
where the claim follows from compactness of the shell of norms from
one to p.
-/

namespace PadicComplex
namespace LogTheory

variable (p : ℕ) [hp : Fact p.Prime] {K : Type*} [NormedField K]

section Compact
variable [NormedAlgebra ℚ_[p] K]

private lemma shell (x : K) (hx : x ≠ 0) :
    ∃ z : ℤ, ‖x * (p : K) ^ z‖ ∈ Set.Icc 1 (p : ℝ) := by
  have h : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  obtain ⟨z, lo, hi⟩ := exists_mem_Ico_zpow (norm_pos_iff.mpr hx) h
  refine ⟨z, ?_⟩
  rw [norm_mul, norm_zpow, norm_p, inv_zpow, ← div_eq_mul_inv]
  have : 0 < (p : ℝ) := zero_lt_one.trans h
  have hz : 0 < (p : ℝ)^z := by positivity
  rw [zpow_add₀ this.ne', zpow_one, mul_comm] at hi
  exact ⟨(one_le_div hz).mpr lo, (div_le_iff₀ hz).mpr hi.le⟩

lemma approximation_of_proper [ProperSpace K] : Approximation p K := by
  intro r hr x hx
  choose z hz using fun n : ℕ => shell p (x^n) (pow_ne_zero _ hx)
  let u (n : ℕ) := x ^ n * (p : K) ^ z n
  obtain ⟨a, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : K) (p : ℝ)).tendsto_subseq
    (x := u) (fun n => by rw [Metric.mem_closedBall, dist_zero_right]; exact (hz n).2)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hlim.cauchySeq r hr
  have hlt := hφ (Nat.lt_succ_self N)
  refine ⟨_, Nat.sub_pos_of_lt hlt, z (φ (N+1)) - z (φ N), ?_⟩
  have lo : 1 ≤ ‖u (φ N)‖ := (hz _).1
  have hne := norm_pos_iff.mp (zero_lt_one.trans_le lo)
  have hpne : (p : K) ≠ 0 := by
    apply norm_pos_iff.mp
    rw [norm_p]
    have := hp.out.pos
    positivity
  rw [pow_sub₀ x hx hlt.le, ← div_eq_mul_inv, zpow_sub₀ hpne, div_mul_div_comm]
  change ‖u _ / u _ - 1‖ < r
  rw [div_sub_one hne, norm_div, ← dist_eq_norm]
  exact (div_le_self dist_nonneg lo).trans_lt (hN (N+1) (Nat.le_succ _))
end Compact

end LogTheory

end PadicComplex
end

section
-- module Solutions.OAIQ846ER.Transcendence_PadicLogarithms_Log_Basic
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Existence and uniqueness of the logarithm

The local logarithm extends by Baer's criterion; uniqueness in Cp
uses approximation by balanced powers.
-/

noncomputable section
namespace PadicComplex
open LogTheory

variable {K : Type*} [NormedField K]

namespace IsLog

variable {p : ℕ} {f : K → K} (hf : IsLog p f)
include hf

lemma pow (x : K) (n : ℕ) : f (x^n) = n * f x := by
  induction n with
  | zero => simp [hf.one]
  | succ n ih =>
    by_cases hx : x = 0
    · simp [hx, hf.at_zero]
    rw [pow_succ, hf.mul (pow_ne_zero _ hx) hx, ih, Nat.cast_succ, add_mul, one_mul]

lemma inv (x : K) : f x⁻¹ = -f x := by
  by_cases hx : x = 0
  · simp [hx, hf.at_zero]
  rw [eq_neg_iff_add_eq_zero, ← hf.mul (inv_ne_zero hx) hx, inv_mul_cancel₀ hx, hf.one]

lemma zpow (x : K) (z : ℤ) : f (x^z) = z * f x := by
  cases z using Int.rec with
  | ofNat n => simp [hf.pow]
  | negSucc n => simp [hf.inv, hf.pow] <;> ring

variable [hp : Fact p.Prime] [CharZero K]

lemma balanced {x : K} (hx : x ≠ 0) (n : ℕ) (z : ℤ) :
    f (x ^ n * (p : K) ^ z) = n * f x := by
  have hpne : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rw [hf.mul (pow_ne_zero _ hx) (zpow_ne_zero _ hpne), hf.pow, hf.zpow, hf.at_p, mul_zero, add_zero]

/-- Functoriality and uniqueness when the source has approximation. -/
lemma map {L : Type*} [NormedField L] [CharZero L] {g : L → L}
    (hg : IsLog p g) (hap : Approximation p K) (i : K →+* L) (hi : Isometry i) (x : K) :
    i (f x) = g (i x) := by
  have small {y : K} (hy : ‖y-1‖ < 1) : i (f y) = g (i y) := by
    have h := (hf.series hy).map i hi.continuous
    rw [add_sub_cancel] at h
    simp only [Function.comp_def, map_div₀, map_add, map_mul, map_pow, map_natCast, map_neg,
      map_one] at h
    refine h.unique ?_
    have hy' : ‖i (y-1)‖ < 1 := by rwa [hi.norm_map_of_map_zero (map_zero i)]
    have := hg.series hy'
    rwa [show 1 + i (y-1) = i y by rw [map_sub, map_one, add_sub_cancel]] at this
  by_cases hx : x = 0
  · rw [hx, hf.at_zero, map_zero, hg.at_zero]
  obtain ⟨n, hn, z, hz⟩ := hap 1 zero_lt_one x hx
  have h := small hz
  rw [hf.balanced hx, map_mul, map_mul, map_pow, map_zpow₀, map_natCast, map_natCast,
    hg.balanced ((map_ne_zero i).mpr hx)] at h
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn.ne') h

end IsLog

end PadicComplex

open PadicComplex PadicComplex.LogTheory
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_PadicLogarithms_Log_Exp
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exponential and logarithm

We verify the exponential series' exact convergence disc
(Cp, and normed extensions of Qp), and prove norm estimates
and the inverse relationship between exponential and logarithm.
-/

noncomputable section

namespace PadicComplex

open Filter NormedSpace Topology

variable (p : ℕ) [hp : Fact p.Prime]

namespace LogTheory
variable (K : Type*) [NormedField K] [NormedAlgebra ℚ_[p] K]

variable {p K}

variable [CompleteSpace K]

lemma exp_add {x y : K} (hx : ‖x‖ < expRadius p) (hy : ‖y‖ < expRadius p) :
    exp (x+y) = exp x * exp y :=
  exp_add_of_mem_ball (mem_exp_ball hx) (mem_exp_ball hy)
variable [IsUltrametricDist K]

omit [CompleteSpace K] [NormedAlgebra ℚ_[p] K] hp in
private lemma nat_mul_close {x : K} (hx : ‖x‖ < expRadius p) (m : ℕ) :
    ‖(m : K)*x‖ < expRadius p := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg x)
    (IsUltrametricDist.norm_natCast_le_one K m)).trans_lt hx

lemma exp_nat_mul {x : K} (hx : ‖x‖ < expRadius p) (m : ℕ) :
    exp ((m : K)*x) = exp x ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, add_mul, one_mul, exp_add (nat_mul_close hx m) hx, ih, pow_succ]

section
omit [CompleteSpace K]
variable {f : K → K}

lemma norm_log_error (hf : IsLog p f) {x : K} (hx : ‖x‖ < expRadius p) :
    ‖f (1+x) - x‖ ≤ ‖x‖^2 / expRadius p := by
  have h := (hasSum_nat_add_iff' 1).mpr (hf.series (hx.trans (expRadius_lt_one p)))
  simp only [Finset.sum_range_one, pow_zero, zero_add, pow_one, one_mul, Nat.cast_zero,
    div_one] at h
  refine norm_hasSum_le h (div_nonneg (sq_nonneg _) (expRadius_pos p).le) fun n => ?_
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
    ← Nat.cast_add_one]
  refine error_le hx n ((le_norm_factorial p K (n+2)).trans ?_)
  rw [Nat.factorial_succ, Nat.cast_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)

lemma norm_log (hf : IsLog p f) {x : K} (hx : ‖x-1‖ < expRadius p) :
    ‖f x‖ = ‖x-1‖ := by
  simpa only [add_sub_cancel] using norm_of_quadratic hx (norm_log_error hf hx)

lemma norm_log_sub_log (hf : IsLog p f) {x y : K}
    (hx : ‖x-1‖ < expRadius p) (hy : ‖y-1‖ < expRadius p) :
    ‖f x - f y‖ = ‖x-y‖ := by
  have h := expRadius_lt_one p
  have hy' := close_inv h.le hy
  rw [sub_eq_add_neg, ← hf.inv, ← hf.mul (close_ne (hx.trans h)) (close_ne (hy'.trans h)),
    norm_log hf (close_mul h.le hx hy'), ← div_eq_mul_inv,
    div_sub_one (close_ne (hy.trans h)), norm_div, close_norm (hy.trans h), div_one]
end

variable {f : K → K}

private lemma norm_log_exp_error (hf : IsLog p f) {x : K} (hx : ‖x‖ < expRadius p) :
    ‖f (exp x) - x‖ ≤ ‖x‖^2 / expRadius p := by
  have he := norm_exp_sub_one hx
  have h := norm_log_error hf (he.trans_lt hx)
  rw [add_sub_cancel, he] at h
  rw [← sub_add_sub_cancel (f (exp x)) (exp x - 1) x]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le h (norm_exp_error hx))

/-- Invert the series: the error bound at p^n ⋅ x divided by ‖p^n‖ tends to zero. -/
lemma log_exp (hf : IsLog p f) {x : K} (hx : ‖x‖ < expRadius p) :
    f (exp x) = x := by
  have lim := (tendsto_pow_p p K).norm.mul_const (‖x‖^2 / expRadius p)
  rw [norm_zero, zero_mul] at lim
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  refine ge_of_tendsto' lim fun n => ?_
  have h := norm_log_exp_error hf (nat_mul_close hx (p^n))
  rw [exp_nat_mul hx, hf.pow, ← mul_sub, Nat.cast_pow, norm_mul, norm_mul,
    mul_pow, mul_div_assoc, sq, mul_assoc] at h
  refine le_of_mul_le_mul_left h ?_
  rw [norm_pow, norm_p]
  have := hp.out.pos
  positivity

lemma exp_log (hf : IsLog p f) {x : K} (hx : ‖x-1‖ < expRadius p) :
    exp (f x) = x := by
  have h := (norm_log hf hx).trans_lt hx
  have := norm_log_sub_log hf ((norm_exp_sub_one h).trans_lt h) hx
  rw [log_exp hf h, sub_self, norm_zero, eq_comm, norm_eq_zero, sub_eq_zero] at this
  exact this

end LogTheory

end PadicComplex
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Place_Log
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instDiscreteTopologySubtypeMemAddSubgroupPrincipal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instSecondCountableTopology _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instDiscreteTopologySubtypeMemSubgroupRangeUnitsDiag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instSecondCountableTopology _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instFiniteDimensionalRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsAddHaarMeasureCompletionDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instProperSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instSecondCountableTopologyUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Adele.algebraMap_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_diag _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_single _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Adele.smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.apply_diag _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.coe_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_div _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_mul _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_pow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_zpow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.norm_coe_component _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.orderOf_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_twist _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_id _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_mul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_one _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_uniformizer _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.radius_span _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Idele.block_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.block_packs _root_.OAI.NumberTheory.Transcendence.Arith.Idele.classMap_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.count_ideal _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.diag_apply_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.diag_mem_restricted _root_.OAI.NumberTheory.Transcendence.Arith.Idele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.extend_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.extend_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.ideal_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.map_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_single _root_.OAI.NumberTheory.Transcendence.Arith.Idele.normMap_id _root_.OAI.NumberTheory.Transcendence.Arith.Idele.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.norm_completionEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.comap_id _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.mapEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.map_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.map_id _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_map _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_ratEquiv _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.ratEquiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_equivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivReal_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_mapUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.map_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.map_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subgroup_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subring_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.normMap_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_map _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Place.psi_ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.resEmb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.subgroup_inf _root_.OAI.NumberTheory.Transcendence.Arith.Place.subring_inf _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.fin_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces _root_.OAI.NumberTheory.Transcendence.Artin.mem_above
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Logarithms at finite places

A common API for exponentials and logarithms over completions of number fields,
including lattice estimates and multiplicative powers indices.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open PadicComplex PadicComplex.LogTheory
open Filter Topology

variable {K : Type*} [Field K] [NumberField K]
variable {p : ℕ} [Fact p.Prime]


/-! ## Logarithms -/

namespace PPlace

variable (v : PPlace K p)

lemma map_log {F : Type*} [NormedField F] [CharZero F] {g : F → F} (hg : IsLog p g)
    (i : v.place.Completion →+* F) (hi : Isometry i) (x : v.place.Completion) :
    i (v.log x) = g (i x) :=
  v.isLog.map hg (approximation_of_proper p) i hi _

end PPlace

namespace PPlace
variable (v : PPlace K p)

lemma exists_compact_mod_rationalPrime :
    ∃ s : Set v.place.Completionˣ, IsCompact s ∧ ∀ x, ∃ n : ℤ, x * v.rationalPrime ^ n ∈ s := by
  let s := {x : v.place.Completion | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ p}
  have hs : IsCompact s :=
    (isCompact_closedBall 0 p).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
       (isClosed_le continuous_norm continuous_const))
      (by simp [s, Set.subset_def])
  have : CompactSpace s := isCompact_iff_compactSpace.mp hs
  have hne (x : s) : x.val ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le x.property.1)
  let u (x : s) := Units.mk0 x.val (hne x)
  have hc : Continuous u := Units.continuous_iff.mpr
    ⟨continuous_subtype_val, by simp only [Units.val_inv_eq_inv_val]; exact continuous_subtype_val.inv₀ hne⟩
  refine ⟨_, isCompact_range hc, fun x => ?_⟩
  have hp := (Fact.out : p.Prime)
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp0 := zero_lt_one.trans hp1
  obtain ⟨n,hnf,hnt⟩ := exists_mem_Ico_zpow (norm_pos_iff.mpr x.ne_zero) hp1
  have hpn : 0 < (p : ℝ) ^ n := by positivity
  have hm : x.val * p ^ n ∈ s := by
    have e : ‖(p : v.place.Completion)‖ = (p : ℝ)⁻¹ := by
      rw [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap', Padic.norm_p]
    simpa only [s, Set.mem_ofPred_eq, norm_mul, norm_zpow, e, inv_zpow, ← div_eq_mul_inv,
      le_div_iff₀ hpn, div_le_iff₀ hpn, one_mul, mul_comm (p : ℝ), ← zpow_add_one₀ hp0.ne']
      using And.intro hnf hnt.le
  refine ⟨n, ⟨_,hm⟩, Units.ext ?_⟩
  rw [Units.val_mul, Units.val_zpow_eq_zpow_val]; rfl

/-! ## Exponential on the small ball -/

lemma exp_val {x : v.place.Completion} (hx : ‖x‖ < expRadius p) :
    (v.exp x).val = NormedSpace.exp x := by simp [exp, hx]

lemma close_exp {x : v.place.Completion} (hx : ‖x‖ < expRadius p) :
    ‖(v.exp x).val - 1‖ < expRadius p := by
  rwa [v.exp_val hx, norm_exp_sub_one hx]

lemma norm_exp {x : v.place.Completion} (hx : ‖x‖ < expRadius p) :
    ‖(v.exp x).val‖ = 1 :=
  close_norm ((v.close_exp hx).trans (expRadius_lt_one p))

lemma log_exp {x : v.place.Completion} (hx : ‖x‖ < expRadius p) :
    v.log (v.exp x) = x := by
  rw [v.exp_val hx, LogTheory.log_exp v.isLog hx]

lemma exp_log (x : v.place.Completionˣ) (hx : ‖x.val - 1‖ < expRadius p) :
    v.exp (v.log x) = x := by
  have h : ‖v.log x‖ < expRadius p := by rwa [LogTheory.norm_log v.isLog hx]
  apply Units.ext
  rw [v.exp_val h, LogTheory.exp_log v.isLog hx]

lemma exp_add {x y : v.place.Completion} (hx : ‖x‖ < expRadius p) (hy : ‖y‖ < expRadius p) :
    v.exp (x+y) = v.exp x * v.exp y := by
  have h := (IsUltrametricDist.norm_add_le_max x y).trans_lt (max_lt hx hy)
  apply Units.ext
  rw [v.exp_val h, Units.val_mul, v.exp_val hx, v.exp_val hy, LogTheory.exp_add hx hy]

lemma injOn_exp : Set.InjOn v.exp (Metric.ball 0 (expRadius p)) :=
  Set.LeftInvOn.injOn (f := v.exp) (f₁' := fun x => v.log x)
    (fun _ hx => v.log_exp (by simpa using hx))

lemma exp_image (ε : ℝ) (hε : 0 < ε) :
    v.exp '' Metric.ball 0 ε ∈ 𝓝 1 := by
  change ∀ᶠ x in 𝓝 (1 : v.place.Completionˣ), ∃ y ∈ Metric.ball 0 ε, v.exp y = x
  have h : Tendsto Units.val (𝓝 (1 : v.place.Completionˣ)) (𝓝 1) :=
    Units.continuous_val.tendsto _
  filter_upwards [h (Metric.ball_mem_nhds (1 : v.place.Completion)
    (lt_min (expRadius_pos p) hε))] with x hx
  change x.val ∈ Metric.ball _ _ at hx
  rw [Metric.mem_ball, dist_eq_norm, lt_min_iff] at hx
  exact ⟨v.log x, by simpa [LogTheory.norm_log v.isLog hx.1] using hx.2, v.exp_log x hx.1⟩

lemma exp_map {L : Type*} [Field L] [NumberField L] (w : PPlace L p)
    (i : v.place.Completion →+* w.place.Completion) (hi : Isometry i)
    {x : v.place.Completion} (hx : ‖x‖ < expRadius p) :
    i (v.exp x) = (w.exp (i x)).val := by
  rw [← v.log_exp hx, v.exp_log _ (v.close_exp hx), v.map_log w.isLog _ hi]
  let y := Units.map i.toMonoidHom (v.exp x)
  have h : ‖y.val - 1‖ < expRadius p := by
    change ‖i (v.exp x) - 1‖ < _
    simpa using (hi.norm_map_of_map_zero (map_zero i) ((v.exp x).val - 1)).trans_lt
      (v.close_exp hx)
  exact congrArg Units.val (w.exp_log y h).symm

lemma isOpen_pow_range {n : ℕ} (hn : n ≠ 0) :
    IsOpen (Set.range (fun x : v.place.Completionˣ => x ^ n)) := by
  let f : v.place.Completionˣ →* _ := powMonoidHom n
  refine f.range.isOpen_of_mem_nhds (g := 1) ?_
  have hn0 : (n : v.place.Completion) ≠ 0 := Nat.cast_ne_zero.mpr hn
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp
    (((continuous_id'.div_const (n : v.place.Completion)).tendsto 0)
      (by simpa using Metric.ball_mem_nhds (0 : v.place.Completion) (expRadius_pos p) :
        Metric.ball 0 (expRadius p) ∈ 𝓝 (0 / (n : v.place.Completion))))
  refine mem_of_superset (v.exp_image _ (lt_min hε (expRadius_pos p))) ?_
  rintro _ ⟨x,hx,rfl⟩
  rw [Metric.mem_ball, dist_zero_right, lt_min_iff] at hx
  have hxn : ‖x / n‖ < expRadius p := by
    simpa using (show x / n ∈ Metric.ball 0 (expRadius p) from h (by simpa using hx.1))
  refine ⟨v.exp (x/n), Units.ext ?_⟩
  rw [powMonoidHom_apply, Units.val_pow_eq_pow_val, v.exp_val hxn, v.exp_val hx.2,
    ← LogTheory.exp_nat_mul hxn, mul_div_cancel₀ _ hn0]

end PPlace

namespace FinPlace
variable (w : FinPlace K)

lemma isOpen_pow_range {n : ℕ} (hn : n ≠ 0) :
    IsOpen (Set.range (fun x : w.place.Completionˣ => x ^ n)) :=
  letI : Fact w.resPrime.val.Prime := ⟨w.resPrime.property⟩
  (show PPlace K w.resPrime.val from ⟨w,rfl⟩).isOpen_pow_range hn

lemma exists_small_equivariant_exp :
    ∃ f : w.place.Completion → w.place.Completionˣ, ∃ r > 0,
      (∀ x y, ‖x‖ < r → ‖y‖ < r → f (x+y) = f x * f y) ∧
      Set.InjOn f (Metric.ball 0 r) ∧
      (∀ ε > 0, f '' Metric.ball 0 ε ∈ 𝓝 1) ∧
      (∀ x, ‖x‖ < r → ∀ e : w.place.Completion →+* w.place.Completion, Isometry e →
        e (f x).val = (f (e x)).val ∧ ‖(f x).val‖ = 1) :=
  letI : Fact w.resPrime.val.Prime := ⟨w.resPrime.property⟩
  let v : PPlace K w.resPrime.val := ⟨w,rfl⟩
  ⟨v.exp, _, expRadius_pos w.resPrime.val, fun _ _ => v.exp_add, v.injOn_exp, v.exp_image,
    fun _ hx _ he => ⟨v.exp_map v _ he hx, v.norm_exp hx⟩⟩

end FinPlace


/-! ## Norm-trace formula -/

/-! ## Index of multiplication-by-n -/

section
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

lemma nsmul_index_of_finite_coker (n : ℕ) (ha : Function.Injective (fun a : A => n • a))
    (i : A →+ B) (hi : Function.Injective i) (hfin : i.range.FiniteIndex) :
    (nsmulAddMonoidHom (α := B) n).range.index =
      (nsmulAddMonoidHom (α := A) n).range.index *
        Nat.card (nsmulAddMonoidHom (α := B) n).ker := by
  let f : A →+ A := nsmulAddMonoidHom n
  let g : B →+ B := nsmulAddMonoidHom n
  have h : i.range.relIndex (i.range ⊔ g.ker) = Nat.card g.ker := by
    have he : i.range.addSubgroupOf g.ker = ⊥ := by
      refine bot_unique ?_
      rintro ⟨b,hb⟩ ⟨a,rfl⟩
      change n • i a = 0 at hb
      rw [← map_nsmul, ← map_zero i] at hb
      have ha0 : a = 0 := ha (by simpa using hi hb)
      exact AddSubgroup.mem_bot.mpr (Subtype.ext (show i a = 0 from by simp [ha0]))
    rw [AddSubgroup.relIndex_sup_left, AddSubgroup.relIndex, he, AddSubgroup.index_bot]
  have hl := i.range.relIndex_mul_index (show i.range ≤ i.range ⊔ g.ker from le_sup_left)
  rw [h] at hl
  have he := congrArg (fun f : A →+ B => f.range.index)
    (show i.comp f = g.comp i from AddMonoidHom.ext fun a => map_nsmul i n a)
  simp only [AddMonoidHom.range_comp, AddSubgroup.index_map,
    (AddMonoidHom.ker_eq_bot_iff _).mpr hi, sup_bot_eq] at he
  change g.range.index = f.range.index * Nat.card g.ker
  apply mul_left_cancel₀ hfin.index_ne_zero
  calc
    _ = Nat.card g.ker * ((i.range ⊔ g.ker).index * g.range.index) := by rw [← mul_assoc, hl]
    _ = _ := by rw [← he]; ac_rfl

lemma nsmul_index_int (n : ℕ) :
    (nsmulAddMonoidHom (α := ℤ) n).range.index = n := by
  have he : (nsmulAddMonoidHom (α := ℤ) n).range = AddSubgroup.zmultiples (n : ℤ) := by
    ext
    simp [AddMonoidHom.mem_range, AddSubgroup.mem_zmultiples_iff, mul_comm]
  rw [he, Int.index_zmultiples, Int.natAbs_natCast]

lemma nsmul_index_prod (n : ℕ) :
    (nsmulAddMonoidHom (α := A × B) n).range.index =
      (nsmulAddMonoidHom (α := A) n).range.index * (nsmulAddMonoidHom (α := B) n).range.index := by
  rw [← AddSubgroup.index_prod]
  congr 1
  ext x
  simp [AddSubgroup.mem_prod, AddMonoidHom.mem_range, Prod.ext_iff, exists_and_right, exists_and_left]

lemma nsmul_index_pi_const (n : ℕ) (ι : Type*) [Fintype ι] :
    (nsmulAddMonoidHom (α := ι → A) n).range.index =
      (nsmulAddMonoidHom (α := A) n).range.index ^ Fintype.card ι := by
  have h : (nsmulAddMonoidHom (α := ι → A) n).range =
      AddSubgroup.pi Set.univ (fun _ => (nsmulAddMonoidHom n).range) := by
    ext
    simp [AddSubgroup.mem_pi, AddMonoidHom.mem_range, funext_iff, Classical.skolem]
  rw [h, AddSubgroup.index_pi, Finset.prod_const, Finset.card_univ]

variable (p)

lemma nsmul_index_padicInt {n : ℕ} (hn : n ≠ 0) :
    (nsmulAddMonoidHom (α := ℤ_[p]) n).range.index = p ^ padicValNat p n := by
  let m := padicValNat p n
  let f := (PadicInt.toZModPow m (p := p)).toAddMonoidHom
  have he : (nsmulAddMonoidHom n).range = f.ker := by
    have hd : (n : ℤ_[p]).valuation = m := by
      rw [← Int.ofNat_inj, ← PadicInt.valuation_coe, PadicInt.coe_natCast,
        Padic.valuation_natCast]
    ext x
    change _ ↔ x ∈ RingHom.ker (PadicInt.toZModPow m)
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    simp only [AddMonoidHom.mem_range, nsmulAddMonoidHom_apply, nsmul_eq_mul, eq_comm (b := x), ← dvd_def]
    rw [PadicInt.unitCoeff_spec (Nat.cast_ne_zero.mpr hn), hd, Units.mul_left_dvd]
  have hsur : f.range = ⊤ := AddMonoidHom.range_eq_top.mpr fun x =>
    ⟨(x.val : ℤ_[p]), by simp [f]⟩
  rw [he, AddSubgroup.index_ker, hsur, AddSubgroup.card_top, Nat.card_eq_fintype_card, ZMod.card]

end

/-! ## Lattices -/

/-- In a finite-dimensional normed space, every neighborhood contains the image
of an injective map from a free integral lattice, still a neighborhood. -/
lemma exists_small_padic_lattice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℚ_[p] E]
    [FiniteDimensional ℚ_[p] E] {d : ℕ} (hd : Module.finrank ℚ_[p] E = d)
    {s : Set E} (hs : s ∈ 𝓝 0) :
    ∃ i : (Fin d → ℤ_[p]) →+ E,
      Function.Injective i ∧ (∀ x, i x ∈ s) ∧ Set.range i ∈ 𝓝 0 := by
  let e : (Fin d → ℚ_[p]) ≃L[ℚ_[p]] E := .ofFinrankEq (by simp [hd])
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp
    ((e.continuous.tendsto 0) (show s ∈ _ from by simpa using hs))
  obtain ⟨c,c0,cε⟩ := NormedField.exists_norm_lt ℚ_[p] hε
  have cn := norm_pos_iff.mp c0
  let coe (x : Fin d → ℤ_[p]) := fun j => (x j : ℚ_[p])
  let i := AddMonoidHom.mk' (fun x => e (c • coe x)) fun x y => by
    have : coe (x + y) = coe x + coe y := by ext; simp [coe]
    rw [this, smul_add, map_add]
  refine ⟨i, fun x y he => ?_, fun x => ?_, ?_⟩
  · have : coe x = coe y := smul_right_injective _ cn (e.injective he)
    exact funext fun j => Subtype.ext (congrFun this j)
  · have hx : ‖coe x‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => (x j).property
    have hx' : ‖c‖ * ‖coe x‖ < ε := (mul_le_of_le_one_right c0.le hx).trans_lt cε
    exact h (show c • coe x ∈ _ by simpa [norm_smul] using hx')
  · have ht : Tendsto (fun x => c⁻¹ • e.symm x) (𝓝 0) (𝓝 0) := by
      simpa [Function.comp_def] using (continuous_const_smul c⁻¹ |>.comp e.symm.continuous).tendsto 0
    refine mem_of_superset (ht (Metric.closedBall_mem_nhds _ zero_lt_one)) ?_
    intro y hy
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right,
      pi_norm_le_iff_of_nonneg zero_le_one] at hy
    refine ⟨fun j => ⟨_,hy j⟩, ?_⟩
    change e (c • c⁻¹ • e.symm y) = y
    rw [smul_inv_smul₀ cn, ContinuousLinearEquiv.apply_symm_apply]

namespace PPlace
variable (v : PPlace K p)

/-- Compact-by-cyclic implies these open subgroups have finite index. -/
lemma finiteIndex_of_isOpen_of_rationalPrime
    (H : AddSubgroup (Additive v.place.Completionˣ))
    (ho : IsOpen (H : Set (Additive v.place.Completionˣ)))
    (h : Additive.ofMul v.rationalPrime ∈ H) : H.FiniteIndex := by
  let q := QuotientAddGroup.mk' H
  obtain ⟨s,hs,hm⟩ := v.exists_compact_mod_rationalPrime
  have : DiscreteTopology (Additive v.place.Completionˣ ⧸ H) := QuotientAddGroup.discreteTopology_iff.mpr ho
  have e : (fun x => q (.ofMul x)) '' s = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro y
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective H y
    obtain ⟨n,hn⟩ := hm x.toMul
    refine ⟨_, hn, ?_⟩
    change q (x + n • Additive.ofMul v.rationalPrime) = q x
    rw [map_add, show q (n • _) = 0 from (QuotientAddGroup.eq_zero_iff _).mpr (H.zsmul_mem h n)]
    exact add_zero (q x)
  have hc : Continuous q := QuotientAddGroup.continuous_mk
  have : CompactSpace (Additive v.place.Completionˣ ⧸ H) := ⟨e ▸ hs.image hc⟩
  have : Finite (Additive v.place.Completionˣ ⧸ H) := finite_of_compact_of_discrete
  exact ⟨Nat.card_pos.ne'⟩

/-- Up to finite index, the local multiplicative group is a copy of
`ℤ × ℤ_p^d`. -/
lemma exists_lattice :
    ∃ f : (ℤ × (Fin v.val.deg → ℤ_[p])) →+ Additive v.place.Completionˣ,
      Function.Injective f ∧ f.range.FiniteIndex := by
  obtain ⟨i,hi,hsmall,ho⟩ := exists_small_padic_lattice v.finrank
    (Metric.ball_mem_nhds 0 (expRadius_pos p))
  simp only [Metric.mem_ball, dist_zero_right] at hsmall
  let g := AddMonoidHom.mk' (fun x => Additive.ofMul (v.exp (i x))) fun x y => by
    rw [map_add, v.exp_add (hsmall x) (hsmall y)]
    rfl
  let P := Additive.ofMul v.rationalPrime
  let f : (ℤ × (Fin v.val.deg → ℤ_[p])) →+ Additive v.place.Completionˣ :=
    AddMonoidHom.mk' (fun x => x.1 • P + g x.2) fun x y => by
      rw [Prod.fst_add, Prod.snd_add, add_smul x.1 y.1 P, map_add, add_add_add_comm]
  refine ⟨f, (injective_iff_map_eq_zero f).mpr ?_,
    v.finiteIndex_of_isOpen_of_rationalPrime _ ?_ ⟨(1,0), by
      change (1 : ℤ) • P + g 0 = P; simp⟩⟩
  · rintro ⟨n,x⟩ he
    change n • P + g x = 0 at he
    have hxlog := congrArg v.logAdd he
    have hP : v.logAdd P = 0 := v.isLog.at_p
    rw [map_add, map_zsmul, hP, smul_zero, zero_add, show v.logAdd (g x) = i x from
      v.log_exp (hsmall x), map_zero, ← i.map_zero] at hxlog
    obtain rfl := hi hxlog
    rw [map_zero, add_zero] at he
    change v.rationalPrime ^ n = 1 at he
    have hn := congrArg (fun x => ‖Units.val x‖) he
    simp only [Units.val_zpow_eq_zpow_val, norm_zpow, Units.val_one, norm_one] at hn
    have hanti := zpow_right_strictAnti₀ (norm_pos_iff.mpr v.rationalPrime.ne_zero)
      (LogTheory.norm_p_lt_one p _)
    have : n = 0 := hanti.injective (hn.trans (zpow_zero _).symm)
    rw [this]
    rfl
  · apply f.range.isOpen_of_mem_nhds (g := 0)
    obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp ho
    refine mem_of_superset (v.exp_image ε hε) ?_
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨x,rfl⟩ := he hy
    refine ⟨(0,x),?_⟩
    change (0 : ℤ) • P + g x = g x
    simp

lemma index_pow_range {n : ℕ} (hn : n ≠ 0) :
    (powMonoidHom (α := v.place.Completionˣ) n).range.index =
      n * (p ^ padicValNat p n)^v.val.deg * Nat.card (rootsOfUnity n v.place.Completion) := by
  obtain ⟨i,hi,hf⟩ := v.exists_lattice
  have ha : Function.Injective (fun x : ℤ × (Fin v.val.deg → ℤ_[p]) => n • x) :=
    nsmul_right_injective hn
  have h := nsmul_index_of_finite_coker n ha i hi hf
  rw [nsmul_index_prod, nsmul_index_int, nsmul_index_pi_const,
    nsmul_index_padicInt p hn, Fintype.card_fin] at h
  exact h

end PPlace

namespace FinPlace
variable (w : FinPlace K)

lemma index_pow_range {n : ℕ} (hn : n ≠ 0) :
    (powMonoidHom (α := w.place.Completionˣ) n).range.index =
      n * (w.resPrime.val ^ padicValNat w.resPrime.val n)^w.deg *
        Nat.card (rootsOfUnity n w.place.Completion) :=
  letI : Fact w.resPrime.val.Prime := ⟨w.resPrime.property⟩
  (show PPlace K w.resPrime.val from ⟨w,rfl⟩).index_pow_range hn

end FinPlace
end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_CFT_LocalIndex
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instDiscreteTopologySubtypeMemAddSubgroupPrincipal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instSecondCountableTopology _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instDiscreteTopologySubtypeMemSubgroupRangeUnitsDiag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instSecondCountableTopology _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalInertia _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsAddHaarMeasureCompletionDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.SUnits.finite _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instSecondCountableTopologyUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Adele.algebraMap_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_diag _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_single _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Adele.smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.apply_diag _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.coe_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_div _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_mul _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_pow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_zpow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.norm_coe_component _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.orderOf_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_twist _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.block_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.block_packs _root_.OAI.NumberTheory.Transcendence.Arith.Idele.classMap_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.count_ideal _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.diag_apply_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.diag_mem_restricted _root_.OAI.NumberTheory.Transcendence.Arith.Idele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.extend_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.extend_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.ideal_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.map_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_single _root_.OAI.NumberTheory.Transcendence.Arith.Idele.normMap_id _root_.OAI.NumberTheory.Transcendence.Arith.Idele.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.norm_completionEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_ratEquiv _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.ratEquiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subgroup_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subring_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Place.psi_ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.subgroup_inf _root_.OAI.NumberTheory.Transcendence.Arith.Place.subring_inf _root_.OAI.NumberTheory.Transcendence.Arith.comap_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.fin_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.inf_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces _root_.OAI.NumberTheory.Transcendence.Artin.mem_above
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Non-archimedean local norm index by Herbrand

For completions of a Galois extension of number fields at a finite place, if
the decomposition group is cyclic then the norm subgroup has index equal
to the local degree.

Using exp and a normal basis, we obtain a finite-index lattice which is the
direct product of a regular module and a copy of ℤ. So the result follows
from the cyclic-module calculation in Herbrand.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT

open Function Filter Topology Set
open scoped Classical

section

lemma field_index_ne_zero {L : Type*} [NormedField L] [ProperSpace L]
    (U : Subgroup Lˣ) (ho : IsOpen (U : Set Lˣ))
    (u : Lˣ) (hu : u ∈ U) (hn : 1 < ‖(u : L)‖) :
    U.index ≠ 0 := by
  let V : Set Lˣ := {x | ‖(x : L)‖ ∈ Icc 1 ‖(u : L)‖}
  have hc : IsCompact V := by
    have e : Units.val '' V = {x : L | ‖x‖ ∈ Icc 1 ‖(u : L)‖} := by
      ext x
      constructor
      · rintro ⟨_,h,rfl⟩; exact h
      · exact fun h ↦ ⟨Units.mk0 x (norm_pos_iff.mp (zero_lt_one.trans_le h.1)), h, rfl⟩
    rw [Units.isEmbedding_val₀.isCompact_iff, e]
    exact (isCompact_closedBall (0 : L) ‖(u : L)‖).of_isClosed_subset
      (isClosed_Icc.preimage continuous_norm)
      (fun _ h ↦ mem_closedBall_zero_iff.mpr h.2)
  let f := QuotientGroup.mk' U
  have := QuotientGroup.discreteTopology_iff.mpr ho
  have : Finite (Lˣ ⧸ U) := by
    have hf : Continuous f := QuotientGroup.continuous_mk
    refine finite_univ_iff.mp ((hc.image hf).finite_of_discrete.subset (fun x _ ↦ ?_))
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective U x
    obtain ⟨n,h₁,h₂⟩ := exists_mem_Ico_zpow (norm_pos_iff.mpr x.ne_zero) hn
    have hp := zero_lt_one.trans hn
    refine ⟨x / u^n, ?_, ?_⟩
    · simp only [V, mem_ofPred_eq, Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val,
        norm_div, norm_zpow]
      rw [zpow_add₀ hp.ne', zpow_one, mul_comm] at h₂
      exact ⟨(one_le_div (zpow_pos hp _)).mpr h₁, (div_le_iff₀ (zpow_pos hp _)).mpr h₂.le⟩
    · have : f u = 1 := (QuotientGroup.eq_one_iff _).mpr hu
      rw [map_div, map_zpow, this, one_zpow, div_one]
  exact (show Nat.card (Lˣ ⧸ U) ≠ 0 from Nat.card_pos.ne')

open MAction

section

variable (K L : Type) [NontriviallyNormedField K] [NontriviallyNormedField L]
  [NormedAlgebra K L] [FiniteDimensional K L] [IsGalois K L]
  [IsCyclic Gal(L/K)] [ProperSpace L]

private lemma of_regular (A : Type) [CommGroup A]
    (j : (Gal(L/K) → A) →* Lˣ)
    (hi : Injective j) (ho : (j.range : Set Lˣ) ∈ 𝓝 1)
    (hn : ∀ x, ‖(j x : L)‖ = 1)
    (he : ∀ (g : Gal(L/K)) x, field K L g (j x) = j (perm _ _ A g x)) :
    (Units.map (Algebra.norm K (S := L))).range.index = Module.finrank K L := by
  obtain ⟨t,ht⟩ := NormedField.exists_one_lt_norm K
  let u : Lˣ := Units.mk0 (algebraMap K L t)
    ((map_ne_zero _).mpr (norm_pos_iff.mp (zero_lt_one.trans ht)))
  have hu : 1 < ‖(u : L)‖ := by simpa [u] using ht
  let f : ((Gal(L/K) → A) × Multiplicative ℤ) →* Lˣ :=
    MonoidHom.mk' (fun x ↦ j x.1 * u ^ x.2.toAdd) (by
      intros; simp [zpow_add, mul_mul_mul_comm])
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := Gal(L/K))
  obtain ⟨ha,hb⟩ := regular Gal(L/K) A hg
  rw [← field_h0,
    ← transfer _ _ hg (H90_prod _ _ ha (H90_Z g)) (field_H90 K L hg) f,
    h0_prod, hb, one_mul, h0_Z, ← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank]
  · refine (injective_iff_map_eq_one f).mpr ?_
    rintro ⟨x,n⟩ (e : j x * u ^ n.toAdd = 1)
    have hz : n = 1 := by
      apply Multiplicative.toAdd.injective
      apply (zpow_right_strictMono₀ hu).injective
      simpa [norm_mul, hn] using congrArg (fun y : Lˣ ↦ ‖(y : L)‖) e
    refine Prod.ext (hi ?_) hz
    simpa [hz] using e
  · refine field_index_ne_zero _ (f.range.isOpen_of_mem_nhds (g := 1) ?_) u
      ⟨(1, Multiplicative.ofAdd 1), by simp [f]⟩ hu
    refine mem_of_superset ho ?_
    rintro _ ⟨x,rfl⟩
    exact ⟨(x,1), by simp [f]⟩
  · rintro g ⟨x,n⟩
    have hfix : field K L g u = u := Units.ext (g.commutes t)
    change field K L g (j x * u ^ n.toAdd) = _
    rw [map_mul, map_zpow, hfix, he]
    rfl

lemma nonarch_index [CompleteSpace K]
    (hu : ∀ x y : K, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    (f : L → Lˣ) (r : ℝ) (hr : 0 < r)
    (hf : ∀ x y, ‖x‖ < r → ‖y‖ < r → f (x+y) = f x * f y)
    (hi : InjOn f (Metric.ball 0 r))
    (ho : ∀ t > 0, f '' Metric.ball 0 t ∈ 𝓝 1)
    (hn : ∀ x, ‖x‖ < r → ‖(f x : L)‖ = 1)
    (he : ∀ (g : Gal(L/K)) x, ‖x‖ < r → g (f x) = (f (g x) : L)) :
    (Units.map (Algebra.norm K (S := L))).range.index = Module.finrank K L := by
  let b := IsGalois.normalBasis K L
  let e := b.equivFun.symm.toContinuousLinearEquiv
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp (e.continuous.continuousAt (x := 0)
    (by rw [map_zero]; exact Metric.ball_mem_nhds _ hr))
  let A : AddSubgroup K :=
    { carrier := {x | ‖x‖ < δ}
      add_mem' hx hy := (hu _ _).trans_lt (max_lt hx hy)
      zero_mem' := by simp [hδ]
      neg_mem' := by simp }
  let val (x : Gal(L/K) → Multiplicative A) : Gal(L/K) → K :=
    fun g ↦ (x g).toAdd
  have hv (x) : ‖e (val x)‖ < r := by
    rw [← mem_ball_zero_iff]
    apply h
    rw [mem_ball_zero_iff, pi_norm_lt_iff hδ]
    exact fun g ↦ (x g).toAdd.property
  let j := MonoidHom.mk' (fun x ↦ f (e (val x))) (by
    intro x y
    rw [← hf _ _ (hv x) (hv y), ← map_add]; rfl)
  refine of_regular K L _ j ?_ ?_ (fun x ↦ hn _ (hv x)) ?_
  · intro x y hxy
    have w := e.injective
      (hi (mem_ball_zero_iff.mpr (hv x)) (mem_ball_zero_iff.mpr (hv y)) hxy)
    exact funext (fun g ↦ Multiplicative.toAdd.injective (Subtype.ext (congrFun w g)))
  · obtain ⟨t,ht,hsub⟩ := Metric.mem_nhds_iff.mp
      (e.symm.continuous.continuousAt (x := 0) (by rw [map_zero]; exact Metric.ball_mem_nhds _ hδ))
    refine mem_of_superset (ho t ht) ?_
    rintro _ ⟨y,hy,rfl⟩
    have hy' := hsub hy
    rw [mem_preimage, mem_ball_zero_iff, pi_norm_lt_iff hδ] at hy'
    exact ⟨fun g ↦ Multiplicative.ofAdd ⟨_,hy' g⟩, congrArg f (e.apply_symm_apply y)⟩
  · intro g x
    have m (a) : g (b a) = b (g*a) := by
      unfold b
      rw [IsGalois.normalBasis_apply a, IsGalois.normalBasis_apply (g*a)]
      rfl
    have w : g (e (val x)) = e (val (perm _ _ _ g x)) := by
      change g (b.equivFun.symm _) = b.equivFun.symm _
      rw [b.equivFun_symm_apply, b.equivFun_symm_apply, map_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun a ↦ by simp [val, m, perm_apply])
    apply Units.ext
    change g (f (e (val x))) = _
    rw [he g _ (hv x), w]
    rfl

end

open Place

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
  {v : FinPlace K} {w : FinPlace L}

/-- Local norms at finite places form an open subgroup. -/
lemma open_fin_norm {i : K →+* L} (h : (fin w).comap i = fin v) :
    IsOpen ((normMap h).range : Set (fin v).Completionˣ) := by
  have ho : IsOpen ((powMonoidHom (α := (fin v).Completionˣ) ((fin w).relDeg i)).range :
      Set (fin v).Completionˣ) :=
    v.isOpen_pow_range ((fin w).relDeg_pos i).ne'
  refine Subgroup.isOpen_mono ?_ ho
  rintro _ ⟨x,rfl⟩
  exact ⟨mapUnits h x, normMap_mapUnits h x⟩

variable [Algebra K L] [IsGalois K L]

lemma index_fin_norm
    (h : (fin w).comap (algebraMap K L) = fin v)
    [IsCyclic (MulAction.stabilizer Gal(L/K) (fin w))] :
    (normMap h).range.index = (fin w).relDeg (algebraMap K L) := by
  let := mapAlgebra _ h
  have := mapAlgebra_finite _ h
  have := mapAlgebra_isGalois h
  obtain ⟨f,r,hr,hf,hi,ho,he⟩ := w.exists_small_equivariant_exp
  have : IsCyclic Gal((fin w).Completion/(fin v).Completion) :=
    isCyclic_of_surjective _ (stabilizerEquiv h).surjective
  rw [← finrank_eq h]
  refine nonarch_index _ _ IsUltrametricDist.norm_add_le_max f r hr hf hi ho
    (fun x hx ↦ (he x hx (RingHom.id _) isometry_id).2) ?_
  intro g x hx
  obtain ⟨a,rfl⟩ := (stabilizerEquiv h).surjective g
  exact (he x hx _ (map_isometry _ (stabilizer_comap a))).1

open Subgroup

lemma norm_iff_unram_of_isCyclic
    (h : (fin w).comap (algebraMap K L) = fin v)
    [IsCyclic (MulAction.stabilizer Gal(L/K) (fin w))]
    (he : w.relE (algebraMap K L) = 1) (x : (fin v).Completionˣ) :
    x ∈ (normMap h).range ↔ (w.relF (algebraMap K L) : ℤ) ∣ v.ord x := by
  let f := w.relF (algebraMap K L)
  let H := (powMonoidHom f).range.comap v.ordHom
  have mem (y) : y ∈ H ↔ (f : ℤ) ∣ v.ord y := by
    change (∃ z : ℤ, f • z = v.ord y) ↔ _
    simp [dvd_def, @eq_comm _ _ (v.ord y)]
  have hle : (normMap h).range ≤ H := by
    rintro _ ⟨y,rfl⟩
    rw [mem, FinPlace.ord_normMap]
    exact dvd_mul_right _ _
  have hs : Surjective v.ordHom := fun x ↦ v.ord_surjective x.toAdd
  have hr := relIndex_mul_index hle
  rw [index_fin_norm, FinPlace.relDeg_fin, he, one_mul,
    index_comap_of_surjective _ hs, index_pow_Z] at hr
  have hge : H ≤ (normMap h).range := by
    rw [← relIndex_eq_one]
    exact mul_right_cancel₀ (w.relF_pos (algebraMap K L)).ne'
      (hr.trans (one_mul _).symm)
  rw [le_antisymm hle hge]
  exact mem _

end
end OAI.NumberTheory.Transcendence.Arith.CFT
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Place_Unramified
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instDiscreteTopologySubtypeMemAddSubgroupPrincipal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instSecondCountableTopology _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instDiscreteTopologySubtypeMemSubgroupRangeUnitsDiag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instSecondCountableTopology _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsAddHaarMeasureCompletionDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.SUnits.finite _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSecondCountableTopologyUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_twist _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Idele.count_ideal _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subgroup_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subring_fin _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.fin_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces _root_.OAI.NumberTheory.Transcendence.Artin.mem_above
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Cyclicity of unramified decomposition groups -/

section
noncomputable section

open NumberField Function MulAction
open scoped Pointwise

namespace OAI.NumberTheory.Transcendence.Arith.FinPlace
open Place

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

variable (K) (w : FinPlace L)

open Polynomial in
lemma card_le_of_pow_self {F : Type*} [CommRing F] [IsDomain F] [Finite F] {n : ℕ}
    (hn : 1 < n) (h : ∀ x : F, x ^ n = x) : Nat.card F ≤ n := by
  let := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card]
  by_contra! hc
  have hp : (X ^ n - X : Polynomial F).natDegree = n := by
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    rwa [natDegree_X_pow, natDegree_X]
  rw [eq_zero_of_natDegree_lt_card_of_eval_eq_zero (X ^ n - X) (injective_id (α := F))
    (by simp [h]) (by rwa [hp]), natDegree_zero] at hp
  omega

local instance fintResInst : Finite (𝓞 L ⧸ w.asIdeal) := by
  have h : 0 < w.asIdeal.absNorm := by
    rw [absNorm_eq]; exact pow_pos w.resPrime.property.pos _
  exact (Nat.card_pos_iff.mp (show 0 < Nat.card (𝓞 L ⧸ w.asIdeal) from h)).2

set_option backward.isDefEq.respectTransparency.types false in
lemma exists_isArithFrobAt : ∃ g : Gal(L/K), IsArithFrobAt (𝓞 K) g w.asIdeal := by
  let invariant := Algebra.isInvariant_of_isGalois (𝓞 K) K L (𝓞 L)
  let : Algebra.IsInvariant (𝓞 K) (𝓞 L) Gal(L/K) := ⟨fun b hb =>
    invariant.1 b fun g => by
      apply RingOfIntegers.coe_injective
      exact (algebraMap_galRestrict_apply (𝓞 K) g b).trans
        (congrArg (fun z : 𝓞 L => (z : L)) (hb g))⟩
  exact IsArithFrobAt.exists_of_isInvariant ..

variable {K w} {g : Gal(L/K)}

set_option backward.isDefEq.respectTransparency.types false in
omit [NumberField K] [IsGalois K L] in
lemma mem_stabilizer_of_isArithFrobAt (hg : IsArithFrobAt (𝓞 K) g w.asIdeal) :
    g ∈ stabilizer Gal(L/K) (fin w) := by
  rw [mem_stabilizer_iff, smul_fin]
  congr 1
  apply IsDedekindDomain.HeightOneSpectrum.ext
  rw [asIdeal_smul]
  exact hg.mem_stabilizer

set_option backward.isDefEq.respectTransparency.types false in
omit [IsGalois K L] in
lemma relF_le_of_isArithFrobAt (hg : IsArithFrobAt (𝓞 K) g w.asIdeal) :
    w.relF (algebraMap K L) ≤ orderOf g := by
  let v := w.comap (algebraMap K L)
  let q := v.asIdeal.absNorm
  have hq : 1 < q := by
    rw [show q = _ from v.absNorm_eq]
    exact one_lt_pow₀ v.resPrime.property.one_lt v.f_pos.ne'
  let f := Ideal.Quotient.mk w.asIdeal
  have key (n : ℕ) (x : 𝓞 L) : f (g ^ n • x) = f x ^ (q ^ n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_smul, pow_succ q, pow_mul, ← ih]
      exact hg.mk_apply _
  apply (pow_right_strictMono₀ hq).le_iff_le.mp
  rw [show q ^ w.relF (algebraMap K L) = Nat.card (𝓞 L ⧸ w.asIdeal) from
    (absNorm_relF (v := v) (w := w) rfl).symm]
  apply card_le_of_pow_self (one_lt_pow₀ hq (orderOf_pos g).ne')
  intro x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  change f y ^ _ = f y
  rw [← key, pow_orderOf_eq_one, one_smul]

set_option backward.isDefEq.respectTransparency.types false in
lemma stabilizer_of_isArithFrobAt (he : w.relE (algebraMap K L) = 1)
    (hg : IsArithFrobAt (𝓞 K) g w.asIdeal) :
    stabilizer Gal(L/K) (fin w) = Subgroup.zpowers g := by
  symm
  refine Subgroup.eq_of_le_of_card_ge (by
    rw [Subgroup.zpowers_le]
    exact mem_stabilizer_of_isArithFrobAt hg) ?_
  rw [card_stabilizer, relDeg_fin, he, one_mul, Nat.card_zpowers]
  exact relF_le_of_isArithFrobAt hg

lemma isCyclic_stabilizer (he : w.relE (algebraMap K L) = 1) :
    IsCyclic (stabilizer Gal(L/K) (fin w)) := by
  obtain ⟨g,hg⟩ := exists_isArithFrobAt K w
  rw [stabilizer_of_isArithFrobAt he hg]
  infer_instance

end OAI.NumberTheory.Transcendence.Arith.FinPlace
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_CFT_Lower
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsAddHaarMeasureCompletionDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Adele.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_diag _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_single _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.apply_diag _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.coe_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_div _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_mul _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_pow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_zpow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.div_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.inv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.mul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.norm_coe_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.norm_coe_component _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.one_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.orderOf_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.prod_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.twist_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_single _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.norm_completionEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Place.psi_ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces _root_.OAI.NumberTheory.Transcendence.Artin.mem_above
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Lower bound on cyclic norm index

For cyclic L/K and a sufficiently large finite set of primes S, the S-units
satisfy Hilbert 90. Thus the S-unit norm index is determined by the underlying
rational representation, and we evaluate it using Dirichlet's theorem. The
idele norm index inequality then reduces to the local index calculation.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT

open MAction Place Filter Function
open scoped Classical

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsGalois K L] {s : Set Nat.Primes}

private lemma abv_descend (hs : s.Finite) (hc : Idele.Clears K s)
    (he : ∀ w : FinPlace L, w.resPrime ∉ s → w.relE (algebraMap K L) = 1)
    (x : Lˣ)
    (hx : ∀ (g : Gal(L/K)) (w : FinPlace L), w.resPrime ∉ s →
      w.abv x = w.abv (g x)) :
    ∃ a : Kˣ, ∀ w : FinPlace L, w.resPrime ∉ s →
      w.abv x = w.abv (algebraMap K L a) := by
  have lift (v : FinPlace K) :
      ∃ u : (fin v).Completionˣ, v.resPrime ∉ s →
        ∀ w : FinPlace L, w.comap (algebraMap K L) = v → w.abv x = ‖u.val‖ := by
    obtain ⟨w,rfl⟩ := FinPlace.comap_surjective (algebraMap K L) v
    obtain ⟨a,ha⟩ := (w.comap (algebraMap K L)).exists_norm_eq_step_zpow
      ((w.valuation L x).log)
    refine ⟨Units.mk0 a (norm_pos_iff.mp (by rw [ha]; exact zpow_pos (FinPlace.step_pos _) _)),
      ?_⟩
    intro hw z hz
    rw [FinPlace.resPrime_comap] at hw
    obtain ⟨g,rfl⟩ := FinPlace.exists_smul hz.symm
    change _ = ‖a‖
    rw [FinPlace.abv_smul, ← hx g.symm w hw, ha, ← FinPlace.step_pow_relE rfl, he w hw, pow_one]
    exact w.abv_eq_step x.ne_zero
  choose u hu using lift
  let U (v : Place K) : v.Completionˣ := match v with
    | .inf _ => 1
    | .fin v => u v
  have hU : ∀ᶠ v in cofinite, U v ∈ v.subgroup := by
    have hf : ∀ᶠ w : Place L in cofinite, w.abv x = 1 := hasFiniteMulSupport x.ne_zero
    rw [eventually_iff_fin] at hf ⊢
    filter_upwards [eventually_iff_fin.mp (places_finite (K := K) hs).eventually_cofinite_notMem,
      FinPlace.eventually_above (algebraMap K L) hf] with v hv h
    obtain ⟨w⟩ := (inferInstance : Nonempty (FinPlace.Above (algebraMap K L) v))
    exact (mem_subgroup _ _).mpr fun _ ↦ (hu v hv _ w.property).symm.trans (h w)
  obtain ⟨y,hy,a,h⟩ := hc.factor ⟨U,hU⟩
  refine ⟨a, fun w hw ↦ ?_⟩
  let v := w.comap (algebraMap K L)
  have hv : v.resPrime ∉ s := by simpa [v] using hw
  have e₁ := (mem_subgroup (fin v) _).mp (Idele.mem_level.mp hy _ hv) (by simp)
  have e₂ : u v = y (fin v) * Idele.diag a (fin v) :=
    congrArg (fun x : Idele K ↦ x (fin v)) h
  rw [hu v hv w rfl, e₂, Units.val_mul, norm_mul, e₁, one_mul, Idele.diag_apply_val,
    Place.norm_algebraMap]
  exact FinPlace.abv_comap _ _ _

omit [IsGalois K L] in
private lemma N_sun_val (x : SUnits L s) :
    ((sun K L s).N x).val = (field K L).N x.val := by
  rw [N_apply, N_apply]
  exact map_prod (SUnits L s).subtype _ _

private lemma h0_sun :
    (sun K L s).h0 = (SUnits.norm (S := s) (L := L) K).range.index := by
  let i := SUnits.map (S := s) (algebraMap K L)
  refine h0_eq _ i ?_ ?_ _ ?_
  · intro a b h
    exact Subtype.ext (Units.map_injective (algebraMap K L).injective
      (congrArg Subtype.val h))
  · apply le_antisymm
    · rintro _ ⟨a,rfl⟩ g
      exact Subtype.ext (Units.ext (g.commutes _))
    intro x hx
    have : x.val ∈ (field K L).fixed := fun g ↦ congrArg Subtype.val (hx g)
    rw [field_fixed] at this
    obtain ⟨a,ha⟩ := this
    exact ⟨⟨a,(map_mem_SUnits _ _).mp (ha.symm ▸ x.property)⟩, Subtype.ext ha⟩
  · intro x
    apply Subtype.ext
    rw [N_sun_val, field_N]
    rfl

private lemma H90_sun (hs : s.Finite) (hc : Idele.Clears K s)
    (he : ∀ w : FinPlace L, w.resPrime ∉ s → w.relE (algebraMap K L) = 1)
    [IsCyclic Gal(L/K)] {g : Gal(L/K)} (hg : ∀ a, a ∈ Subgroup.zpowers g) :
    (sun K L s).H90 g := by
  intro y (hy : (sun K L s).N y = 1)
  have : y.val ∈ (field K L).N.ker := by
    rw [MonoidHom.mem_ker, ← N_sun_val, hy]; rfl
  obtain ⟨x,hx⟩ := field_H90 K L hg this
  have e (w : FinPlace L) (hw : w.resPrime ∉ s) : w.abv x = w.abv (g x) := by
    have h := y.property w hw
    rw [← hx, D_apply, Units.val_div_eq_div_val, map_div₀,
      div_eq_one_iff_eq (w.abv.pos (Units.ne_zero _)).ne'] at h
    exact h
  have ex (a : Gal(L/K)) (w : FinPlace L) (hw : w.resPrime ∉ s) :
      w.abv x = w.abv (a x) := by
    obtain ⟨n,rfl⟩ := mem_powers_iff_mem_zpowers.mpr (hg a)
    change _ = w.abv ((g ^ n) x)
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih]
      have := e (w.comap (g ^ n : Gal(L/K)).toAlgHom.toRingHom) (by simp [hw])
      rw [FinPlace.abv_comap, FinPlace.abv_comap] at this
      exact this
  obtain ⟨a,ha⟩ := abv_descend hs hc he x ex
  let b := Units.map (algebraMap K L).toMonoidHom a
  have hb : field K L g b = b := Units.ext (g.commutes _)
  have hm : x / b ∈ SUnits L s := by
    intro w hw
    rw [Units.val_div_eq_div_val, map_div₀, div_eq_one_iff_eq (w.abv.pos b.ne_zero).ne']
    exact ha w hw
  refine ⟨⟨x / b, hm⟩, Subtype.ext ?_⟩
  change (field K L).D g (x / b) = _
  rw [map_div, hx, D_apply, hb, div_self', div_one]

attribute [local instance] placeAction

section

variable [Fintype (places L s)]

private lemma embed_injective : Injective (embed (L := L) (s := s)) :=
  SUnits.augmented_injective (K := L) (S := s)

private lemma embed_index : (embed (L := L) (s := s)).range.index ≠ 0 := by
  have : Finite (_ ⧸ (embed (L := L) (s := s)).range) :=
    SUnits.augmented_cokernel_finite (K := L) (S := s)
  exact (Nat.card_pos (α := _ ⧸ (embed (L := L) (s := s)).range)).ne'

private lemma embed_apply (x : places L s → Multiplicative ℤ) :
    embed x = (∏ w, SUnits.family w ^ (x w).toAdd, ∏ w, x w) := by
  simp [embed, SUnits.augmented_apply]

omit [IsGalois K L] [NumberField K] in
private lemma embed_equiv (g : Gal(L/K)) (x : places L s → Multiplicative ℤ) :
    MAction.prod (sun K L s) (Z Gal(L/K)) g (embed x) =
      embed (perm _ _ _ g x) := by
  rw [embed_apply, embed_apply]
  apply Prod.ext
  · change sun K L s g (∏ w, _) = ∏ w, _
    rw [map_prod]
    refine Fintype.prod_equiv (MulAction.toPerm g) _ _ (fun w ↦ ?_)
    rw [perm_apply, MulAction.toPerm_apply, inv_smul_smul, map_zpow]
    congr 1
    exact SUnits.family_equivariant g.toRingEquiv (comap_smul_self g w.val)
  · exact Fintype.prod_equiv (MulAction.toPerm g) _ _ (fun w ↦ by
      rw [perm_apply, MulAction.toPerm_apply, inv_smul_smul])

end

/-- The S-unit norm index formula, assuming S contains all ramification
and clears the base class group. -/
lemma index_sunits (hs : s.Finite) (hc : Idele.Clears K s)
    (he : ∀ w : FinPlace L, w.resPrime ∉ s → w.relE (algebraMap K L) = 1)
    [IsCyclic Gal(L/K)] [Fintype (places K s)]
    (z : ∀ v : places K s, Above (algebraMap K L) v.val) :
    (SUnits.norm (S := s) (L := L) K).range.index * Module.finrank K L =
      ∏ v, (z v).val.relDeg (algebraMap K L) := by
  let := (places_finite (K := L) hs).fintype
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := Gal(L/K))
  let b (w : places L s) : places K s :=
    ⟨_, (comap_mem_places (algebraMap K L) _).mpr w.property⟩
  let r (v : places K s) : places L s :=
    ⟨(z v).val, (comap_mem_places (algebraMap K L) _).mp (by
      rw [(z v).property]; exact v.property)⟩
  have ho (w) : ∃ a : Gal(L/K), a • w = r (b w) := by
    obtain ⟨a,ha⟩ := Place.exists_smul (z (b w)).property.symm
    exact ⟨a,Subtype.ext ha⟩
  have hd (v) : (z v).val.relDeg (algebraMap K L) =
      Nat.card (MulAction.stabilizer Gal(L/K) (r v)) := by
    have e : MulAction.stabilizer Gal(L/K) (r v) = MulAction.stabilizer Gal(L/K) (z v).val :=
      Subgroup.ext (fun _ ↦ Subtype.ext_iff)
    rw [e, Place.card_stabilizer]
  obtain ⟨ha,hb⟩ := herbrand_perm (Multiplicative ℤ) hg b r
    (fun a w ↦ Subtype.ext (comap_smul a w.val)) (fun v ↦ Subtype.ext (z v).property)
    ho _ hd (fun _ ↦ pow_left_injective (relDeg_pos _ _).ne')
  have transfer_eq := transfer _ _ hg ha
    (H90_prod _ _ (H90_sun hs hc he hg) (H90_Z g)) embed embed_injective embed_index embed_equiv
  rw [hb, h0_prod, h0_sun, h0_Z, ← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank] at transfer_eq
  simpa [index_pow_Z] using transfer_eq.symm

lemma mem_norm_id (x : Idele K) :
    x ∈ (Idele.normMap (algebraMap K L)).range ↔
    ∀ v w (h : (w : Place L).comap (algebraMap K L) = v),
      x v ∈ (Place.normMap h).range := by
  constructor
  · rintro ⟨y,rfl⟩ v w h
    rw [Idele.normMap_apply]
    refine prod_mem (fun z _ ↦ ?_)
    rw [Place.range_normMap_eq h z.property]
    exact ⟨_, rfl⟩
  intro hx
  have hv (v : Place K) : ∃ y : Idele L,
      Idele.normMap (algebraMap K L) y v = x v ∧
      (x v ∈ v.subgroup → ∀ w, y w ∈ w.subgroup) := by
    obtain ⟨z⟩ := (inferInstance : Nonempty (Above (algebraMap K L) v))
    obtain ⟨a,ha⟩ := hx _ _ z.property
    refine ⟨Idele.single z.val a, ?_, fun h w ↦ ?_⟩
    · rw [Idele.normMap_single z.property, Idele.single_same, ha]
    · obtain rfl | hw := eq_or_ne w z.val
      · rwa [Idele.single_same, ← Place.normMap_mem z.property, ha]
      rw [Idele.single_ne hw]; exact one_mem _
  choose y hy hmem using hv
  refine ⟨⟨fun w ↦ y (w.comap (algebraMap K L)) w, ?_⟩, Idele.ext (fun v ↦ ?_)⟩
  · filter_upwards [(Place.tendsto_comap (algebraMap K L)).eventually x.2] with w hw
    exact hmem _ hw _
  erw [← hy v, Idele.normMap_apply, Idele.normMap_apply]
  exact Finset.prod_congr rfl (fun z _ ↦
    congrArg (fun t ↦ normMap z.property (y t z.val)) z.property)

open Subgroup

-- As in Mathlib Subgroup.index_pi, with dependent fibers.
lemma index_pi_dep {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Group (A i)]
    (H : ∀ i, Subgroup (A i)) :
    (Subgroup.pi Set.univ H).index = ∏ i, (H i).index := by
  simp only [index, ← Nat.card_pi]
  apply Nat.card_congr
  refine Equiv.trans ?_ (Setoid.piQuotientEquiv _).symm
  apply Quotient.congrRight
  intro x y
  rw [QuotientGroup.leftRel_pi]

omit [IsGalois K L] in
private lemma diag_norm (x : Lˣ) :
    Idele.normMap (algebraMap K L) (Idele.diag x) =
      Idele.diag (Units.map (Algebra.norm K) x) :=
  Idele.ext (fun v ↦ prod_normMap v x)

private lemma global_index [IsCyclic Gal(L/K)] (hs : s.Finite)
    (hc : Idele.Clears K s) (hc' : Idele.Clears L s)
    (he : ∀ w : FinPlace L, w.resPrime ∉ s → w.relE (algebraMap K L) = 1)
    (z : ∀ v, Above (algebraMap K L) v)
    (U : ∀ v : Place K, Subgroup v.Completionˣ)
    (hu : (Idele.normMap (algebraMap K L)).range = Idele.box U)
    (hi : ∀ v, (U v).index = (z v).val.relDeg (algebraMap K L))
    (ho : ∀ v ∉ places K s, v.subgroup ≤ U v) :
    let k := ((Idele.diag (K := K)).range ⊔
      (Idele.normMap (algebraMap K L)).range).index
    k ≠ 0 ∧ Module.finrank K L ∣ k := by
  let H := (Idele.normMap (algebraMap K L)).range ⊓ Idele.restricted K s
  have hrepl : Idele.diag.range ⊔ (Idele.normMap (algebraMap K L)).range =
      H ⊔ Idele.diag.range := by
    rw [sup_comm]
    refine le_antisymm (sup_le ?_ le_sup_right) (sup_le_sup inf_le_left le_rfl)
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,hy,a,rfl⟩ := hc'.factor x
    rw [map_mul, diag_norm]
    exact mul_mem (mem_sup_left ⟨⟨_,rfl⟩, Idele.normMap_mem_restricted _ hy⟩)
      (mem_sup_right ⟨_,rfl⟩)
  have ht : Idele.tail (places K s) ≤ H := by
    intro x hx
    refine ⟨?_, (Idele.mem_tail.mp hx).1⟩
    rw [hu]
    apply Idele.mem_box.mpr
    obtain ⟨h₁,h₂⟩ := Idele.mem_tail_iff.mp hx
    intro v
    by_cases hv : v ∈ places K s
    · rw [h₂ v hv]; exact one_mem _
    exact ho v hv (h₁ v)
  have hf := places_finite (K := K) hs
  let V := Subgroup.pi Set.univ (fun v : places K s ↦ U v.val)
  have hp : H.comap (Idele.packs _ hf) = V := by
    ext x
    rw [Subgroup.mem_comap, show H = Idele.box U ⊓ Idele.restricted K s from by rw [← hu],
      Subgroup.mem_inf, and_iff_left (Idele.packs_mem_level _ x), Idele.mem_box]
    constructor
    · intro h v _
      specialize h v.val
      rwa [Idele.packs_of_mem _ _ v.property] at h
    · intro h v
      by_cases hv : v ∈ places K s
      · rw [Idele.packs_of_mem _ _ hv]
        exact h ⟨_,hv⟩ trivial
      · rw [Idele.packs_of_notMem _ _ hv]
        exact one_mem _
  rw [hrepl, hc.ray_index hs ht inf_le_right, hp]
  let D := (Idele.block (places K s)).comp Idele.diag
  let W := (SUnits K s).map D
  let j := D.comp (SUnits K s).subtype
  have hW : j.range = W := by
    simp [j, W, MonoidHom.range_comp]
  have hd : V.relIndex W ∣ (SUnits.norm (S := s) (L := L) K).range.index := by
    rw [← hW, ← index_comap]
    apply index_dvd_of_le
    rintro _ ⟨a,rfl⟩ v _
    have : Idele.diag (SUnits.norm K a).val ∈ Idele.box U := by
      rw [← hu]
      exact ⟨_, diag_norm a.val⟩
    exact (Idele.mem_box.mp this) v.val
  let := hf.fintype
  have hv : V.index = ∏ v : places K s, (z v.val).val.relDeg (algebraMap K L) := by
    simp [V, index_pi_dep, hi]
  have e := relIndex_mul_index (show V ≤ V ⊔ W from le_sup_left)
  rw [relIndex_sup_left, hv] at e
  have nz : V.relIndex W ≠ 0 ∧ (V ⊔ W).index ≠ 0 :=
    mul_ne_zero_iff.mp (e.symm ▸ Finset.prod_ne_zero_iff.mpr (fun _ _ ↦ (relDeg_pos _ _).ne'))
  refine ⟨nz.2, ?_⟩
  change _ ∣ (V ⊔ W).index
  apply (mul_dvd_mul_iff_left nz.1).mp
  rw [e, ← index_sunits hs hc he (fun v ↦ z v.val)]
  exact mul_dvd_mul_right hd _

/-- Assembly from local inputs. -/
lemma lower_of_local
    (open_local : ∀ v w (h : (w : Place L).comap (algebraMap K L) = v),
      IsOpen ((normMap h).range : Set v.Completionˣ))
    (index_local : ∀ v w (h : (w : Place L).comap (algebraMap K L) = v)
      [IsCyclic (MulAction.stabilizer Gal(L/K) w)],
      (normMap h).range.index = w.relDeg (algebraMap K L))
    (units_unram : ∀ (v : FinPlace K) (w : FinPlace L)
      (h : (fin w).comap (algebraMap K L) = fin v),
      w.relE (algebraMap K L) = 1 →
      (fin v).subgroup ≤ (normMap h).range)
    (ck : ∃ s : Set Nat.Primes, s.Finite ∧ Idele.Clears K s)
    (cl : ∃ s : Set Nat.Primes, s.Finite ∧ Idele.Clears L s) :
    NormBoundAt K L := by
  obtain ⟨k,hfk,hck⟩ := ck
  obtain ⟨l,hfl,hcl⟩ := cl
  let r := {w : FinPlace L | w.relE (algebraMap K L) ≠ 1}
  have hr : r.Finite := FinPlace.eventually_relE _
  let s := k ∪ l ∪ FinPlace.resPrime '' r
  have hs := (hfk.union hfl).union (hr.image FinPlace.resPrime)
  have he (w : FinPlace L) (hw : w.resPrime ∉ s) : w.relE (algebraMap K L) = 1 :=
    by_contra fun h ↦ hw (.inr ⟨w,h,rfl⟩)
  let z (v) : Above (algebraMap K L) v := Classical.ofNonempty
  let U v := (normMap (z v).property).range
  have hu : (Idele.normMap (algebraMap K L)).range = Idele.box U := by
    ext x
    rw [mem_norm_id, Idele.mem_box]
    refine ⟨fun h v ↦ h _ _ (z v).property, fun h v w hv ↦ ?_⟩
    rw [range_normMap_eq hv (z v).property]
    exact h v
  have ho (v) (hv : v ∉ places K s) : v.subgroup ≤ U v := by
    obtain (_|v) := v
    · exact (hv trivial).elim
    unfold U
    obtain ⟨w,hw⟩ := FinPlace.comap_surjective (algebraMap K L) v
    rw [range_normMap_eq (z (fin v)).property (FinPlace.over hw)]
    refine units_unram _ _ _ (he w ?_)
    rw [← FinPlace.resPrime_comap (algebraMap K L), hw]
    exact hv
  refine ⟨?_, mem_norm_id, ?_, index_local⟩
  · rw [hu]
    exact Idele.isOpen_box (fun v ↦ open_local _ _ _)
      ((places_finite hs).eventually_cofinite_notMem.mono ho)
  intro _
  exact global_index hs (hck.mono (fun _ h ↦ .inl (.inl h)))
    (hcl.mono (fun _ h ↦ .inl (.inr h))) he z U hu (fun v ↦ index_local _ _ _) ho


theorem NormBound.assemblyStep : NormBound := by
  intro K L _ _ _ _ _ _
  refine lower_of_local ?_ ?_ ?_ (Idele.exists_clears K) (Idele.exists_clears L)
  · rintro v (w|w) h <;> subst v
    · exact Infinity.isOpen_range_normMap rfl
    · exact open_fin_norm rfl
  · rintro v (w|w) h inst <;> subst v
    · exact Infinity.index_range_normMap rfl
    · exact index_fin_norm rfl
  · intro v w h he x hx
    have := FinPlace.isCyclic_stabilizer he
    rw [norm_iff_unram_of_isCyclic h he x, Idele.mem_subgroup_ord.mpr hx]
    exact dvd_zero _

end OAI.NumberTheory.Transcendence.Arith.CFT
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_CFT_Field
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Emb.Stage.instNumberFieldSubtypeMemIntermediateFieldRatField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCompactSpaceSubtypeGQpMemSubgroupLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCompactSpaceSubtypeMemValuationSubringIntegersOfProperSpace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteDimensionalPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteIndexGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsGaloisPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalInertia _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The field cut out by a character
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT

namespace Char


variable {K L : IntermediateField ℚ ℂ} [NumberField K] (χ : Char (GK K))

lemma finrank_H : Module.finrank K χ.H = orderOf χ := by
  rw [χ.orderOf_eq χ.finiteIndex_ker, ← χ.GKrel_H]
  exact (index_GKrel χ.le_H).symm

lemma onH_injective : Function.Injective χ.onH := by
  refine (injective_iff_map_eq_one χ.onH).mpr fun s => ?_
  obtain ⟨g, rfl⟩ := restrictRel_surjective χ.le_H s
  rw [onH_restrictRel, ← MonoidHom.mem_ker, ker_restrictRel, GKrel_H]
  exact id

instance instIsCyclicAlgEquivSubtypeComplexMemIntermediateFieldRatH : IsCyclic Gal(χ.H/K) :=
  isCyclic_of_injective_ringHom χ.onH χ.onH_injective

lemma baseChange_H [NumberField L] (h : K ≤ L) :
    (GalChar.baseChange χ h).H = L ⊔ χ.H := by
  have hker : GKrel L (L ⊔ χ.H) = (GalChar.baseChange χ h).ker := by
    rw [GKrel_sup, GKrel_self, top_inf_eq]
    ext g
    change Subgroup.inclusion (GK_antitone h) g ∈ GKrel K χ.H ↔ _
    rw [GKrel_H]
    rfl
  exact le_antisymm (((GalChar.baseChange χ h).H_le_iff le_sup_left).mpr hker.le)
    ((GKrel_le_iff (GalChar.baseChange χ h).le_H).mp (by rw [hker, GKrel_H]))

end Char
end OAI.NumberTheory.Transcendence.Arith.CFT
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Shared_ModCyc
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instFunLikeSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsCyclicAlgEquivSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instMonoidHomClassSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCompactSpaceSubtypeGQpMemSubgroupLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteDimensionalPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteIndexGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsGaloisPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalInertia _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.coe_toMonoidHom _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.coe_toUnits _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.comp_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.div_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.inv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.ker_toUnits _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.ker_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.mul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onH_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onRel_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.one_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.prod_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.restrict_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.twist_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.cycChar_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.GalChar.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.apply_diag _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.coe_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.div_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.inv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.mul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.norm_coe_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.norm_coe_component _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.one_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.prod_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.twist_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeHom_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixedField_localGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixingSubgroup_localField _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.mem_localInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.norm_completionEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.apply_archConj _root_.OAI.NumberTheory.Transcendence.Arith.archConjK_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_one _root_.OAI.NumberTheory.Transcendence.Arith.coe_archConjK _root_.OAI.NumberTheory.Transcendence.Arith.coe_conjQ _root_.OAI.NumberTheory.Transcendence.Arith.conjQ_mul_self _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.dim_res _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.res_refl _root_.OAI.NumberTheory.Transcendence.Artin.res_res _root_.OAI.NumberTheory.Transcendence.GKEquiv_apply _root_.OAI.NumberTheory.Transcendence.GK_apply_inclAlg _root_.OAI.NumberTheory.Transcendence.GKrel_self _root_.OAI.NumberTheory.Transcendence.GalLift.coe_pull _root_.OAI.NumberTheory.Transcendence.coe_inclAlg _root_.OAI.NumberTheory.Transcendence.coe_restrictRel _root_.OAI.NumberTheory.Transcendence.galRelEquiv_mk _root_.OAI.NumberTheory.Transcendence.inclAlg_restrictRel _root_.OAI.NumberTheory.Transcendence.ker_restrictRel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite cyclotomic characters

We package standard roots of unity `tateRoot n` and additive characters `tateChar n` in
the field `qbar`, and the finite cyclotomic character `modCyc n` of `GQ`.
At n=0 the definitions give the trivial roots and characters.
-/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence

open Complex
open scoped Real

theorem tateChar_natCast (n a : ℕ) :
    tateChar n (a : ZMod n) = tateRoot n ^ a := by
  simpa using (tateChar n).map_nsmul_eq_pow a 1

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_ArchCyc
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instFunLikeSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsCyclicAlgEquivSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instMonoidHomClassSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCompactSpaceSubtypeGQpMemSubgroupLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteDimensionalPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteIndexGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsGaloisPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalInertia _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.coe_toMonoidHom _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.coe_toUnits _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.comp_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.div_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.inv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.ker_toUnits _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.ker_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.mul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onH_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onRel_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.one_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.prod_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.restrict_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.twist_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.cycChar_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.GalChar.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.apply_diag _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.coe_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.div_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.inv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.mul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.norm_coe_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.norm_coe_component _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.one_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.prod_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.twist_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeHom_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixedField_localGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixingSubgroup_localField _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.mem_localInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.norm_completionEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.dim_res _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.res_refl _root_.OAI.NumberTheory.Transcendence.Artin.res_res _root_.OAI.NumberTheory.Transcendence.GKEquiv_apply _root_.OAI.NumberTheory.Transcendence.GK_apply_inclAlg _root_.OAI.NumberTheory.Transcendence.GKrel_self _root_.OAI.NumberTheory.Transcendence.GalLift.coe_pull _root_.OAI.NumberTheory.Transcendence.coe_inclAlg _root_.OAI.NumberTheory.Transcendence.coe_restrictRel _root_.OAI.NumberTheory.Transcendence.galRelEquiv_mk _root_.OAI.NumberTheory.Transcendence.inclAlg_restrictRel _root_.OAI.NumberTheory.Transcendence.ker_restrictRel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cyclotomic character on complex conjugations
-/

section

namespace OAI.NumberTheory.Transcendence.Arith

lemma modCyc_conjQ (n : ℕ) [NeZero n] :
    modCyc n conjQ = -1 := by
  apply Units.ext
  apply injective_tateChar
  rw [← gal_tateRoot, Units.val_neg, Units.val_one,
    show (-1:ZMod n) = ((-1:ℤ):ZMod n) by simp]
  apply Subtype.ext
  rw [coe_conjQ, coe_tateChar_intCast, coe_tateRoot, ← Complex.exp_conj]
  simp [map_ofNat]

lemma modCyc_archConj (n : ℕ) [NeZero n] (g : GQ) :
    modCyc n (archConj g) = -1 := by
  rw [archConj, map_mul, map_mul, map_inv, mul_comm _ (modCyc n conjQ),
    mul_assoc, inv_mul_cancel, mul_one, modCyc_conjQ]

end OAI.NumberTheory.Transcendence.Arith
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_CFT_NormCharacter
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.instFactPrimeQ _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsAddHaarMeasureCompletionDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.SUnits.finite _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Adele.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_diag _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_single _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.cycChar_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_single _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Place.psi_ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.dim_res _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.mem_above _root_.OAI.NumberTheory.Transcendence.Artin.res_refl _root_.OAI.NumberTheory.Transcendence.Artin.res_res _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Characters trivial on norms from a cyclic field

Prove uniqueness on the Galois side, by the lower norm bound
(which precludes a cyclic extension splitting almost everywhere).
The upper bound therefore controls all Hecke characters trivial on
norms whenever there's at least one match for a faithful character.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT

open Filter NumberField Place Local

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]

lemma inc_over (h : K ≤ L) {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) :
    Place.comap (inc h) (fin (finPlace L ι)) = fin (finPlace K ι) :=
  FinPlace.over (comap_finPlace ι h)

lemma relF_of_frob (h : K ≤ L) {p : ℕ} [Fact p.Prime] {ι : qbar →+* Qpbar p}
    {g : GK K} (hg : IsGeoFrobK K ι g⁻¹) (hm : (g : GQ) ∈ GK L) :
    (finPlace L ι).relF (inc h) = 1 := by
  have he := hg.resDeg_eq h (inv_mem hm)
  have hv : FinPlace.comap (inc h) (finPlace L ι) = finPlace K ι := comap_finPlace ι h
  rw [resDeg_eq_f, resDeg_eq_f, FinPlace.f_eq hv] at he
  exact (mul_eq_left₀ (finPlace K ι).f_pos.ne').mp he

lemma Match.trivial_left (lo : NormBound) {χ : GalChar K} (h : Match χ 1) : χ = 1 := by
  have hb := lo K χ.H
  suffices he : Idele.diag.range ⊔ (Idele.normMap (algebraMap K χ.H)).range = ⊤ by
    have := hb.index.2
    rwa [he, Subgroup.index_top, Nat.dvd_one, χ.finrank_H, orderOf_eq_one_iff] at this
  apply Idele.eq_top_of_uniformizers (Subgroup.isOpen_mono le_sup_right hb.isOpen) le_sup_left
  rw [match_iff_frobMatch] at h
  rw [eventually_finPlace]
  filter_upwards [h] with p hp ι
  specialize hp ι
  obtain ⟨g,hg⟩ := exists_inverse_frob K ι
  have hm : g ∈ GKrel K χ.H := by
    rw [Char.GKrel_H, Char.mem_ker, hp g hg _ (finPlace K ι).ord_uniformizer]
    simp
  refine ⟨normMap (inc_over χ.le_H ι) (finPlace χ.H ι).uniformizer, ?_,
    Subgroup.mem_sup_right ?_⟩
  · rw [FinPlace.ord_normMap, relF_of_frob χ.le_H hg hm]; simp
  · exact ⟨_,Idele.normMap_single (inc_over χ.le_H ι) _⟩

lemma Match.eq_left {χ χ' : GalChar K} {ψ} (h : Match χ ψ) (h' : Match χ' ψ)
    (lo : NormBound) : χ = χ' :=
  div_eq_one.mp ((div_self' ψ ▸ h.div h').trivial_left lo)

lemma Match.order_eq {χ : GalChar K} {ψ} (h : Match χ ψ) (lo : NormBound) :
    _root_.orderOf χ = _root_.orderOf ψ := by
  apply Nat.dvd_antisymm <;> apply orderOf_dvd_of_pow_eq_one
  · exact (pow_orderOf_eq_one ψ ▸ h.pow (_root_.orderOf ψ)).trivial_left lo
  · exact (pow_orderOf_eq_one χ ▸ h.pow (_root_.orderOf χ)).eq_right Match.one

namespace Descent

variable {χ : GalChar K} {ψ η : Hecke K}

lemma mem_ann :
    ψ ∈ ann χ ↔ ψ.baseChange (inc χ.le_H) = 1 := by
  rw [ann, Hecke.mem_ann, norms, sup_le_iff, and_iff_right ψ.le_ker_diag,
    Hecke.baseChange_eq_one]

lemma matched_mem (h : Match χ ψ) : ψ ∈ ann χ :=
  mem_ann.mpr ((ψ.baseChange_eq_one _).mpr (h.trivial_norm _ χ.GKrel_H.le))

lemma ann_baseChange (h : ψ ∈ ann χ) (hL : K ≤ L) :
    ψ.baseChange (inc hL) ∈ ann (χ.baseChange hL) := by
  have hl : χ.H ≤ (χ.baseChange hL).H := by rw [Char.baseChange_H]; exact le_sup_right
  rw [mem_ann, ← Hecke.baseChange_comp,
    show (inc (χ.baseChange hL).le_H).comp (inc hL) = (inc hl).comp (inc χ.le_H) from rfl,
    Hecke.baseChange_comp, mem_ann.mp h]
  exact map_one (Hecke.baseChangeHom _)

lemma Counts.assemblyStep (lo : NormBound) (hi : UpperNorm) : Counts := ⟨lo,hi⟩

variable [Counts]

lemma ann_card (χ : GalChar K) : Nat.card (ann χ) = orderOf χ := by
  have hb := Counts.lo K χ.H
  have hi : (norms χ).index ≤ _ := Counts.hi K χ.H hb.isOpen
  have : (norms χ).FiniteIndex := ⟨hb.index.1⟩
  have ho : IsOpen ((norms χ) : Set (Idele K)) := Subgroup.isOpen_mono le_sup_right hb.isOpen
  rw [ann, Hecke.card_ann ho le_sup_left, ← Char.finrank_H]
  exact hi.antisymm (Nat.le_of_dvd (Nat.pos_of_ne_zero hb.index.1) hb.index.2)

lemma finite_ann (χ : GalChar K) : Finite (ann χ) :=
  (Nat.card_pos_iff.mp ((ann_card χ).symm ▸ χ.orderOf_pos)).2

lemma exists_match_pow (hψ : ψ ∈ ann χ) (h : Match χ η) :
    ∃ k : ℕ, Match (χ ^ k) ψ := by
  have := finite_ann χ
  let e : ann χ := ⟨η,matched_mem h⟩
  have he : orderOf e = Nat.card (ann χ) := by
    rw [ann_card, ← orderOf_injective (ann χ).subtype (ann χ).subtype_injective]
    exact (h.order_eq Counts.lo).symm
  have hall : Subgroup.zpowers e = ⊤ := Subgroup.eq_top_of_card_eq _ (by rwa [Nat.card_zpowers])
  obtain ⟨n,hn⟩ := mem_powers_iff_mem_zpowers.mpr
    (hall.ge (Subgroup.mem_top ⟨ψ,hψ⟩))
  rw [← show η ^ n = ψ from congrArg Subtype.val hn]
  exact ⟨n,h.pow n⟩

end Descent
end OAI.NumberTheory.Transcendence.Arith.CFT
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Local_CycloBasis
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cyclotomic powers in an unramified norm

At prime power level, we get the expected minimal polynomial
(over an extension still having p as uniformizer), trace
vanishing, and sharp bounds in the power basis. No completeness
required.
-/

section

namespace IsPrimitiveRoot

open Polynomial

variable {K L : Type*} [NormedField K] [NormedField L] [IsUltrametricDist L] {ζ η : L}
variable {p n : ℕ} [hp : Fact p.Prime]

omit [IsUltrametricDist L] in
lemma norm_is_one (h : IsPrimitiveRoot ζ n) (hn : n ≠ 0) : ‖ζ‖ = 1 := by
  apply pow_left_inj₀ (norm_nonneg _) zero_le_one hn |>.mp
  rw [← norm_pow, h.pow_eq_one, one_pow, norm_one]

lemma ultra_sub_one_le [NeZero n] (h : IsPrimitiveRoot ζ n) (hη : η ^ n = 1) :
    ‖η - 1‖ ≤ ‖ζ - 1‖ := by
  obtain ⟨i,_,rfl⟩ := h.eq_pow_of_pow_eq_one hη
  rw [← geom_sum_mul, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
      (fun j _ => by rw [norm_pow, h.norm_is_one (NeZero.ne _), one_pow]))

theorem ultra_norm_sub_one_pow (h : IsPrimitiveRoot ζ (p ^ (n+1))) :
    ‖ζ - 1‖ ^ Nat.totient (p ^ (n+1)) = ‖(p : L)‖ := by
  classical
  rw [← eval_one_cyclotomic_prime_pow n, cyclotomic_eq_prod_X_sub_primitiveRoots h,
    eval_prod, norm_prod, ← h.card_primitiveRoots, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun η hη => ?_
  rw [eval_sub, eval_X, eval_C, norm_sub_rev 1]
  have hη' := isPrimitiveRoot_of_mem_primitiveRoots hη
  exact le_antisymm (hη'.ultra_sub_one_le h.pow_eq_one) (h.ultra_sub_one_le hη'.pow_eq_one)

end IsPrimitiveRoot

namespace OAI.NumberTheory.Transcendence.Ultrametric

open Polynomial

variable {K L : Type*} [NormedField K] [NormedField L] [IsUltrametricDist L]
variable [NormedAlgebra K L]
variable {q : ℝ} (hq : 1 < q)
  (hd : ∀ x : K, x ≠ 0 → ∃ m : ℤ, ‖x‖ = q ^ m)

include hq hd

lemma discrete_scale_le {x y : K} (h : ‖x‖ < ‖y‖) :
    ‖x‖ * q ≤ ‖y‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  obtain ⟨a, ha⟩ := hd x hx
  obtain ⟨b, hb⟩ := hd y (norm_pos_iff.mp ((norm_nonneg _).trans_lt h))
  rw [ha,hb] at h ⊢
  rw [← zpow_add_one₀ (zero_lt_one.trans hq).ne', zpow_le_zpow_iff_right₀ hq]
  exact (zpow_lt_zpow_iff_right₀ hq).mp h

variable {π : L} {d : ℕ} (hd₀ : 0 < d) (he : ‖π‖^d = q⁻¹)
include hd₀ he

omit hd [IsUltrametricDist L] in
private lemma size (i : ℕ) (hi : i < d) :
    0 < ‖π‖ ∧ ‖π‖ < 1 ∧ q⁻¹ < ‖π‖ ^ i := by
  have hπ₀ : 0 < ‖π‖ := by
    apply lt_of_le_of_ne (norm_nonneg _)
    intro h
    apply (inv_pos.mpr (zero_lt_one.trans hq)).ne
    rw [← he, ← h, zero_pow hd₀.ne']
  have hπ₁ : ‖π‖ < 1 := by
    by_contra! h
    exact (inv_lt_one_of_one_lt₀ hq).not_ge (he ▸ one_le_pow₀ h)
  exact ⟨hπ₀,hπ₁,he ▸ pow_lt_pow_right_of_lt_one₀ hπ₀ hπ₁ hi⟩

omit [NormedAlgebra K L] [IsUltrametricDist L] in
private lemma apart (x y : K) (hx : x ≠ 0)
    {i j : ℕ} (hij : i < j) (hj : j < d) :
    ‖x‖ * ‖π‖^i ≠ ‖y‖ * ‖π‖^j := by
  obtain ⟨h₀,h₁,h₂⟩ := size hq hd₀ he j hj
  rcases lt_or_ge ‖x‖ ‖y‖ with h | h
  · refine ne_of_lt ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ h₀.le h₁.le)).trans_lt ?_)
    refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left h₂ ((norm_nonneg _).trans_lt h))
    rw [← div_eq_mul_inv, le_div_iff₀ (zero_lt_one.trans hq)]
    exact discrete_scale_le hq hd h
  · exact ne_of_gt (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h
      (pow_lt_pow_right_of_lt_one₀ h₀ h₁ hij) (pow_nonneg h₀.le _) (norm_pos_iff.mpr hx))

/-- A uniformizer root gives orthogonal powers. -/
lemma norm_term_le_norm_aeval (f : K[X]) (hf : f.natDegree < d) (i : ℕ) :
    ‖f.coeff i‖ * ‖π‖^i ≤ ‖aeval π f‖ := by
  rcases eq_or_ne (f.coeff i) 0 with hi | hi
  · simp [hi]
  have hii := mem_support_iff.mpr hi
  rw [aeval_def, eval₂_eq_sum, sum_def,
    IsUltrametricDist.norm_sum_eq_sup'_of_pairwise_ne ⟨i,hii⟩]
  · simp_rw [norm_mul, norm_algebraMap', norm_pow]
    exact Finset.le_sup' (f := fun j => ‖f.coeff j‖ * ‖π‖^j) hii
  · intro j hj k hk hjk
    simp only [norm_mul, norm_algebraMap', norm_pow]
    rcases hjk.lt_or_gt with h|h
    · exact apart hq hd hd₀ he _ _ (mem_support_iff.mp hj) h
        ((le_natDegree_of_mem_supp k hk).trans_lt hf)
    · exact (apart hq hd hd₀ he _ _ (mem_support_iff.mp hk) h
        ((le_natDegree_of_mem_supp j hj).trans_lt hf)).symm

lemma norm_coeff_lt (f : K[X]) (hf : f.natDegree < d) (i : ℕ) (hi : f.coeff i ≠ 0) :
    ‖f.coeff i‖ < ‖aeval π f‖ * q := by
  have hii := (le_natDegree_of_mem_supp i (mem_support_iff.mpr hi)).trans_lt hf
  rw [← div_lt_iff₀ (zero_lt_one.trans hq), div_eq_mul_inv]
  exact (mul_lt_mul_of_pos_left (size hq hd₀ he i hii).2.2 (norm_pos_iff.mpr hi)).trans_le
    (norm_term_le_norm_aeval hq hd hd₀ he f hf i)

end OAI.NumberTheory.Transcendence.Ultrametric

namespace IsPrimitiveRoot

open OAI.NumberTheory.Transcendence.Ultrametric Polynomial

variable {K L : Type*} [NormedField K] [NormedField L] [NormedAlgebra K L]
variable [IsUltrametricDist K] [IsUltrametricDist L]

private lemma exists_coeff_taylor (g : K[X]) (i : ℕ) :
    ∃ j, ‖(taylor (-1) g).coeff i‖ ≤ ‖g.coeff j‖ := by
  rw [taylor_coeff, eval_eq_sum_range]
  obtain ⟨j,_,hj⟩ := IsUltrametricDist.exists_norm_finsetSum_le
    (Finset.range ((hasseDeriv i g).natDegree + 1))
    (fun j => (hasseDeriv i g).coeff j * (-1)^j)
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one, hasseDeriv_coeff, norm_mul] at hj
  exact ⟨_, hj.trans (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _))⟩

variable {p n : ℕ} [hp : Fact p.Prime]
variable {ζ : L} (h : IsPrimitiveRoot ζ (p^(n+1)))
  (hpn : ‖(p : K)‖ = (p : ℝ)⁻¹)
  (hd : ∀ x : K, x ≠ 0 → ∃ m : ℤ, ‖x‖ = (p : ℝ)^m)

include h hpn hd

theorem ultra_norm_coeff_lt (f : K[X]) (hf : f.natDegree < Nat.totient (p^(n+1)))
    (i : ℕ) (hi : f.coeff i ≠ 0) :
    ‖f.coeff i‖ < ‖aeval ζ f‖ * p := by
  obtain ⟨j, hj⟩ := exists_coeff_taylor (taylor 1 f) i
  simp only [taylor_taylor, neg_add_cancel, taylor_zero] at hj
  have e : ‖ζ - 1‖^Nat.totient (p^(n+1)) = (p : ℝ)⁻¹ := by
    rw [h.ultra_norm_sub_one_pow, ← map_natCast (algebraMap K L), norm_algebraMap', hpn]
  refine hj.trans_lt ?_
  have ht := norm_coeff_lt (by exact_mod_cast hp.1.one_lt) hd
    (Nat.totient_pos.mpr (pow_pos hp.1.pos _)) e (taylor 1 f) (by rwa [natDegree_taylor]) j
    (norm_pos_iff.mp ((norm_pos_iff.mpr hi).trans_le hj))
  simpa [taylor_apply, aeval_comp] using ht

omit [IsUltrametricDist K] [IsUltrametricDist L] hpn hd in
private theorem cyclo_zero : aeval ζ (cyclotomic (p^(n+1)) K) = 0 := by
  rw [aeval_def, ← eval_map, map_cyclotomic]
  exact h.isRoot_cyclotomic (pow_pos hp.1.pos _)

theorem ultra_minpoly : minpoly K ζ = cyclotomic (p^(n+1)) K := by
  have he := cyclo_zero (K := K) h
  have hm := cyclotomic.monic (p^(n+1)) K
  have hm' := minpoly.monic (show IsIntegral K ζ from ⟨_,hm,he⟩)
  refine (eq_of_monic_of_dvd_of_natDegree_le hm' hm (minpoly.dvd _ _ he) ?_).symm
  rw [natDegree_cyclotomic]
  by_contra! hb
  have := h.ultra_norm_coeff_lt hpn hd _ hb _ (hm'.coeff_natDegree ▸ one_ne_zero)
  simp [hm'.coeff_natDegree, minpoly.aeval] at this
  exact this.not_ge zero_le_one

open IntermediateField

end IsPrimitiveRoot
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Local_Unramified
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Unramified extensions

For an intermediate field, lying in the inertia-fixed field is equivalent
to having all nonzero norms in integral powers of p. For finite extensions
it is equivalent to having degree equal to the residue degree.

We also discuss Frobenius on roots of unity, the maximal unramified
extension (including its completion), and monogenicity.

See headers `Local.Basic`, `Local.Action` for scoped instances.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local

open IntermediateField IsLocalRing Filter
open scoped Topology


variable {p : ℕ} [Fact p.Prime]

/-! ### Roots of unity -/

namespace IsGeoFrob

variable {g : GQp p} {q : ℕ}

theorem inv_apply (hg : IsGeoFrob g q) (x : Qpbar p) (hx : ‖x‖ ≤ 1) :
    ‖g⁻¹ x - x ^ q‖ < 1 := by
  rw [norm_sub_rev]
  simpa using hg (g⁻¹ x) (by simpa)

theorem root (hg : IsGeoFrob g q) {x : Qpbar p} {n : ℕ}
    (hn : ¬ p ∣ n) (hx : x ^ n = 1) : g⁻¹ x = x ^ q :=
  eq_of_pow_eq_one hn (by rw [← map_pow, hx, map_one])
    (by rw [pow_right_comm, hx, one_pow])
    (hg.inv_apply x (norm_one_of_pow_one hx (fun h => hn (h.symm ▸ dvd_zero p))).le)

end IsGeoFrob

/-! ### Monogenicity -/

/-! ### Unramified norm characterization -/

variable {F : IntermediateField ℚ_[p] (Qpbar p)}

theorem le_unram_iff :
    F ≤ unram p ↔ inertia p ≤ F.fixingSubgroup :=
  IntermediateField.le_iff_le ..

theorem le_unram_iff_finrank_res [FiniteDimensional ℚ_[p] F] :
    F ≤ unram p ↔ Module.finrank (res ℚ_[p]) (res F) = Module.finrank ℚ_[p] F := by
  rw [le_unram_iff, ← Subgroup.relIndex_eq_one, ← relIndex_inertia_mul_finrank,
    eq_comm (b := _ * _), mul_eq_right₀ Module.finrank_pos.ne']

variable (p) in
theorem unramNorm_unram : UnramNorm p (unram p) := by
  intro x hx
  let F := ℚ_[p]⟮(x : Qpbar p)⟯
  have le : F ≤ unram p := adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr x.prop)
  have : FiniteDimensional ℚ_[p] F :=
    adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic _).isIntegral
  have h := unramNorm_of_finrank_res (le_unram_iff_finrank_res.mp le)
  let y : F := ⟨x, mem_adjoin_simple_self ℚ_[p] (x : Qpbar p)⟩
  change ∃ n : ℤ, ‖y‖ = _
  exact h y (fun he => hx (Subtype.ext (congrArg (fun z : F => z.val) he)))

/-! ### Galois -/

/-! ### Residue fields -/

/-! ### DVRs -/

/-! ### Frobenius on unramified integers -/

end OAI.NumberTheory.Transcendence.Arith.Local
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Local_ModCyc
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instFunLikeSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsCyclicAlgEquivSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instMonoidHomClassSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.coe_toMonoidHom _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.coe_toUnits _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.comp_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.div_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.inv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.ker_toUnits _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.ker_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.mul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onH_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onRel_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.one_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.prod_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.restrict_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.twist_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.cycChar_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.GalChar.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.apply_diag _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.coe_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.div_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.inv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.mul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.norm_coe_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.norm_coe_component _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.one_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.prod_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.twist_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeHom_apply _root_.OAI.NumberTheory.Transcendence.Arith.apply_archConj _root_.OAI.NumberTheory.Transcendence.Arith.archConjK_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_one _root_.OAI.NumberTheory.Transcendence.Arith.coe_archConjK _root_.OAI.NumberTheory.Transcendence.Arith.coe_conjQ _root_.OAI.NumberTheory.Transcendence.Arith.conjQ_mul_self _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.dim_res _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.res_refl _root_.OAI.NumberTheory.Transcendence.Artin.res_res _root_.OAI.NumberTheory.Transcendence.GKEquiv_apply _root_.OAI.NumberTheory.Transcendence.GK_apply_inclAlg _root_.OAI.NumberTheory.Transcendence.GKrel_self _root_.OAI.NumberTheory.Transcendence.GalLift.coe_pull _root_.OAI.NumberTheory.Transcendence.coe_inclAlg _root_.OAI.NumberTheory.Transcendence.coe_restrictRel _root_.OAI.NumberTheory.Transcendence.galRelEquiv_mk _root_.OAI.NumberTheory.Transcendence.inclAlg_restrictRel _root_.OAI.NumberTheory.Transcendence.ker_restrictRel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Complete splitting and cyclotomic characters

This file relates complete splitting to Galois groups and embeddings;
computes cyclotomic characters on Frobenius and inertia; and proves
surjectivity results, including for the p-adic character on local inertia.
See headers of `Local.Basic` and `Local.Action` for scoped instances.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local

open IntermediateField Filter
open scoped Topology

variable {p : ℕ} [Fact p.Prime]

/-! ### Complete splitting -/

/-! ### Global cyclotomic characters -/

theorem modCyc_eq_iff {n : ℕ} [NeZero n] {z : qbar} (hz : IsPrimitiveRoot z n)
    (σ : GQ) (u : (ZMod n)ˣ) :
    modCyc n σ = u ↔ σ z = z ^ u.val.val := by
  rw [modCyc_spec σ hz.pow_eq_one]
  refine ⟨fun h => by rw [h], fun h => ?_⟩
  exact Units.ext (ZMod.val_injective _ (hz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h))

/-! ### Inertia surjectivity at p -/

theorem exists_inertia_of_primitive {n : ℕ} {x y : Qpbar p}
    (hx : IsPrimitiveRoot x (p ^ n)) (hy : IsPrimitiveRoot y (p ^ n)) :
    ∃ g ∈ inertia p, g x = y := by
  cases n with
  | zero =>
      have hx' : x = 1 := by simpa using hx.pow_eq_one
      have hy' : y = 1 := by simpa using hy.pow_eq_one
      exact ⟨1, one_mem _, hx'.trans hy'.symm⟩
  | succ n =>
      have hn := norm_p p (unram p)
      have hd := unramNorm_unram p
      have h : IsConjRoot (unram p) y x :=
        (hy.ultra_minpoly hn hd).trans (hx.ultra_minpoly hn hd).symm
      obtain ⟨g, hg⟩ := h.exists_algEquiv
      refine ⟨g.restrictScalars ℚ_[p], ?_, hg⟩
      rw [← fixingSubgroup_unram, IntermediateField.mem_fixingSubgroup_iff]
      exact fun z hz => g.commutes ⟨z, hz⟩

variable (ι : qbar →+* Qpbar p)

theorem modCyc_inertia_surjective (n : ℕ) (u : (ZMod (p ^ n))ˣ) :
    ∃ g ∈ inertia p, modCyc (p ^ n) (resQ ι g) = u := by
  have hz := isPrimitiveRoot_tateRoot (p ^ n)
  have hz' := hz.map_of_injective ι.injective
  obtain ⟨g, hg, he⟩ := exists_inertia_of_primitive hz'
    (hz'.pow_of_coprime _ (ZMod.val_coe_unit_coprime u))
  refine ⟨g, hg, (modCyc_eq_iff hz ..).mpr (ι.injective ?_)⟩
  rw [resQ_apply, he, map_pow]

theorem modCyc_inertia_prime_surjective (u : (ZMod p)ˣ) :
    ∃ g ∈ inertia p, modCyc p (resQ ι g) = u := by
  have h := modCyc_inertia_surjective ι 1
  rw [pow_one] at h
  exact h u

instance inertiaCompactSpace : CompactSpace (inertia p) :=
  isCompact_iff_compactSpace.mp (isClosed_inertia p).isCompact

variable (p)

variable {p}

/-! ### Evaluation away from p -/

namespace IsGeoFrob

variable {q : ℕ} {g : GQp p} {n : ℕ}

theorem modCyc_inv (hg : IsGeoFrob g q) (hn : ¬ p ∣ n) :
    (modCyc n (resQ ι (g⁻¹))).val = q := by
  have : NeZero n := ⟨by rintro rfl; exact hn (dvd_zero _)⟩
  apply injective_tateChar
  rw [← gal_tateRoot, tateChar_natCast]
  apply ι.injective
  rw [resQ_apply, map_pow]
  exact hg.root hn (by rw [← map_pow, tateRoot_pow, map_one])

theorem modCyc_mul (hg : IsGeoFrob g q) (hn : ¬ p ∣ n) :
    (modCyc n (resQ ι g)).val * q = 1 := by
  rw [← hg.modCyc_inv ι hn, map_inv, map_inv]
  exact Units.mul_inv _

end IsGeoFrob

theorem modCyc_inertia {g : GQp p} (hg : g ∈ inertia p)
    {n : ℕ} (hn : ¬ p ∣ n) : modCyc n (resQ ι g) = 1 :=
  Units.ext (by simpa using (isGeoFrob_one.mpr hg).modCyc_mul ι hn)

variable {ι} {K : IntermediateField ℚ ℂ}

namespace IsGeoFrobK

variable {σ : GK K} {n : ℕ}

theorem modCyc_inv (h : IsGeoFrobK K ι σ) (hn : ¬ p ∣ n) :
    (modCyc n ((σ : GQ)⁻¹)).val = resCard K ι := by
  obtain ⟨g, hg, he⟩ := h
  rw [← he, ← map_inv]
  exact hg.2.modCyc_inv ι hn

end IsGeoFrobK

/-! ### Kernels -/

end OAI.NumberTheory.Transcendence.Arith.Local
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_CFT_Twisting
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.instFactPrimeQ _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsAddHaarMeasureCompletionDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.SUnits.finite _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Adele.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_diag _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_single _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_single _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Place.psi_ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.dim_res _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.mem_above _root_.OAI.NumberTheory.Transcendence.Artin.res_refl _root_.OAI.NumberTheory.Transcendence.Artin.res_res
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Auxiliary cyclotomic characters
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT.Descent

open Filter NumberField Place Local

section

variable (K : IntermediateField ℚ ℂ)
variable {m : ℕ} (φ : (ZMod m)ˣ →* qbar)

variable [NumberField K] [NeZero m]

lemma exists_cycChar [CycloAux] : ∃ ψ : Hecke K, Match (cycChar K φ) ψ ∧
    (∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ m → ∀ ι : qbar →+* Qpbar p,
      FrobMatch (cycChar K φ) ψ ι) ∧
    ∀ g (h : archConj g ∈ GK K), ψ.parity (.mk (archEmb K g)) = cycChar K φ ⟨_,h⟩ := by
  obtain ⟨ψ,hf,ha⟩ := CycloAux.exists_cyclo K m φ
  have hs (p : ℕ) [Fact p.Prime] (hp : ¬ p ∣ m) (ι : qbar →+* Qpbar p) :
      FrobMatch (cycChar K φ) ψ ι := by
    intro g hg x hx
    rw [cycChar_apply]
    exact (hf _ (by rwa [resPrime_finPlace]) x hx _ (by
      simpa [resCard_eq_absNorm] using hg.modCyc_inv hp)).symm
  refine ⟨ψ, ?_, hs, fun g h => ?_⟩
  · have hp : ∀ᶠ p : Nat.Primes in cofinite, m < p.val := by
      apply (Set.finite_Iic m).preimage Subtype.val_injective.injOn |>.subset
      exact fun p (h : ¬ m < p.val) => not_lt.mp h
    filter_upwards [hp] with p hp using hs p.val (fun hd => hp.not_ge (Nat.le_of_dvd (NeZero.pos m) hd))
  · rw [cycChar_apply, ha]
    · simp only [modCyc_archConj]
    · exact (InfinitePlace.isReal_mk_iff ..).mpr ((archConj_mem_GK_iff ..).mp h)

end

private lemma order_test {q d : ℕ} (hq : 1 < q) (hd : 0 < d)
    (a : (ZMod (q^d - 1))ˣ) (ha : a.val = q) :
    orderOf a = d := by
  have he (m : ℕ) : a ^ m = 1 ↔ q^d - 1 ∣ q^m - 1 := by
    rw [Units.ext_iff, Units.val_pow_eq_pow_val, ha, Units.val_one,
      ← ZMod.natCast_eq_zero_iff, Nat.cast_sub (one_le_pow₀ hq.le), Nat.cast_pow, Nat.cast_one,
      sub_eq_zero]
  rw [orderOf_eq_iff hd]
  refine ⟨(he _).mpr dvd_rfl, fun m hm hm' h => ?_⟩
  have h1 : 1 < q^m := one_lt_pow₀ hq hm'.ne'
  have h2 := Nat.le_of_dvd (Nat.sub_pos_of_lt h1) ((he _).mp h)
  have h3 : q^m < q^d := pow_lt_pow_right₀ hq hm
  omega

variable {K : IntermediateField ℚ ℂ} [NumberField K] (χ : GalChar K)

lemma test_frob {p : ℕ} [Fact p.Prime] {ι : qbar →+* Qpbar p}
    {g : GK K} (hg : IsGeoFrobK K ι g⁻¹) :
    ∃ (m : ℕ) (_ : NeZero m) (φ : (ZMod m)ˣ →* qbar), ¬ p ∣ m ∧ cycChar K φ g = χ g := by
  let q := resCard K ι
  have he : q = p ^ resDeg K ι := resCard_eq_pow ..
  have hp := (Fact.out : p.Prime)
  have hq : 1 < q := he.symm ▸ one_lt_pow₀ hp.one_lt (resDeg_pos K ι).ne'
  let m := q^orderOf χ - 1
  have hqd := one_lt_pow₀ hq χ.orderOf_pos.ne'
  have : NeZero m := ⟨(Nat.sub_pos_of_lt hqd).ne'⟩
  have hm : ¬ p ∣ m := by
    have ha : p ∣ q := he.symm ▸ dvd_pow_self _ (resDeg_pos K ι).ne'
    intro hb
    exact hp.not_dvd_one ((Nat.dvd_add_right hb).mp
      ((Nat.sub_add_cancel hqd.le).symm ▸ dvd_pow ha χ.orderOf_pos.ne'))
  have ho : orderOf (modCyc m g) = orderOf χ :=
    order_test hq χ.orderOf_pos _ (by simpa using hg.modCyc_inv hm)
  obtain ⟨φ,hφ⟩ := exists_char_eq (modCyc m g) (z := χ g)
    (by rw [ho, ← Char.pow_apply, pow_orderOf_eq_one, Char.one_apply])
  exact ⟨m, inferInstance, φ, hm, hφ⟩

omit [NumberField K] in
lemma test_arch (g : GQ) (h : archConj g ∈ GK K) :
    ∃ φ : (ZMod 3)ˣ →* qbar, cycChar K φ ⟨_,h⟩ = χ ⟨_,h⟩ := by
  simp only [cycChar_apply, modCyc_archConj]
  apply exists_char_eq
  have he : orderOf (-1 : (ZMod 3)ˣ) = 2 :=
    orderOf_eq_prime (by decide) (by decide)
  rw [he, sq, ← map_mul, show (⟨_,h⟩ : GK K) * ⟨_,h⟩ = 1 from Subtype.ext (archConj_mul_self g),
    map_one]

private lemma rich_root (p : ℕ) [Fact p.Prime] :
    ∃ φ : (ZMod p)ˣ →* qbar, ∀ z : qbar, z ^ (p-1) = 1 → ∃ u, φ u = z := by
  obtain ⟨a,ha⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [Nat.card_units, Nat.card_eq_fintype_card, ZMod.card] at ha
  have : NeZero (p-1) := ⟨(Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt).ne'⟩
  have hr := isPrimitiveRoot_tateRoot (p-1)
  obtain ⟨φ,hφ⟩ := exists_char_eq a (z := tateRoot (p-1)) (by rw [ha,hr.pow_eq_one])
  refine ⟨φ, fun z hz => ?_⟩
  obtain ⟨i,_,hi⟩ := hr.eq_pow_of_pow_eq_one hz
  exact ⟨a ^ i, by rw [map_pow,hφ,hi]⟩

variable {m : ℕ} (φ : (ZMod m)ˣ →* qbar)

lemma mem_test (g : GK K) : (g : GQ) ∈ GK (test χ φ) ↔ cycChar K φ g = χ g := by
  rw [← mem_GKrel, test, Char.GKrel_H, Char.mem_ker, Char.div_apply,
    div_eq_one_iff_eq ((cycChar K φ).ne_zero _), eq_comm]

lemma base_test :
    χ.baseChange (le_test χ φ) = cycChar _ φ :=
  Char.ext fun g =>
    ((mem_test χ φ (Subgroup.inclusion (GK_antitone (le_test χ φ)) g)).mp g.prop).symm

lemma match_test [NeZero m] [CycloAux] : ∃ η, Match (χ.baseChange (le_test χ φ)) η :=
  base_test χ φ ▸ (exists_cycChar _ φ).imp fun _ h => h.1

lemma fresh [CycloAux] (M : IntermediateField ℚ ℂ) [NumberField M] :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (h : K ≤ L),
      (∃ η, Match (χ.baseChange h) η) ∧
      ∀ g : GK K, ∃ δ ∈ GKrel K M, g * δ ∈ GKrel K L ∧ χ (g * δ) = χ g := by
  have hi := (eventually_inertia_le χ.H).and (eventually_inertia_le M)
  obtain ⟨n,hn⟩ := ((eventually_cofinite.mp hi).image Subtype.val).bddAbove
  obtain ⟨p,hp,hpn,hd⟩ := Nat.exists_prime_gt_modEq_one n χ.orderOf_pos.ne'
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨φ,hφ⟩ := rich_root p
  refine ⟨_, inferInstance, le_test χ φ, match_test χ φ, fun g => ?_⟩
  have hil := of_not_not (fun h => hpn.not_ge (hn ⟨⟨p,hp⟩,h,rfl⟩))
  let ι : qbar →+* Qpbar p := Classical.arbitrary _
  obtain ⟨u,hu⟩ := hφ (χ g) (by
    rw [← Char.pow_apply, orderOf_dvd_iff_pow_eq_one.mp
      ((Nat.modEq_iff_dvd' hp.one_lt.le).mp hd.symm), Char.one_apply])
  obtain ⟨s,hs,he⟩ := modCyc_inertia_prime_surjective ι ((modCyc p g)⁻¹ * u)
  have hr := (mem_localGal χ.H ι).mp (hil.1 ι hs)
  let δ : GK K := ⟨_,GK_antitone χ.le_H hr⟩
  have hd' : χ δ = 1 := χ.GKrel_H.le (show δ ∈ GKrel K χ.H from hr)
  have hdg : χ (g * δ) = χ g := by rw [map_mul,hd',mul_one]
  refine ⟨δ,(mem_localGal M ι).mp (hil.2 ι hs),(mem_test χ φ (g * δ)).mpr ?_,hdg⟩
  rw [hdg,cycChar_apply,Subgroup.coe_mul,map_mul,show modCyc p δ = _ from he,
    mul_inv_cancel_left,hu]

end OAI.NumberTheory.Transcendence.Arith.CFT.Descent
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_CFT_Existence
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsAddHaarMeasureCompletionDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Adele.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_diag _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_single _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_single _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Place.psi_ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.dim_res _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.mem_above _root_.OAI.NumberTheory.Transcendence.Artin.res_refl _root_.OAI.NumberTheory.Transcendence.Artin.res_res
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local instance] OAI.starSubalgebraCommCStarAlgebra

/-!
# Existence theorem via the Kummer case

Assume K contains a primitive n'th root of unity. For sufficiently large
finite S the S-unit group mod n injects into the product of local groups
mod n (`Kummer.exists_detects`), and the cokernel computes the idèle ray
group mod n (unramified outside S). The product has order the square
of the mod-n S-unit group, so the ray group and the S-unit group have
the same order. The latter already yields ray characters via reciprocity
on Kummer characters; hence this is exhaustive.

Then we descend the existence property through a cyclic step. Galois
characters matching a base change are invariant and therefore extend.
Matching the extension leaves a Hecke twist trivial after base change,
handled by the weaker norm-subgroup result. Applying this along a tower
cutting out further characters of the cyclotomic image concludes.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.CFT.Kummer
open Place Idele Function NumberField
open scoped Classical

variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : Set Nat.Primes}
  {n : ℕ} [NeZero n] {ζ : K}

/-! ### Local counts -/

lemma powers_open (v : Place K) :
    IsOpen (powers v.Completionˣ n : Set v.Completionˣ) := by
  rcases v with v | v
  · exact Subgroup.isOpen_mono
      (fun x hx => Infinity.exists_pow v x hx (NeZero.ne n)) (Infinity.isOpen_ker_sign v)
  · exact v.isOpen_pow_range (NeZero.ne n)

lemma arch_count_real {v : InfinitePlace K} (hv : v.IsReal)
    (hζ : IsPrimitiveRoot ζ n) :
    (powers (Place.inf v).Completionˣ n).index = n := by
  have he : ∃ a : ℝ, IsPrimitiveRoot a n :=
    ⟨_, (hζ.map_of_injective (algebraMap K _).injective).map_of_injective
      (Infinity.equivReal hv).injective⟩
  obtain ⟨a,ha⟩ := he
  have ha2 : a^2 = 1 := by
    apply (pow_eq_one_iff_of_nonneg (sq_nonneg a) (NeZero.ne n)).mp
    rw [pow_right_comm, ha.pow_eq_one, one_pow]
  rcases (Nat.dvd_prime Nat.prime_two).mp (ha.dvd_of_pow_eq_one _ ha2) with rfl | rfl
  · have : powers (Place.inf v).Completionˣ 1 = ⊤ :=
      top_unique (fun x _ => ⟨x, pow_one x⟩)
    rw [this, Subgroup.index_top]
  · have : powers (Place.inf v).Completionˣ 2 = (Infinity.sign v).ker :=
      Subgroup.ext fun x => (Infinity.sign_square_iff v x).symm
    rw [this, Infinity.index_ker_sign, ite_eq_left hv]

lemma fin_abv (v : FinPlace K) :
    (fin v).abv n = ((v.resPrime.val : ℝ) ^ padicValNat v.resPrime.val n)⁻¹ := by
  have : Fact v.resPrime.val.Prime := ⟨v.resPrime.property⟩
  have he := (show PPlace K v.resPrime.val from ⟨v,rfl⟩).abv_ratCast (n : ℚ)
  rw [Rat.cast_natCast, Rat.cast_natCast, Padic.norm_eq_zpow_neg_valuation
    (Nat.cast_ne_zero.mpr (NeZero.ne n)), Padic.valuation_natCast,
    zpow_neg, zpow_natCast] at he
  exact he

lemma count (v : Place K) (hζ : IsPrimitiveRoot ζ n) :
    ((powers v.Completionˣ n).index : ℝ) * v.abv n ^ v.deg = (n : ℝ)^2 := by
  rcases v with v | v
  · rw [deg_inf, show (Place.inf v).abv n = (n : ℝ) from v.map_natCast n]
    rcases v.isReal_or_isComplex with hv | hv
    · rw [arch_count_real hv hζ, show v.mult = 1 from InfinitePlace.mult_isReal ⟨v,hv⟩,
        pow_one, sq]
    · have : powers (Place.inf v).Completionˣ n = ⊤ :=
        top_unique (fun x _ => Infinity.exists_pow v x (Infinity.sign_complex hv x) (NeZero.ne n))
      rw [this, Subgroup.index_top, Nat.cast_one, one_mul,
        show v.mult = 2 from InfinitePlace.mult_isComplex ⟨v,hv⟩]
  · rw [fin_abv, deg_fin, powers, v.index_pow_range (NeZero.ne n),
      (hζ.map_of_injective (algebraMap K _).injective).card_rootsOfUnity]
    push_cast
    have := v.resPrime.property.pos
    rw [inv_pow]
    field_simp

lemma formula [Fintype (places K s)] (hn : atN n ⊆ s) :
    (∏ v : places K s, v.val.abv n ^ v.val.deg) = 1 := by
  rw [← finprod_eq_prod_of_fintype, finprod_set_coe_eq_finprod_mem
      (f := fun v : Place K => v.abv n ^ v.deg),
    finprod_mem_def, ← finprod_abv_pow_deg (K := K) (Nat.cast_ne_zero.mpr (NeZero.ne n))]
  refine finprod_congr fun v => ?_
  by_cases hv : v ∈ places K s
  · rw [Set.mulIndicator_of_mem hv]
  rw [Set.mulIndicator_of_notMem hv]
  rcases v with v | v
  · exact (hv (inf_mem_places _)).elim
  have : ¬ v.resPrime.val ∣ n := fun h => hv ((fin_mem_places v).mpr (hn h))
  rw [fin_abv, padicValNat.eq_zero_of_not_dvd this, pow_zero, inv_one, one_pow]

omit [NeZero n] in
lemma powers_locals :
    powers (Locals K s) n = Subgroup.pi Set.univ fun v => powers v.val.Completionˣ n := by
  ext
  simp [Subgroup.mem_pi, powers, MonoidHom.mem_range, funext_iff, Classical.skolem]

lemma open_locals (hs : s.Finite) :
    IsOpen (powers (Locals K s) n : Set (Locals K s)) := by
  have : Finite (places K s) := places_finite hs
  rw [powers_locals]
  exact isOpen_set_pi Set.finite_univ (fun v _ => powers_open v.val)

lemma index_locals (hs : s.Finite) (hn : atN n ⊆ s) (hζ : IsPrimitiveRoot ζ n) :
    (powers (Locals K s) n).index = (n ^ Nat.card (places K s))^2 := by
  let := (places_finite (K := K) hs).fintype
  rw [powers_locals, index_pi_dep]
  apply (Nat.cast_injective (R := ℝ))
  rw [Nat.cast_prod, ← mul_one (∏ _, _), ← formula (K := K) hn,
    ← Finset.prod_mul_distrib]
  simp_rw [fun v => count v hζ]
  rw [Finset.prod_const, Finset.card_univ, Nat.cast_pow, Nat.cast_pow,
    Nat.card_eq_fintype_card, pow_right_comm]

/-! ### Global unit count -/

lemma roots_mem (x : rootsOfUnity n K) : x.val ∈ SUnits K s := by
  refine mem_SUnits.mpr fun v _ =>
    (pow_eq_one_iff_of_nonneg (v.abv.nonneg _) (NeZero.ne n)).mp ?_
  rw [← map_pow, ← Units.val_pow_eq_pow_val, show x.val^n = 1 from x.property]
  exact map_one _

lemma card_ker (hζ : IsPrimitiveRoot ζ n) :
    Nat.card (nsmulAddMonoidHom (α := augmentedGroup K s) n).ker = n := by
  refine Eq.trans (Nat.card_congr ?_) hζ.card_rootsOfUnity
  refine { toFun := fun x => ⟨x.val.1.toMul.val, ?_⟩
           invFun := fun y => ⟨(Additive.ofMul ⟨y.val, roots_mem y⟩, 0), ?_⟩
           left_inv := ?_
           right_inv := fun _ => rfl }
  · exact congrArg (fun x : augmentedGroup K s => x.1.toMul.val) x.property
  · exact Prod.ext (Additive.toMul.injective (Subtype.ext y.property)) (smul_zero n)
  · intro x
    refine Subtype.ext (Prod.ext rfl ?_)
    change 0 = x.val.2
    exact nsmul_right_injective (NeZero.ne n)
      ((smul_zero n).trans (congrArg Prod.snd x.property).symm)

lemma index_units (hs : s.Finite) (hζ : IsPrimitiveRoot ζ n) :
    (powers (SUnits K s) n).index = n ^ Nat.card (places K s) := by
  let := (places_finite (K := K) hs).fintype
  let i := (SUnits.augmented (K := K) (S := s)).toAddMonoidHom
  have : Finite (_ ⧸ i.range) := SUnits.augmented_cokernel_finite
  have h := nsmul_index_of_finite_coker n (nsmul_right_injective (NeZero.ne n))
    i SUnits.augmented_injective ⟨Nat.card_pos.ne'⟩
  rw [nsmul_index_prod, nsmul_index_pi_const, nsmul_index_int, card_ker hζ] at h
  rw [Nat.card_eq_fintype_card]
  exact mul_right_cancel₀ (NeZero.ne n) h

/-! ### Ray count -/

omit [NeZero n] in
lemma tail_le_condition : tail (places K s) ≤ condition K s n := by
  intro x hx
  obtain ⟨hr,hb⟩ := mem_tail.mp hx
  refine ⟨hr, ?_⟩
  change block (places K s) x ∈ powers _ _
  rw [hb]
  exact Subgroup.one_mem _

lemma open_ray (hs : s.Finite) : IsOpen (ray K s n : Set (Idele K)) :=
  Subgroup.isOpen_mono le_sup_left
    ((isOpen_level _).inter ((open_locals hs).preimage (continuous_block _)))

omit [NeZero n] in
lemma comap_condition (hs : s.Finite) :
    (condition K s n).comap (packs (places K s) (places_finite hs)) =
      powers (Locals K s) n := by
  refine Subgroup.ext fun x => ?_
  simp [condition, restricted, packs_mem_level]

open Subgroup

lemma index_ray (hs : s.Finite) (hc : Clears K s) (hn : atN n ⊆ s)
    (hd : Detects K n s) (hζ : IsPrimitiveRoot ζ n) :
    (ray K s n).index = n ^ Nat.card (places K s) := by
  let T := powers (Locals K s) n
  let f := ((block (places K s)).comp diag).comp (SUnits K s).subtype
  have hpre : T.comap f = powers (SUnits K s) n := by
    refine le_antisymm (fun a ha => hd a ha) ?_
    rintro _ ⟨a,rfl⟩
    exact ⟨f a, (map_pow f a n).symm⟩
  have he := relIndex_mul_index (show T ≤ T ⊔ f.range from le_sup_left)
  rw [relIndex_sup_left, ← index_comap, hpre, index_units hs hζ] at he
  unfold T f at he
  rw [index_locals hs hn hζ, sq, MonoidHom.range_comp, range_subtype] at he
  rw [ray, hc.ray_index hs tail_le_condition inf_le_left, comap_condition hs]
  exact mul_left_cancel₀ (pow_ne_zero _ (NeZero.ne n)) he

/-! ### Saturation -/

omit [NeZero n] in
lemma mem_ann_ray (hs : s.Finite) {ψ : Hecke K}
    (ht : tail (places K s) ≤ ψ.ker) (hp : ψ^n = 1) :
    ψ ∈ Hecke.ann (ray K s n) := by
  apply Hecke.mem_ann.mpr
  refine sup_le ?_ ?_
  · intro x hx
    refine (packs_block_mem (places_finite hs) ht hx.1).mp ?_
    obtain ⟨a,ha⟩ : block (places K s) x ∈ powers (Locals K s) n := hx.2
    change ψ _ = 1
    rw [← show a^n = _ from ha, map_pow, map_pow, ← ψ.pow_apply, hp]
    rfl
  · rintro _ ⟨a,rfl⟩
    exact ψ.apply_diag a

variable [Reciprocity]

lemma mem_ann_symbol (hs : s.Finite) (hn : atN n ⊆ s)
    (hζ : IsPrimitiveRoot ζ n) (a : SUnits K s) :
    heckeHom (symbol hζ a) ∈ Hecke.ann (ray K s n) := by
  refine mem_ann_ray hs ?_ (by rw [← map_pow, symbol_pow, map_one])
  apply (Hecke.tail_le_ker_iff _ _ inf_mem_places).mpr
  intro v hv
  have hmem := mem_level.mp ((diag_mem_restricted ..).mpr a.property) _ hv
  refine symbol_unramified hζ _ _ (fun h => hv ((fin_mem_places v).mpr (hn h))) ?_
  rw [show v.ord ((fin v).algebraUnits a) = 0 from mem_subgroup_ord.mpr hmem]
  exact dvd_zero _

lemma saturation (hs : s.Finite) (hc : Clears K s) (hn : atN n ⊆ s)
    (hd : Detects K n s) (hζ : IsPrimitiveRoot ζ n)
    (ψ : Hecke K) (hp : ψ^n = 1) (ht : tail (places K s) ≤ ψ.ker) :
    ∃ χ, Match χ ψ := by
  have hi := index_ray hs hc hn hd hζ
  have : (ray K s n).FiniteIndex := ⟨by rw [hi]; exact pow_ne_zero _ (NeZero.ne n)⟩
  have ha := (Hecke.card_ann (open_ray hs) le_sup_right).trans hi
  have : Finite (Hecke.ann (ray K s n)) :=
    Nat.finite_of_card_ne_zero (by rw [ha]; exact pow_ne_zero _ (NeZero.ne n))
  let f := (heckeHom.comp (symbol hζ)).comp (SUnits K s).subtype
  have he : f.range = Hecke.ann (ray K s n) := by
    apply eq_of_le_of_card_ge
    · rintro _ ⟨a,rfl⟩; exact mem_ann_symbol hs hn hζ _
    have hk : f.ker = powers (SUnits K s) n := by
      refine Subgroup.ext fun a => ?_
      change heckeHom (symbol hζ a) = 1 ↔ ∃ b, b^n = a
      rw [map_eq_one_iff _ GalChar.injective_hecke, symbol_eq_one, unit_pow]
    rw [ha, ← index_ker, hk, index_units hs hζ]
  obtain ⟨a,ha⟩ : ψ ∈ f.range := he.symm ▸ mem_ann_ray hs ht hp
  exact ⟨symbol hζ a, (match_iff ..).mpr ha⟩

theorem existence_kummer (hζ : IsPrimitiveRoot ζ n) (ψ : Hecke K) (hp : ψ^n = 1) :
    ∃ χ, Match χ ψ := by
  obtain ⟨r,hr,hk⟩ := exists_tail_le ψ.isOpen_ker
  obtain ⟨t,ht,hc⟩ := exists_clears K
  have hn : (atN n).Finite :=
    ((Set.finite_Iic n).preimage Subtype.val_injective.injOn).subset
      (fun _ h => Nat.le_of_dvd (Nat.pos_of_neZero n) h)
  obtain ⟨s,hs,hsub,hd⟩ := exists_detects hζ (ht.union (hr.union hn)) (hc.mono Set.subset_union_left)
  refine saturation hs (hc.mono (fun _ h => hsub (.inl h))) (fun _ h => hsub (.inr (.inr h)))
    hd hζ ψ hp ((tail_anti (places_mono (show r ⊆ s from fun _ h => hsub (.inr (.inl h))))).trans hk)

end OAI.NumberTheory.Transcendence.Arith.CFT.Kummer

namespace OAI.NumberTheory.Transcendence.Arith.CFT

open Function Subgroup
open scoped Classical

/-! ### Extending through a cyclic quotient -/

section

variable {H G Q : Type*} [Group H] [Group G] [Group Q] [IsCyclic Q]
  [TopologicalSpace H] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

lemma extends_comm {A B : Type*} [CommGroup A] [Finite A] [Group B] : ExtChars A B :=
  extends_char

lemma extends_char' {A B : Type*} [g : Group A] [hc : IsMulCommutative A] [Finite A] [Group B] :
    ExtChars A B := by
  let c : CommGroup A := { g with mul_comm := hc.is_comm.comm }
  exact (show c.toGroup = g from rfl) ▸ (show @ExtChars A B c.toGroup _ from extends_comm)

lemma Char.extend_cyclic (i : H →* G) (q : G →* Q)
    (hi : Injective i) (ho : IsOpenMap i) (he : i.range = q.ker)
    (χ : Char H) (hv : ∀ g : G, ∀ x : H, ∃ y : H, i y = g * i x * g⁻¹ ∧ χ y = χ x) :
    ∃ η : Char G, ∀ x, η (i x) = χ x := by
  -- Modulo ker χ, H is central; therefore the quotient of G is abelian.
  let N := χ.ker.map i
  have : N.Normal := by
    constructor
    rintro _ ⟨x,hx,rfl⟩ g
    obtain ⟨y,hy,h⟩ := hv g x
    exact ⟨y,h.trans hx,hy⟩
  let r := QuotientGroup.mk' N
  let f := QuotientGroup.lift N q (he ▸ map_le_range _ _)
  have : IsMulCommutative (G ⧸ N) := by
    apply f.isMulCommutative_of_isCyclic_of_ker_le_center
    intro x hx

    obtain ⟨z,rfl⟩ := QuotientGroup.mk'_surjective N x
    obtain ⟨x,rfl⟩ : z ∈ i.range := he.symm ▸ (show z ∈ q.ker from hx)
    rw [mem_center_iff]
    intro a
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N a
    obtain ⟨y,hy,h⟩ := hv g x
    rw [← map_mul, ← map_mul]
    refine QuotientGroup.eq_iff_div_mem.mpr ⟨y / x, ?_, ?_⟩
    · change χ (y / x) = 1
      rw [map_div, h, div_self (χ.ne_zero x)]
    · rw [map_div, hy]; simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc]
  have hN : IsOpen (N : Set G) := ho _ χ.isOpen_ker
  have : Finite (G ⧸ N) := by
    have := QuotientGroup.discreteTopology_iff.mpr hN
    exact finite_of_compact_of_discrete
  have hker : (r.comp i).ker ≤ χ.ker := by
    intro x hx
    obtain ⟨y,hy,h⟩ := (QuotientGroup.eq_one_iff (i x)).mp hx
    exact hi h ▸ hy
  obtain ⟨η,hη⟩ := extends_char' (r.comp i) χ.toMonoidHom hker
  have : N ≤ (η.comp r).ker := by
    intro x hx
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply,
      show r x = 1 from (QuotientGroup.eq_one_iff _).mpr hx, map_one]
  refine ⟨⟨η.comp r, Subgroup.isOpen_mono this hN⟩, fun x => ?_⟩
  change (η.comp r) (i x) = _
  rw [MonoidHom.comp_apply, ← MonoidHom.comp_apply (f := i)]
  exact hη x

end

/-! ### Descending the existence property -/

namespace Kummer

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
  [Reciprocity]

lemma invariant (h : K ≤ L) [(GKrel K L).Normal] {χ : GalChar L} {ψ : Hecke K}
    (hm : Match χ (ψ.baseChange (inc h))) (g : GK K) (x : GK L) :
    ∃ y : GK L,
      inclusion (GK_antitone h) y = g * inclusion (GK_antitone h) x * g⁻¹ ∧ χ y = χ x := by
  let := incAlg h
  let e : L →+* L := restrictRel h g⁻¹
  have he : GalLift (g⁻¹ : GK K) e := GalLift.restrictRel h g⁻¹
  refine ⟨he.pull x, Subtype.ext ?_, ?_⟩
  · simp
  · have heq : e.comp (inc h) = inc h :=
      RingHom.ext fun _ => (restrictRel h g⁻¹).commutes _
    have hp := hm.pull he
    rw [← Hecke.baseChange_comp, heq] at hp
    exact DFunLike.congr_fun (hp.unique_left hm) x

lemma descend (hw : WeakExistence) (τ : GalChar K) (ψ : Hecke K)
    (hm : ∃ χ, Match χ (ψ.baseChange (inc τ.le_H))) : ∃ η, Match η ψ := by
  obtain ⟨χ,hm⟩ := hm
  let i := inclusion (GK_antitone τ.le_H)
  have ho : IsOpenMap i := (isOpen_GK τ.H).isOpenMap_inclusion (GK_antitone τ.le_H)
  have he : i.range = (restrictRel τ.le_H).ker := by
    rw [ker_restrictRel]
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact x.property
    · exact fun g hg => ⟨⟨g,hg⟩,rfl⟩
  obtain ⟨η,hη⟩ := χ.extend_cyclic i (restrictRel τ.le_H)
    (inclusion_injective _) ho he (invariant _ hm)
  change GalChar K at η
  have hη' : η.baseChange τ.le_H = χ := Char.ext hη
  have hd : (ψ / η.hecke).baseChange (inc τ.le_H) = 1 := by
    change Hecke.baseChangeHom (inc τ.le_H) (ψ / η.hecke) = 1
    rw [map_div, div_eq_one]
    change ψ.baseChange (inc τ.le_H) = η.hecke.baseChange (inc τ.le_H)
    rw [← η.hecke_baseChange, hη']
    exact hm.unique_right χ.match_hecke
  obtain ⟨δ,hδ⟩ := hw K τ (ψ / η.hecke) ((Hecke.baseChange_eq_one (inc τ.le_H) _).mp hd)
  exact ⟨δ*η, by simpa only [div_mul_cancel] using hδ.mul η.match_hecke⟩

variable {n : ℕ} [NeZero n]

omit [Reciprocity] in
lemma has_root (h : ∀ g ∈ GK K, modCyc n g = 1) :
    ∃ ζ : K, IsPrimitiveRoot ζ n := by
  have hz := isPrimitiveRoot_tateRoot n
  have hm : (tateRoot n : ℂ) ∈ K := by
    rw [← forall_GK_apply_eq_iff]
    intro g hg
    rw [modCyc_spec g hz.pow_eq_one, h g hg, ← map_one (modCyc n), ← modCyc_spec _ hz.pow_eq_one]
    rfl
  exact ⟨⟨_,hm⟩, IsPrimitiveRoot.of_map_of_injective hz (inclQbar K).injective⟩

lemma induction_aux (hw : WeakExistence) (ψ : Hecke K) (hp : ψ^n = 1) (s : Finset (ZMod n)ˣ)
    (hs : ∀ g ∈ GK K, modCyc n g ≠ 1 → modCyc n g ∈ s) :
    ∃ χ, Match χ ψ := by
  induction s using Finset.induction_on generalizing K with
  | empty =>
    obtain ⟨ζ,hζ⟩ := has_root (K := K) (n := n)
      (fun g hg => by_contra fun h => Finset.notMem_empty _ (hs g hg h))
    exact existence_kummer hζ ψ hp
  | insert a s _ ih =>
    by_cases ha : a = 1
    · exact ih ψ hp fun g hg h => (Finset.mem_insert.mp (hs g hg h)).resolve_left (ha ▸ h)
    obtain ⟨φ,hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity _ qbar ha
    let τ := Descent.cycChar K ((Units.coeHom _).comp φ)
    apply descend hw τ ψ
    apply ih
    · change (Hecke.baseChangeHom _ ψ)^n = 1
      rw [← map_pow, hp, map_one]
    intro g hg h
    have hg' := GK_antitone τ.le_H hg
    refine (Finset.mem_insert.mp (hs g hg' h)).resolve_left fun he => hφ (Units.ext ?_)
    rw [← he]
    change (⟨g,hg'⟩ : GK K) ∈ τ.ker
    rw [← τ.GKrel_H]
    exact hg

end Kummer

lemma Existence.assemblyStep [Reciprocity] (hw : WeakExistence) : Existence where
  exists_match ψ :=
    have : NeZero (orderOf ψ) := ⟨ψ.orderOf_pos.ne'⟩
    Kummer.induction_aux hw ψ (pow_orderOf_eq_one _) Finset.univ (fun _ _ _ => Finset.mem_univ _)

end OAI.NumberTheory.Transcendence.Arith.CFT
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_CFT_CharPowers
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsCyclicAlgEquivSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCompactSpaceSubtypeGQpMemSubgroupLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteDimensionalPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteIndexGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsGaloisPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalInertia _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onH_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onRel_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.coe_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_div _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_mul _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_pow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_zpow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.norm_coe_component _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.orderOf_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeHom_apply _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Powers of a character
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT

open scoped Classical

namespace Char

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

lemma ker_le_pow (χ : Char G) (i : ℕ) : χ.ker ≤ (χ ^ i).ker := by
  intro x hx
  rw [mem_ker, pow_apply, χ.mem_ker.mp hx, one_pow]

lemma exists_pow_of_ker_le {χ ψ : Char G} (hf : χ.ker.FiniteIndex) (h : χ.ker ≤ ψ.ker) :
    ∃ i < orderOf χ, χ ^ i = ψ := by
  let H := G ⧸ χ.ker
  let a : H →* qbar := QuotientGroup.lift χ.ker χ.toMonoidHom le_rfl
  let b : H →* qbar := QuotientGroup.lift χ.ker ψ.toMonoidHom h
  have inj : Function.Injective a := by
    refine (injective_iff_map_eq_one a).mpr fun x => ?_
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective χ.ker x
    exact fun h => (QuotientGroup.eq_one_iff g).mpr h
  have := χ.isCyclic_quotient hf
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := H)
  have ho := orderOf_eq_card_of_forall_mem_zpowers hg
  have hroot := IsPrimitiveRoot.orderOf (a g)
  rw [orderOf_injective a inj, ho] at hroot
  obtain ⟨i, hi, he⟩ := hroot.eq_pow_of_pow_eq_one (ξ := b g)
    (by rw [← map_pow, pow_card_eq_one', map_one])
  rw [χ.orderOf_eq hf]
  refine ⟨i, hi, ext fun x => ?_⟩
  rw [pow_apply]
  change a (x : H) ^ i = b (x : H)
  obtain ⟨m, heq⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
  rw [← heq, map_zpow, map_zpow, ← he, ← zpow_natCast, ← zpow_natCast _ i, ← zpow_mul, ← zpow_mul, mul_comm]

variable [CompactSpace G]

lemma ker_le_iff_pow (χ ψ : Char G) : χ.ker ≤ ψ.ker ↔ ∃ i : ℕ, χ ^ i = ψ :=
  ⟨fun h =>
      let ⟨i, _, hi⟩ := exists_pow_of_ker_le χ.finiteIndex_ker h
      ⟨i, hi⟩,
    by rintro ⟨i, rfl⟩; exact χ.ker_le_pow i⟩

lemma mem_powers {χ ψ : Char G} : ψ ∈ χ.powers ↔ χ.ker ≤ ψ.ker := by
  simp only [powers, Finset.mem_image, Finset.mem_range]
  exact ⟨fun ⟨i, _, he⟩ => (ker_le_iff_pow ..).mpr ⟨i, he⟩,
    exists_pow_of_ker_le χ.finiteIndex_ker⟩

omit [CompactSpace G] in
lemma card_powers (χ : Char G) : χ.powers.card = orderOf χ := by
  rw [powers, Finset.card_image_of_injOn, Finset.card_range]
  simpa using pow_injOn_Iio_orderOf (x := χ)

end Char
end OAI.NumberTheory.Transcendence.Arith.CFT
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_CFT_Descent
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.instFactPrimeQ _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsAddHaarMeasureCompletionDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.SUnits.finite _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.Adele.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_diag _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_single _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_single _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Place.psi_ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.dim_res _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.mem_above _root_.OAI.NumberTheory.Transcendence.Artin.res_refl _root_.OAI.NumberTheory.Transcendence.Artin.res_res
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Descent to obtain global matching

Let `ψ` be trivial on norms for the field cut by `χ`. Over any base change
where `χ` admits a match (in particular when `χ` becomes cyclotomic),
`ψ` matches a power of `χ`. We unify the exponent across base changes
using auxiliary twists, then descend matching on Frobenius values
using other auxiliary twists.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT

open Filter NumberField Place Local

variable {K L M : IntermediateField ℚ ℂ} [NumberField K] [NumberField L] [NumberField M]
  {χ : GalChar K} {ψ : Hecke K}

lemma FrobMatch.pow {p : ℕ} [Fact p.Prime] {ι : qbar →+* Qpbar p}
    (h : FrobMatch χ ψ ι) (k : ℕ) : FrobMatch (χ ^ k) (ψ ^ k) ι := by
  intro g hg x hx; simp [h g hg x hx]

namespace Descent

lemma Over.mono {k : ℕ} {h : K ≤ L} (ho : Over χ ψ k h) (h' : L ≤ M) :
    Over χ ψ k (h.trans h') := by
  unfold Over at *
  have hs := ho.baseChange h'
  rw [← Hecke.baseChange_comp] at hs
  convert! hs using 1
  all_goals try with_reducible_and_instances rfl
  apply Char.ext
  intro g
  simp only [GalChar.baseChange_apply, Char.pow_apply]
  rfl

section
variable [Counts]

lemma exists_over (ha : ψ ∈ ann χ) (h : K ≤ L) (hm : ∃ η, Match (χ.baseChange h) η) :
    ∃ k, Over χ ψ k h := by
  obtain ⟨η,he⟩ := hm
  exact exists_match_pow (ann_baseChange ha h) he

lemma Over.consistent {k m : ℕ} {h : K ≤ L} {h' : K ≤ M}
    (ho : Over χ ψ k h) (ho' : Over χ ψ m h')
    (g : GK K) (hl : g ∈ GKrel K L) (hm : g ∈ GKrel K M) :
    χ g ^ k = χ g ^ m := by
  have hg : g ∈ GKrel K (L ⊔ M) := by rw [GKrel_sup]; exact ⟨hl,hm⟩
  have he := Match.eq_left (ho.mono (le_sup_left (b := M))) (ho'.mono le_sup_right) Counts.lo
  have he' := DFunLike.congr_fun he ⟨g,hg⟩
  rw [Char.pow_apply,Char.pow_apply] at he'
  exact he'

variable [CycloAux]

lemma exists_all (ha : ψ ∈ ann χ) : ∃ k, All χ ψ k := by
  obtain ⟨L,hNL,hL,hmatch,hfresh⟩ := fresh χ K
  obtain ⟨k,hk⟩ := exists_over ha hL hmatch
  refine ⟨k, fun {M} _ hM hm => ?_⟩
  obtain ⟨m,hm⟩ := exists_over ha hM hm
  obtain ⟨N,hNN,hN,hmatch',hfresh'⟩ := fresh χ (L ⊔ M)
  simp_rw [GKrel_sup] at hfresh'
  obtain ⟨n,hn⟩ := exists_over ha hN hmatch'
  have he (g : GK K) : χ g ^ k = χ g ^ n := by
    obtain ⟨δ,_,hL,hδ⟩ := hfresh g
    obtain ⟨δ',h,hN,hδ'⟩ := hfresh' (g * δ)
    rw [← hδ, ← hδ']
    exact hk.consistent hn _ (mul_mem hL h.1) hN
  unfold Over at hm ⊢
  convert hm using 1
  all_goals try with_reducible_and_instances rfl
  apply Char.ext
  intro s
  let g := Subgroup.inclusion (GK_antitone hM) s
  have hg : g ∈ GKrel K M := s.prop
  obtain ⟨δ,h,hN,hδ⟩ := hfresh' g
  rw [Char.pow_apply,Char.pow_apply]
  change χ g ^ k = χ g ^ m
  rw [he,← hδ]
  exact hn.consistent hm _ hN (mul_mem hg h.2)

end

lemma all_one (h : Match χ ψ) : All χ ψ 1 := by
  intro L _ hL _
  simpa [Over] using h.baseChange hL

namespace All

variable [CycloAux] {k : ℕ} (h : All χ ψ k) {m p : ℕ} [NeZero m] [Fact p.Prime]
include h

lemma frob_test (φ : (ZMod m)ˣ →* qbar) (hm : ¬ p ∣ m) (ι : qbar →+* Qpbar p) :
    FrobMatch (χ.baseChange (le_test χ φ) ^ k) (ψ.baseChange (inc (le_test χ φ))) ι := by
  obtain ⟨η,he,hf,_⟩ := exists_cycChar (test χ φ) φ
  have ho := h (le_test χ φ) (match_test χ φ)
  unfold Over at ho
  rw [base_test] at ho ⊢
  rw [ho.eq_right (he.pow k)]
  exact (hf _ hm _).pow _

lemma exists_uniformizer {ι : qbar →+* Qpbar p} {g : GK K} (hg : IsGeoFrobK K ι g⁻¹) :
    ∃ x, (finPlace K ι).ord x = 1 ∧
      (χ ^ k) g = ψ.component (fin (finPlace K ι)) x := by
  obtain ⟨m,hn,φ,hm,hφ⟩ := test_frob χ hg
  have hg' := (mem_test χ φ g).mpr hφ
  let s : GK (test χ φ) := ⟨_,hg'⟩
  have hs : IsGeoFrobK (test χ φ) ι s⁻¹ :=
    hg.baseChange (le_test χ φ) (inv_mem hg')
  have he := h.frob_test φ hm ι s hs _ (finPlace _ ι).ord_uniformizer
  rw [Char.pow_apply, GalChar.baseChange_apply,
    Hecke.component_baseChange ψ (inc_over (le_test χ φ) ι)] at he
  rw [Char.pow_apply]
  refine ⟨_,?_,he⟩
  rw [FinPlace.ord_normMap, relF_of_frob (le_test χ φ) hg hg']
  simp

lemma matched : Match (χ ^ k) ψ := by
  filter_upwards [eventually_finPlace.mp ψ.eventually_unramified] with p hp ι g hg x hx
  obtain ⟨y,hy,he⟩ := h.exists_uniformizer hg
  rw [he, (hp ι).component_eq x, (hp ι).component_eq y, hx, hy]

end All

variable [Counts] [CycloAux]

lemma matches_power (ha : ψ ∈ ann χ) : ∃ k : ℕ, Match (χ ^ k) ψ :=
  (exists_all ha).imp fun _ h => h.matched

lemma exists_match (χ : GalChar K) : ∃ ψ, Match χ ψ := by
  have hm (ψ : ann χ) : ∃ ρ : χ.powers, Match ρ.val ψ.val := by
    obtain ⟨k,hk⟩ := matches_power ψ.prop
    exact ⟨⟨_, Char.mem_powers.mpr (χ.ker_le_pow _)⟩,hk⟩
  choose f hf using hm
  have hi : Function.Injective f := by
    intro a b he
    exact Subtype.ext ((hf a).eq_right (he.symm ▸ hf b))
  have := finite_ann χ
  have hs : Function.Surjective f := by
    refine (Finite.injective_iff_surjective_of_equiv (Finite.card_eq.mp ?_).some).mp hi
    rw [ann_card, Nat.card_eq_finsetCard, Char.card_powers]
  obtain ⟨ψ,hψ⟩ := hs ⟨χ, Char.mem_powers.mpr le_rfl⟩
  have := hf ψ
  rw [hψ] at this
  exact ⟨_,this⟩

end Descent

open Descent

lemma WeakExistence.assemblyStep [Counts] [CycloAux] : WeakExistence := by
  intro K _ χ ψ h
  obtain ⟨_,he⟩ := matches_power (χ := χ) (mem_ann.mpr ((ψ.baseChange_eq_one _).mpr h))
  exact ⟨_,he⟩

lemma Match.exists_uniformizer [CycloAux] (h : Match χ ψ)
    {p : ℕ} [Fact p.Prime] {ι : qbar →+* Qpbar p} {g : GK K} (hg : IsGeoFrobK K ι g⁻¹) :
    ∃ x, (finPlace K ι).ord x = 1 ∧ χ g = ψ.component (fin (finPlace K ι)) x := by
  simpa only [pow_one] using All.exists_uniformizer (all_one h) hg

end OAI.NumberTheory.Transcendence.Arith.CFT
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Local_Pointed
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instFunLikeSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsCyclicAlgEquivSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instMonoidHomClassSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.inertiaCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local Galois data in the global group

Images of local decomposition and inertia groups for a pointed prime,
and a choice of point over each finite place. Also choice of an arithmetic
Frobenius, once shown to exist in another file.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Arith
open Local

variable {p : ℕ} [Fact p.Prime] (K : IntermediateField ℚ ℂ)
variable (ι : qbar →+* Qpbar p)

theorem inertiaAt_le_decompAt : inertiaAt K ι ≤ decompAt K ι := by
  rintro _ ⟨g,_,rfl⟩
  exact ⟨_,rfl⟩

end Arith

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_CFT_FieldLocal
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instDiscreteTopologySubtypeMemAddSubgroupPrincipal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instSecondCountableTopology _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instDiscreteTopologySubtypeMemSubgroupRangeUnitsDiag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instSecondCountableTopology _root_.OAI.NumberTheory.Transcendence.Arith.Local.inertiaCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsAddHaarMeasureCompletionDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.SUnits.finite _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instSecondCountableTopologyUnitsCompletion _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Composition of pointed primes and relative Galois theory

For an inclusion of number fields, relate the finite indices in
the pointed decomposition/inertia groups to relative local field
degrees and ramification indices. For Galois inclusions identify
the image of the decomposition group with the stabilizer.

Apply to kernel fields to compute the split and unramified places.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Local


variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
variable (h : K ≤ L) {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)

lemma Local.relIndex_localGal :
    (localGal L ι).relIndex (localGal K ι) = (finPlace L ι).place.relDeg (inc h) := by
  apply mul_right_cancel₀ (finPlace K ι).deg_pos.ne'
  have hind := Subgroup.relIndex_mul_index (localGal_antitone ι h)
  rw [index_localGal, index_localGal, finrank_localField, finrank_localField] at hind
  rw [hind, mul_comm]
  exact Place.deg_eq (FinPlace.over (comap_finPlace ι h))

lemma relIndex_GKrel_decompAt :
    (GKrel K L).relIndex (decompAt K ι) = (finPlace L ι).place.relDeg (inc h) := by
  rw [decompAt, ← Subgroup.index_comap]
  exact relIndex_localGal h ι

lemma decompAt_le_GKrel_iff :
    decompAt K ι ≤ GKrel K L ↔ (finPlace L ι).place.relDeg (inc h) = 1 := by
  rw [← Subgroup.relIndex_eq_one, relIndex_GKrel_decompAt h]

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Local_PointedFrob
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instFunLikeSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsCyclicAlgEquivSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instMonoidHomClassSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.inertiaCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Conjugacy and pointed Frobenius
Specify `arithFrobAt`; generation; conjugacy package allowing a change of
point above a given place.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Arith

open Local

variable {K : IntermediateField ℚ ℂ}
  {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
  {ι : qbar →+* Qpbar p} {κ : qbar →+* Qpbar q}

namespace Local.IsGeoFrobK

variable {g : GK K} (h : IsGeoFrobK K ι g)
include h

lemma iff_inv_mul_mem (t : GK K) :
    IsGeoFrobK K ι t ↔ g⁻¹ * t ∈ inertiaAt K ι := by
  rw [h.iff, inertiaAt, Subgroup.mem_map]
  simp_rw [← eq_inv_mul_iff_mul_eq]
  rfl

lemma inertiaAt_iff (t : GK K) : t ∈ inertiaAt K ι ↔ IsGeoFrobK K ι (g * t) := by
  rw [h.iff_inv_mul_mem, inv_mul_cancel_left]

end Local.IsGeoFrobK

end Arith

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_CFT_Reciprocity
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsAddHaarMeasureCompletionDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.SUnits.finite _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Adele.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_diag _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_single _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_single _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Place.psi_ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.dim_res _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.mem_above _root_.OAI.NumberTheory.Transcendence.Artin.res_refl _root_.OAI.NumberTheory.Transcendence.Artin.res_res
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local compatibility and reciprocity
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT

open Descent Filter NumberField Place Local

namespace Match

variable [CycloAux] {K : IntermediateField ℚ ℂ} [NumberField K]
  {χ : GalChar K} {ψ : Hecke K}
  (h : Match χ ψ) {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)

include h

private lemma unram (hi : inertiaAt K ι ≤ χ.ker) :
    ψ.Unramified (finPlace K ι) := by
  obtain ⟨g,hg⟩ := exists_inverse_frob K ι
  obtain ⟨m,hn,φ,hm,hφ⟩ := test_frob χ hg
  have hdec : decompAt K ι ≤ GKrel K (test χ φ) := by
    refine hg.range_le _ ?_ ?_ (inv_mem ((mem_test χ φ g).mpr hφ))
    · exact Subgroup.isClosed_of_isOpen _ isOpen_GKrel
    · intro i hi'
      rw [mem_GKrel,mem_test]
      have hs : χ (resK K ι i) = 1 := hi ⟨i,hi',rfl⟩
      rw [hs,cycChar_apply]
      change φ (modCyc m (resQ ι i)) = 1
      rw [modCyc_inertia ι hi' hm,map_one]
  have hd := (decompAt_le_GKrel_iff (le_test χ φ) ι).mp hdec
  have hu := (All.frob_test (all_one h) φ hm ι).unramified
  apply Hecke.unramified_iff.mpr
  intro x hx
  have hv := inc_over (le_test χ φ) ι
  have hz := Hecke.unramified_iff.mp hu (mapUnits hv x) (by rw [FinPlace.ord_mapUnits,hx,mul_zero])
  rwa [Hecke.component_baseChange ψ hv,normMap_mapUnits,hd,pow_one] at hz

private lemma frob_of_unram (hu : ψ.Unramified (finPlace K ι)) : FrobMatch χ ψ ι := by
  intro g hg x hx
  obtain ⟨y,hy,he⟩ := h.exists_uniformizer hg
  rw [he,hu.component_eq,hu.component_eq x,hx,hy]

private lemma inertia_iff :
    inertiaAt K ι ≤ χ.ker ↔
      (fin (finPlace K ι)).subgroup ≤ (ψ.component (fin (finPlace K ι))).ker := by
  refine ⟨fun hi _ hx => h.unram ι hi _ hx, ?_⟩
  rintro hu _ ⟨i,hi,rfl⟩
  exact (h.frob_of_unram ι (fun _ hx => hu hx)).inertia_trivial hi

private lemma decomp_iff :
    decompAt K ι ≤ χ.ker ↔ ⊤ ≤ (ψ.component (fin (finPlace K ι))).ker := by
  obtain ⟨g,hg⟩ := exists_inverse_frob K ι
  have hv := (finPlace K ι).ord_uniformizer
  constructor
  · intro hd x _
    have hu := h.unram ι ((inertiaAt_le_decompAt K ι).trans hd)
    have he : χ g = 1 := hd (by simpa using inv_mem hg.mem_decompAt)
    have : ψ.euler (finPlace K ι) = 1 := by
      rw [hu.euler_eq, ← h.frob_of_unram ι hu _ hg _ hv, he]
    rw [Char.mem_ker, hu.component_eq, this, one_zpow]
  · intro he
    have hf := h.frob_of_unram ι (fun _ _ => he trivial)
    apply hg.range_le _ (Subgroup.isClosed_of_isOpen _ χ.isOpen_ker) (fun i hi => hf.inertia_trivial hi)
    apply inv_mem
    rw [Char.mem_ker,hf g hg _ hv]
    exact he trivial

end Match

private lemma finiteIndex_comap {G H : Type*} [Group G] [Group H] {S : Subgroup H} [S.Normal]
    (h : S.FiniteIndex) (f : G →* H) : (S.comap f).FiniteIndex := by
  constructor
  rw [Subgroup.index_comap]
  exact ne_zero_of_dvd_ne_zero h.index_ne_zero (S.relIndex_dvd_index_of_normal _)

namespace Char

variable {G : Type*} [Group G] [TopologicalSpace G]

lemma mem_range_iff (χ : Char G) (hf : χ.ker.FiniteIndex) (z : qbar) :
    z ∈ Set.range χ ↔ ∀ n : ℕ, (∀ g, χ g ^ n = 1) → z ^ n = 1 := by
  refine ⟨by rintro ⟨g,rfl⟩ n h; exact h g, fun hz => ?_⟩
  let φ := QuotientGroup.lift χ.ker χ.toMonoidHom le_rfl
  have hi : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro a
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective _ a
    exact fun h => (QuotientGroup.eq_one_iff _).mpr h
  have := χ.isCyclic_quotient hf
  obtain ⟨a,ha⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G ⧸ χ.ker)
  have hp := IsPrimitiveRoot.orderOf (φ a)
  rw [orderOf_injective φ hi,ha] at hp
  obtain ⟨i,_,hi⟩ := hp.eq_pow_of_pow_eq_one (hz _ (fun g => by
    rw [← map_pow]; exact χ.ker.pow_index_mem g))
  rw [← map_pow] at hi
  obtain ⟨g,hg⟩ := QuotientGroup.mk'_surjective _ (a ^ i)
  rw [← hg] at hi
  exact ⟨g,hi⟩

lemma mem_image_iff [IsTopologicalGroup G] (χ : Char G) (hf : χ.ker.FiniteIndex)
    (S : Subgroup G) (z : qbar) :
    z ∈ χ '' (S : Set G) ↔ ∀ n : ℕ, S ≤ (χ ^ n).ker → z ^ n = 1 := by
  have he : Set.range (χ.restrict S) = χ '' (S : Set G) := Set.range_domRestrict ..
  have : (χ.restrict S).ker.FiniteIndex := finiteIndex_comap hf S.subtype
  rw [← he, mem_range_iff _ this]
  simp only [restrict_apply, SetLike.le_def,mem_ker,pow_apply,Subtype.forall]

end Char

namespace Match

variable {K : IntermediateField ℚ ℂ} [NumberField K]

private lemma finiteIndex_component (ψ : Hecke K) (v : Place K) :
    (ψ.component v).ker.FiniteIndex :=
  finiteIndex_comap ψ.finiteIndex_ker (Idele.single v)

variable [CycloAux] {χ : GalChar K} {ψ : Hecke K}
  (h : Match χ ψ) {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)
include h

lemma image_inertia :
    χ '' (inertiaAt K ι : Set (GK K)) =
    ψ.component (fin (finPlace K ι)) '' ((fin (finPlace K ι)).subgroup : Set _) := by
  ext z
  rw [Char.mem_image_iff _ χ.finiteIndex_ker,
    Char.mem_image_iff _ (finiteIndex_component ψ _)]
  simp_rw [← Hecke.component_pow, (h.pow _).inertia_iff]

lemma toLocalInfo : LocalInfo χ ψ ι where
  frobenius := by
    apply Set.Subset.antisymm
    · rintro _ ⟨g,hg,rfl⟩
      obtain ⟨x,hx,he⟩ := h.exists_uniformizer hg
      exact ⟨x,hx,he.symm⟩
    · rintro _ ⟨x,(hx : (finPlace K ι).ord x = 1),rfl⟩
      obtain ⟨g,hg⟩ := exists_inverse_frob K ι
      obtain ⟨y,hy,he⟩ := h.exists_uniformizer hg
      have hu : x / y ∈ (fin (finPlace K ι)).subgroup := by
        simpa [FinPlace.ord_eq_iff] using
          (show (finPlace K ι).ord (x / y) = 0 by rw [FinPlace.ord_div,hx,hy,sub_self])
      obtain ⟨t,ht,het⟩ := (h.image_inertia ι).ge ⟨_,hu,rfl⟩
      refine ⟨t * g, ?_, ?_⟩
      · change IsGeoFrobK _ _ _
        rw [mul_inv_rev]
        exact (hg.inertiaAt_iff _).mp ((inertiaAt K ι).inv_mem ht)
      · rw [map_mul, he, het, ← map_mul, div_mul_cancel]
  ramification := by
    rw [← h.image_inertia ι,inertiaAt,Subgroup.coe_map,Set.image_image]
    rfl
  decomposition := by
    change Set.range (χ ∘ resK K ι) = _
    rw [← Set.image_univ (f := ψ.component _), Set.range_comp, ← Subgroup.coe_top]
    change χ '' (decompAt K ι : Set (GK K)) = _
    ext z
    rw [Char.mem_image_iff _ χ.finiteIndex_ker, Char.mem_image_iff _ (finiteIndex_component ψ _)]
    simp_rw [← Hecke.component_pow, (h.pow _).decomp_iff]

lemma arch (g : GQ) (hg : archConj g ∈ GK K) :
    ψ.parity (.mk (archEmb K g)) = χ ⟨_, hg⟩ := by
  obtain ⟨φ,hφ⟩ := test_arch χ g hg
  have hg' := (mem_test χ φ _).mpr hφ
  obtain ⟨η,he,_,ha⟩ := exists_cycChar (test χ φ) φ
  have hm := h.baseChange (le_test χ φ)
  rw [base_test] at hm
  have hv : Place.comap (inc (le_test χ φ))
      (Place.inf (.mk (archEmb (test χ φ) g))) = Place.inf (.mk (archEmb K g)) := by
    rw [Place.comap_inf,InfinitePlace.comap_mk]
    rfl
  have hr := InfinitePlace.isReal_mk_iff.mpr ((archConj_mem_GK_iff _ g).mp hg')
  rw [← ψ.parity_baseChange hv hr, hm.eq_right he, ha g hg']
  exact hφ

end Match

lemma Reciprocity.assemblyStep [Counts] [CycloAux] : Reciprocity where
  atField _ := {
    unique_left := fun h h' => h.eq_left h' Counts.lo
    unique_right := fun h h' => h.eq_right h'
    exists_match := exists_match
    fin_loc := fun h _ _ ι => h.toLocalInfo ι
    arch_loc := fun h g hg => h.arch g hg }

end OAI.NumberTheory.Transcendence.Arith.CFT
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Cyclo_Rat
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Rational ideles -/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Idele

open NumberField

namespace CycloRat

variable (v : FinPlace ℚ)

lemma absNorm : v.asIdeal.absNorm = v.resPrime.val := by
  rw [v.absNorm_eq, (ef v).2, pow_one]

end CycloRat

end OAI.NumberTheory.Transcendence.Arith.Idele
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Cyclo_Character
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsAddHaarMeasureCompletionDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.SUnits.finite _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Adele.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_diag _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_single _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.apply_diag _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.coe_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_div _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_mul _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_pow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_zpow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.div_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.inv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.mul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.norm_coe_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.norm_coe_component _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.one_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.orderOf_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.prod_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.twist_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_single _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.norm_completionEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Place.psi_ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces _root_.OAI.NumberTheory.Transcendence.Artin.mem_above
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cyclotomic idèle character

Defined on ℚ then pulled back by norm. On finite units × arch at
base ℚ, take sign at ∞ divided by p-component, then extend
trivially on principal idèles. Arithmetic convention:
uniformizers at v not dividing p map to N(v).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Idele

open NumberField Place.Infinity

variable (p : ℕ) [Fact p.Prime]

namespace CycloRat

variable {p}

variable (p)

variable {p}

variable (p)

private lemma rat_inf (w : InfinitePlace ℚ) (x : (Place.inf w).Completionˣ) :
    (rat p (single _ x) : ℚ_[p]) = ((sign w x : ℤ) : ℚ_[p]) := by
  have he : w = inf := Place.inf.inj (Place.rat_base_injective rfl)
  subst w
  rw [via (v := Classical.ofNonempty), Units.val_div_eq_div_val, proj_eq, sgn_eq, single_same,
    single_ne (by intro h; cases h), Units.val_one, map_one, div_one]
  exact (single_mem_level _).mpr fun _ => by simp

private lemma sgn_base (v : FinPlace ℚ) : sgn p (diag (base v)) = 1 := by
  ext
  have h : sign inf (diag (base v) (.inf inf)) = 1 := by
    rw [Place.Infinity.sign_eq_one_iff]
    intro hv
    rw [diag_apply_val, base, Units.val_mk0, map_natCast, map_natCast]
    exact_mod_cast v.resPrime.property.pos
  simp [sgn_eq, h]

variable {p}

private lemma rat_fin (v : FinPlace ℚ) (x : v.place.Completionˣ) (w : PPlace ℚ p) :
    (rat p (single _ x) : ℚ_[p]) =
      (v.asIdeal.absNorm : ℚ_[p]) ^ v.ord x / proj w (single _ x) := by
  have hs : sgn p (single _ x) = 1 := by
    apply Units.ext
    rw [sgn_eq, single_ne (by simp), map_one]
    simp
  have h := via w _ (unitized v x)
  rw [map_div, rat_diag, div_one, map_div, hs, map_div, map_zpow, map_zpow, sgn_base, one_zpow,
    div_one, one_div, inv_div] at h
  rw [h, Units.val_div_eq_div_val, map_zpow, Units.val_zpow_eq_zpow_val, proj_diag,
    base, Units.val_mk0, Rat.cast_natCast, absNorm]

end CycloRat

open CycloRat

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

lemma cyclo_inf (v : InfinitePlace K) (x : (Place.inf v).Completionˣ) :
    (cyclo p (single _ x) : ℤ_[p]) = (sign v x : ℤ) := by
  apply Subtype.ext
  rw [cyclo_eq, normMap_single (Place.comap_inf _ _), rat_inf, sign_normMap,
    PadicInt.coe_intCast]

lemma cyclo_inf_neg_one {v : InfinitePlace K} (hv : v.IsReal) :
    cyclo p (single (.inf v) (-1)) = -1 := by
  apply Units.ext
  rw [cyclo_inf, sign_neg_one hv]
  simp

variable {p}

private lemma cyclo_fin_aux (u : PPlace ℚ p) {w : FinPlace ℚ} {v : FinPlace K}
    (h : v.place.comap (algebraMap ℚ K) = w.place) (x : v.place.Completionˣ) :
    ((cyclo p (single _ x) : ℤ_[p]) : ℚ_[p]) =
      (v.asIdeal.absNorm : ℚ_[p]) ^ v.ord x /
        u.ratEquiv (single _ (Place.normMap h x) u.place) := by
  have hw : v.comap (algebraMap ℚ K) = w := Place.fin.inj h
  rw [cyclo_eq, normMap_single h, rat_fin _ _ u, proj_eq, FinPlace.ord_normMap,
      FinPlace.absNorm_relF hw, Nat.cast_pow, zpow_mul, zpow_natCast]

lemma cyclo_away {v : FinPlace K} (hv : v.resPrime.val ≠ p) (x : v.place.Completionˣ) :
    ((cyclo p (single _ x) : ℤ_[p]) : ℚ_[p]) =
      (v.asIdeal.absNorm : ℚ_[p]) ^ v.ord x := by
  let u : PPlace ℚ p := Classical.ofNonempty
  have h : u.place ≠ (v.comap (algebraMap ℚ K)).place := by
    intro e
    have eu : u.val = _ := Place.fin.inj e
    exact hv (by simpa [eu] using u.property)
  rw [cyclo_fin_aux u (Place.comap_fin _ _), single_ne h, Units.val_one, map_one, div_one]

end OAI.NumberTheory.Transcendence.Arith.Idele
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Cyclo_Auxiliary
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.instFactPrimeQ _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsCyclicAlgEquivSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsAddHaarMeasureCompletionDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.SUnits.finite _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.Adele.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_diag _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_single _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.norm_coe_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.norm_coe_component _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_single _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Place.psi_ne_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Idèle character modulo m -/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open NumberField

variable {K : Type*} [Field K] [NumberField K]

namespace Idele

variable (m : ℕ) [NeZero m]

lemma cycloMod_inf_neg_one {v : InfinitePlace K} (hv : v.IsReal) :
    cycloMod m (single (.inf v) (-1)) = -1 := by
  have : cycloHat (single (.inf v) (-1)) = -1 := by funext; simp [cyclo_inf_neg_one _ hv]
  apply Units.ext
  change ZHat.mod m (cycloHat _) = _
  rw [this, map_neg, map_one]
  rfl

lemma cycloMod_away {v : FinPlace K} (hv : ¬ v.resPrime.val ∣ m)
    {x : v.place.Completionˣ} (hx : v.ord x = 1) :
    (cycloMod m (single _ x) : ZMod m) = v.asIdeal.absNorm := by
  change ZHat.mod m (cycloHat _) = _
  rw [← map_natCast (ZHat.mod m), ZHat.mod_eq, ZHat.dvd_iff]
  intro p
  simp only [Pi.sub_apply, Pi.natCast_apply, cycloHat_apply]
  by_cases h : v.resPrime.val = p.val
  · apply IsUnit.dvd
    rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
    exact p.property.coprime_iff_not_dvd.mpr (h ▸ hv)
  · have e : (cyclo p.val (single _ x) : ℤ_[p.val]) = v.asIdeal.absNorm := by
      apply Subtype.ext
      rw [cyclo_away h, hx, zpow_one, PadicInt.coe_natCast]
    rw [e, sub_self]
    exact dvd_zero _

end Idele

namespace CFT

lemma cycloHecke_apply {m : ℕ} [NeZero m] (φ : (ZMod m)ˣ →* qbar) (x : Idele K) :
    cycloHecke K φ x = φ (Idele.cycloMod m x) := rfl

theorem CycloAux.assemblyStep : CycloAux where
  exists_cyclo K _ m _ φ := by
    refine ⟨cycloHecke K φ, ?_, ?_⟩
    · intro v hv x hx z hz
      have h : Idele.cycloMod m (Idele.single _ x) = z :=
        Units.ext ((Idele.cycloMod_away m hv hx).trans hz.symm)
      rw [Hecke.component_apply, cycloHecke_apply, h]
    · intro v hv
      rw [Hecke.parity, Hecke.component_apply, cycloHecke_apply, Idele.cycloMod_inf_neg_one m hv]

end CFT

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Place_Below
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsAlgClosedRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sets of places above finite primes
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open NumberField
open scoped Classical

variable (K : Type*) [Field K] [NumberField K]
variable {L : Type*} [Field L] [NumberField L]

variable {K}

variable (K) in
lemma card_pPlaces_le (p : ℕ) [Fact p.Prime] : (pPlaces K p).card ≤ Module.finrank ℚ K := by
  rw [← Embeddings.card K (PadicAlgCl p), ← Finset.card_univ]
  refine Finset.card_le_card_of_surjOn (fun σ => (PPlace.ofEmb σ).val) fun v hv => ?_
  let w : PPlace K p := ⟨v, mem_pPlaces.mp hv⟩
  exact ⟨w.embedding, Finset.mem_univ _, congrArg Subtype.val w.ofEmb_embedding⟩

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Prime_Summable
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Convergence over prime ideals -/

section
open NumberField
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable (K : Type*) [Field K] [NumberField K]

lemma FinPlace.summable_absNorm {s : ℝ} (hs : 1 < s) :
    Summable (fun v : FinPlace K => (v.asIdeal.absNorm : ℝ) ^ (-s)) := by
  have h := (Real.summable_nat_rpow.mpr (neg_lt_neg hs)).mul_left (Module.finrank ℚ K : ℝ)
  let p (v : FinPlace K) := v.resPrime.val
  refine summable_of_sum_le (fun v => Real.rpow_nonneg (by positivity) _) fun S =>
    le_trans ?_ (h.sum_le_tsum (S.image p) (fun _ _ => by positivity))
  rw [← Finset.sum_fiberwise_of_maps_to (t := S.image p) (g := p)
    (fun _ hv => Finset.mem_image_of_mem _ hv)]
  refine Finset.sum_le_sum fun q hq => ?_
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hq
  refine le_trans (Finset.sum_le_card_nsmul _ _ ((p w : ℝ) ^ (-s)) ?_) ?_
  · intro v hv
    rw [← (Finset.mem_filter.mp hv).2, v.absNorm_eq]
    exact Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr v.resPrime.property.pos)
      (Nat.cast_le.mpr (Nat.le_self_pow v.f_pos.ne' _)) (neg_nonpos.mpr (zero_le_one.trans hs.le))
  · rw [nsmul_eq_mul]
    have : Fact (p w).Prime := ⟨w.resPrime.property⟩
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      ((Finset.card_le_card (fun _ hv => mem_pPlaces.mpr (Finset.mem_filter.mp hv).2)).trans
        (card_pPlaces_le K (p w)))) (by positivity)

end OAI.NumberTheory.Transcendence.Arith
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Thesis_L
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsCyclicAlgEquivSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCompactSpaceSubtypeGQpMemSubgroupLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteDimensionalPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteIndexGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsGaloisPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalInertia _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onH_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onRel_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.cycChar_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.norm_coe_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.norm_coe_component _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeHom_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_id _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Idele.count_ideal _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixedField_localGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixingSubgroup_localField _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.mem_localInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.norm_completionEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.apply_archConj _root_.OAI.NumberTheory.Transcendence.Arith.archConjK_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_one _root_.OAI.NumberTheory.Transcendence.Arith.coe_archConjK _root_.OAI.NumberTheory.Transcendence.Arith.coe_conjQ _root_.OAI.NumberTheory.Transcendence.Arith.conjQ_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.fin_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.dim_res _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.mem_above _root_.OAI.NumberTheory.Transcendence.Artin.res_refl _root_.OAI.NumberTheory.Transcendence.Artin.res_res _root_.OAI.NumberTheory.Transcendence.GKEquiv_apply _root_.OAI.NumberTheory.Transcendence.GK_apply_inclAlg _root_.OAI.NumberTheory.Transcendence.GKrel_self _root_.OAI.NumberTheory.Transcendence.GalLift.coe_pull _root_.OAI.NumberTheory.Transcendence.coe_inclAlg _root_.OAI.NumberTheory.Transcendence.coe_restrictRel _root_.OAI.NumberTheory.Transcendence.galRelEquiv_mk _root_.OAI.NumberTheory.Transcendence.inclAlg_restrictRel _root_.OAI.NumberTheory.Transcendence.ker_restrictRel _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Hecke L-functions — interface

Chosen as a meromorphic continuation of the Euler product (with fallback), unique
as meromorphic function in normal form; value at a pole defined to be zero.
`Thesis.LTheory` is the assembly node giving the continuation and its properties.
-/

section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith

universe u

variable {K : Type u} [Field K] [NumberField K]

namespace CFT.Hecke

variable (ψ : Hecke K) (S : Finset (FinPlace K))

lemma eulerDen_zero (v) : ψ.eulerDen v 0 = 1 - (ψ.euler v : ℂ) := by
  simp [eulerDen]

lemma analyticAt_eulerDen (v : FinPlace K) (s : ℂ) : AnalyticAt ℂ (ψ.eulerDen v) s := by
  have h : (v.asIdeal.absNorm : ℂ) ≠ 0 := by
    exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)
  unfold eulerDen
  simp_rw [Complex.cpow_def_of_ne_zero h]
  fun_prop

end CFT.Hecke

namespace CFT.Hecke

variable [Thesis.LTheory.{u}] (ψ : Hecke K) (S : Finset (FinPlace K))

lemma L_properties : ψ.LProperties := Thesis.LTheory.properties _

lemma isL_L : ψ.IsL S (ψ.L S) := ψ.L_properties.isL S

lemma L_meromorphicNFOn : MeromorphicNFOn (ψ.L S) univ :=
  (ψ.isL_L S).nf

lemma L_meromorphicNFAt (s) : MeromorphicNFAt (ψ.L S) s :=
  ψ.L_meromorphicNFOn S (mem_univ _)

lemma L_meromorphicAt (s) : MeromorphicAt (ψ.L S) s :=
  (ψ.L_meromorphicNFAt S s).meromorphicAt

lemma L_hasProd {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v => if v ∈ S then 1 else (ψ.eulerDen v s)⁻¹) (ψ.L S s) :=
  (ψ.isL_L S).euler s hs

lemma L_empty_hasProd {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v => (ψ.eulerDen v s)⁻¹) (ψ.L ∅ s) := by
  simpa using ψ.L_hasProd ∅ hs

lemma L_order_one : meromorphicOrderAt (ψ.L S) 1 = if ψ = 1 then ((-1 : ℤ) : WithTop ℤ) else 0 :=
  ψ.L_properties.order S

end CFT.Hecke
end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Prime_Density
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsCyclicAlgEquivSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCompactSpaceSubtypeGQpMemSubgroupLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteDimensionalPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteIndexGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsGaloisPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalInertia _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsAddHaarMeasureCompletionDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.SUnits.finite _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Adele.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_diag _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_single _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onH_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onRel_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.cycChar_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeHom_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_single _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixedField_localGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixingSubgroup_localField _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.mem_localInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.norm_completionEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Place.psi_ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.apply_archConj _root_.OAI.NumberTheory.Transcendence.Arith.archConjK_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_one _root_.OAI.NumberTheory.Transcendence.Arith.coe_archConjK _root_.OAI.NumberTheory.Transcendence.Arith.coe_conjQ _root_.OAI.NumberTheory.Transcendence.Arith.conjQ_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.dim_res _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.mem_above _root_.OAI.NumberTheory.Transcendence.Artin.res_refl _root_.OAI.NumberTheory.Transcendence.Artin.res_res _root_.OAI.NumberTheory.Transcendence.GKEquiv_apply _root_.OAI.NumberTheory.Transcendence.GK_apply_inclAlg _root_.OAI.NumberTheory.Transcendence.GKrel_self _root_.OAI.NumberTheory.Transcendence.GalLift.coe_pull _root_.OAI.NumberTheory.Transcendence.coe_inclAlg _root_.OAI.NumberTheory.Transcendence.coe_restrictRel _root_.OAI.NumberTheory.Transcendence.galRelEquiv_mk _root_.OAI.NumberTheory.Transcendence.inclAlg_restrictRel _root_.OAI.NumberTheory.Transcendence.ker_restrictRel _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Dirichlet density for finite families of Hecke characters

Using `Thesis.LTheory` (meromorphic continuation; order at 1), we compute
Dirichlet densities of primes (= finite places) with prescribed values of
a finite subgroup of Hecke characters. Used for the upper bound on norm
index (CFT) and topological density of Frobenius elements.

* `HasMean`: Dirichlet mean over primes of a number field.
* `hasMean_euler`: the mean of a Hecke character is zero unless trivial.
* `orthogonality`: the density theorem.
* One can freely delete the primes of absolute local degree > 1
  (`HasMean.degreeOne`).
-/

section
noncomputable section

open Filter Topology Set NumberField
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith.PrimeDensity

open CFT

universe u
variable {K : Type u} [Field K] [NumberField K]

lemma summable_weight {s : ℝ} (hs : 1 < s) :
    Summable (weight (K := K) s) :=
  FinPlace.summable_absNorm K hs

private lemma q_ge (v : FinPlace K) : 2 ≤ (v.asIdeal.absNorm : ℝ) := by
  exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v : 1 < v.asIdeal.absNorm)

private lemma q_pos (v : FinPlace K) : 0 < (v.asIdeal.absNorm : ℝ) :=
  lt_of_lt_of_le (by norm_num) (q_ge v)

lemma weight_pos (s : ℝ) (v : FinPlace K) : 0 < weight s v :=
  Real.rpow_pos_of_pos (q_pos v) _

lemma weight_anti (v : FinPlace K) {s t : ℝ} (h : t ≤ s) :
    weight s v ≤ weight t v :=
  Real.rpow_le_rpow_of_exponent_le (le_trans (by norm_num) (q_ge v)) (neg_le_neg h)

private lemma weight_cont (v : FinPlace K) :
    Continuous (weight · v) :=
  continuous_const.rpow continuous_id'.neg (fun _ => Or.inl (q_pos v).ne')

namespace HasMean

variable {f g : FinPlace K → ℂ} {x y : ℂ}

lemma zero : HasMean (fun _ : FinPlace K => (0 : ℂ)) 0 := by
  constructor
  · simp
  · simp

lemma add (hf : HasMean f x) (hg : HasMean g y) :
    HasMean (fun v => f v + g v) (x + y) := by
  constructor
  · intro s hs
    simp_rw [add_mul]
    exact (hf.summable hs).add (hg.summable hs)
  · refine (hf.tendsto.add hg.tendsto).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp_rw [add_mul, (hf.summable hs).tsum_add (hg.summable hs), add_div]

lemma const_mul (hf : HasMean f x) (c : ℂ) :
    HasMean (fun v => c * f v) (c * x) := by
  constructor
  · intro s hs
    simp_rw [mul_assoc]
    exact (hf.summable hs).mul_left _
  · simpa only [mul_assoc, tsum_mul_left, mul_div_assoc] using hf.tendsto.const_mul c

lemma sum {ι : Type*} (t : Finset ι)
    {F : ι → FinPlace K → ℂ} {L : ι → ℂ}
    (h : ∀ i ∈ t, HasMean (F i) (L i)) :
    HasMean (fun v => ∑ i ∈ t, F i v) (∑ i ∈ t, L i) := by
  induction t using Finset.induction_on with
  | empty => simpa using (zero (K := K))
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

end HasMean

private lemma approach_one : Tendsto (fun s : ℝ => s) (𝓝[>] 1) (𝓝 1) :=
  tendsto_nhdsWithin_of_tendsto_nhds tendsto_id

lemma scale_tendsto : Tendsto (fun s : ℝ => - Real.log (s - 1)) (𝓝[>] 1) atTop := by
  have h : Tendsto (fun s : ℝ => s - 1) (𝓝[>] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using approach_one.sub_const 1
    · filter_upwards [self_mem_nhdsWithin] with s hs using (sub_pos.mpr (show 1 < s from hs) : 0 < s - 1)
  exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h)

private lemma div_scale {F : ℝ → ℂ} {c : ℂ} (h : Tendsto F (𝓝[>] 1) (𝓝 c)) :
    Tendsto (fun s => F s / ↑(- Real.log (s - 1))) (𝓝[>] 1) (𝓝 0) := by
  simpa only [Function.comp_def, div_eq_mul_inv, Complex.ofReal_inv, Complex.ofReal_zero,
    mul_zero] using h.mul (tendsto_inv_atTop_zero.comp scale_tendsto).ofReal

private lemma weight_bound (z : ℂ) (v : FinPlace K) {s t : ℝ} (h : t ≤ s) :
    ‖z * weight s v‖ ≤ ‖z * weight t v‖ := by
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_pos _ v).le]
  exact mul_le_mul_of_nonneg_left (weight_anti _ h) (norm_nonneg _)

/-- No mean contribution from a series absolutely convergent at 1. -/
lemma hasMean_zero {f : FinPlace K → ℂ}
    (h : Summable (fun v => f v * weight 1 v)) :
    HasMean f 0 := by
  constructor
  · intro s hs
    exact h.norm.of_norm_bounded fun v => weight_bound _ _ hs.le
  · refine div_scale (c := ∑' v, f v * weight 1 v) ?_
    refine tendsto_tsum_of_dominated_convergence h.norm (fun v => ?_) ?_
    · exact tendsto_const_nhds.mul (((weight_cont v).tendsto 1).comp approach_one).ofReal
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact fun _ => weight_bound _ _ (le_of_lt hs)

lemma HasMean.of_sub {f g : FinPlace K → ℂ} {x : ℂ} (h : HasMean f x)
    (h' : Summable (fun v => (g v - f v) * weight 1 v)) :
    HasMean g x := by
  simpa using (hasMean_zero (f := fun v => g v - f v) h').add h

lemma HasMean.congr {f g : FinPlace K → ℂ} {x : ℂ} (h : HasMean f x)
    (h' : f =ᶠ[cofinite] g) :
    HasMean g x := by
  apply h.of_sub
  apply summable_zero.of_norm_bounded_eventually
  filter_upwards [h'] with _ hv
  simp [hv]


/-! ### Passing up an extension; primes of higher degree -/

/-- Pullback increases the sum of a nonnegative function on primes by at most the field degree. -/
lemma pullback_bound (L : Type*) [Field L] [NumberField L] [Algebra K L]
    {f : FinPlace K → ℝ} (hn : ∀ v, 0 ≤ f v) (hf : Summable f) :
    let g := f ∘ FinPlace.comap (algebraMap K L)
    Summable g ∧ ∑' w, g w ≤ Module.finrank K L * ∑' v, f v := by
  intro g
  let i := algebraMap K L
  let e := Equiv.sigmaFiberEquiv (FinPlace.comap i)
  let F v := ∑' w : FinPlace.Above i v, g w
  have h (v : FinPlace K) : F v ≤ Module.finrank K L * f v := by
    unfold F
    simp_rw [show ∀ w : FinPlace.Above i v, g w = f v from fun w => congrArg f w.prop]
    rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    apply mul_le_mul_of_nonneg_right _ (hn _)
    rw [Nat.cast_le, Fintype.card_congr (FinPlace.aboveEquiv i v),
      ← Place.sum_relDeg K L (Place.fin v), ← Finset.card_univ, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun _ _ => Place.relDeg_pos ..
  have hs : Summable F :=
    (hf.mul_left _).of_nonneg_of_le (fun _ => tsum_nonneg fun _ => hn _) h
  have hg : Summable (fun x => g (e x)) :=
    (summable_sigma_of_nonneg (fun _ => hn _)).mpr ⟨fun _ => (hasSum_fintype _).summable, hs⟩
  refine ⟨e.summable_iff.mp hg, ?_⟩
  rw [← e.tsum_eq g, hg.tsum_sigma, ← tsum_mul_left]
  exact hs.tsum_le_tsum h (hf.mul_left _)

/-- One can omit primes of absolute local degree > 1 when taking
Dirichlet means of bounded (here by 1) functions. -/
lemma HasMean.degreeOne {f : FinPlace K → ℂ} {x : ℂ}
    (h : HasMean f x) (hb : ∀ w, ‖f w‖ ≤ 1) :
    HasMean (fun w => if w.deg = 1 then f w else 0) x := by
  let i := algebraMap ℚ K
  apply h.of_sub
  refine (pullback_bound K (K := ℚ) (fun v => (weight_pos 2 v).le)
    (summable_weight (by norm_num))).1.of_norm_bounded_eventually ?_
  filter_upwards [FinPlace.eventually_relE i] with w he
  let v := w.comap i
  change _ ≤ weight 2 v
  split_ifs with hd
  · simpa using (weight_pos 2 v).le
  rw [zero_sub, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (weight_pos _ _).le]
  refine le_trans (mul_le_of_le_one_left (weight_pos _ _).le (hb _)) ?_
  have hdeg : w.deg = w.relF i := by
    change (Place.fin w).deg = _
    rw [Place.deg_eq (FinPlace.over (i := i) rfl), Place.rat_deg, one_mul,
      FinPlace.relDeg_fin, he, one_mul]
  have hl : 2 ≤ w.relF i := by
    rw [← hdeg]
    exact lt_of_le_of_ne (show 1 ≤ w.deg from w.deg_pos) (Ne.symm hd)
  rw [weight, weight, FinPlace.absNorm_relF (show w.comap i = v from rfl), Nat.cast_pow,
    ← Real.rpow_natCast_mul (q_pos v).le, mul_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (le_trans (by norm_num) (q_ge v))
    (neg_le_neg (by exact_mod_cast hl))


/-! ### The analytic input -/

open Complex in
/-- A continuous logarithm converges at an endpoint if its exponential has
a nonzero limit there. -/
private lemma log_limit {F : ℝ → ℂ} {a : ℝ} (hc : ContinuousOn F (Ioi a)) {z : ℂ}
    (hz : z ≠ 0) (h : Tendsto (fun s => exp (F s)) (𝓝[>] a) (𝓝 z)) :
    ∃ c, Tendsto F (𝓝[>] a) (𝓝 c) := by
  let u s := exp (F s) / z
  have h1 : Tendsto u (𝓝[>] a) (𝓝 1) := by simpa [hz] using h.div_const z
  obtain ⟨b, hab, hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (h1 (isOpen_slitPlane.mem_nhds one_mem_slitPlane))
  let g s := F s - log (u s)
  have cg : ContinuousOn g (Ioo a b) :=
    let fc := hc.mono (Ioo_subset_Ioi_self : Ioo a b ⊆ _)
    fc.sub ((fc.cexp.div_const _).clog fun _ hs => hb hs)
  have sub : g '' Ioo a b ⊆ exp ⁻¹' {z} := by
    rintro _ ⟨s, -, rfl⟩
    change exp (F s - log (exp (F s) / z)) = z
    rw [exp_sub, exp_log (div_ne_zero (exp_ne_zero _) hz), div_div_cancel₀ (exp_ne_zero _)]
  have singleton := (countable_singleton z).preimage_cexp.isTotallyDisconnected _
    sub (isPreconnected_Ioo.image _ cg)
  change a < b at hab
  obtain ⟨s₀, hs₀⟩ := nonempty_Ioo.mpr hab
  refine ⟨_, ((h1.clog one_mem_slitPlane).add_const (g s₀)).congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hab] with s hs
  rw [singleton (mem_image_of_mem _ hs₀) (mem_image_of_mem _ hs)]
  simp [g]

open Complex in
/-- Extract the limit of a (continuous) logarithm divided by the negative
log-scale from meromorphic order; `E` is an allowed correction. -/
private lemma log_order_limit {F E : ℝ → ℂ} (hc : ContinuousOn F (Ioi 1))
    {c : ℂ} (he : Tendsto E (𝓝[>] 1) (𝓝 c)) {L : ℂ → ℂ} (hL : MeromorphicAt L 1)
    {m : ℤ} (hm : meromorphicOrderAt L 1 = ↑(-m))
    (h : ∀ s : ℝ, 1 < s → exp (F s) = L s * exp (E s)) :
    Tendsto (fun s => F s / ↑(- Real.log (s - 1))) (𝓝[>] 1) (𝓝 m) := by
  obtain ⟨g, cg, nz, hg⟩ := (meromorphicOrderAt_eq_int_iff hL).mp hm
  let G s := F s + m * (Real.log (s - 1) : ℂ)
  have cG : ContinuousOn G (Ioi 1) :=
    hc.add (continuousOn_const.mul
      (continuous_ofReal.comp_continuousOn ((continuousOn_id.sub continuousOn_const).log
        fun _ hs => (sub_pos.mpr hs).ne')))
  have hG : Tendsto (fun s => exp (G s)) (𝓝[>] 1) (𝓝 (g 1 * exp c)) := by
    have t : Tendsto (ofReal) (𝓝[>] 1) (𝓝 1) := by simpa using approach_one.ofReal
    have u : Tendsto (ofReal) (𝓝[>] 1) (𝓝[≠] 1) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨t, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
      simpa using hs.ne'
    refine ((cg.continuousAt.tendsto.comp t).mul he.cexp).congr' ?_
    filter_upwards [self_mem_nhdsWithin, u.eventually hg] with s (hs : 1 < s) hgs
    dsimp [G]
    rw [exp_add, h s hs, hgs, smul_eq_mul, exp_int_mul,
      ← ofReal_exp, Real.exp_log (sub_pos.mpr hs), ofReal_sub, ofReal_one, zpow_neg]
    have nzs : ((s : ℂ) - 1) ^ m ≠ 0 := zpow_ne_zero _ (by exact_mod_cast (sub_pos.mpr hs).ne')
    field_simp
  obtain ⟨_, lim⟩ := log_limit cG (mul_ne_zero nz (exp_ne_zero _)) hG
  rw [← zero_add (m : ℂ)]
  refine ((div_scale lim).add_const _).congr' ?_
  filter_upwards [scale_tendsto.eventually (eventually_gt_atTop 0)] with s hs
  have nne : ((- Real.log (s - 1) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.ne'
  rw [div_add' _ _ _ nne, ofReal_neg]
  unfold G
  ring

section

open Complex
variable (ψ : Hecke K)

private lemma term_bound (v : FinPlace K) {s t : ℝ} (h : t ≤ s) :
    ‖term ψ s v‖ ≤ weight t v := by
  rw [term, norm_mul, norm_real, Real.norm_of_nonneg (weight_pos _ _).le]
  exact (mul_le_of_le_one_left (weight_pos _ _).le (ψ.norm_euler_le v)).trans (weight_anti _ h)

private lemma term_bound_half (v : FinPlace K) {s : ℝ} (hs : 1 ≤ s) :
    ‖term ψ s v‖ ≤ 1 / 2 := by
  refine (term_bound ψ v hs).trans ?_
  rw [weight, Real.rpow_neg_one, one_div]
  exact inv_anti₀ (by norm_num) (q_ge v)

private lemma term_cont (v : FinPlace K) : Continuous (term ψ · v) :=
  continuous_const.mul (continuous_ofReal.comp (weight_cont v))

private lemma sum_term_cont : ContinuousOn (fun s => ∑' v, term ψ s v) (Ioi 1) := by
  intro s hs
  obtain ⟨t, ht, hts⟩ := exists_between (show 1 < s from hs)
  apply tendsto_nhdsWithin_of_tendsto_nhds
  exact tendsto_tsum_of_dominated_convergence (summable_weight ht)
    (fun v => (term_cont ψ v).tendsto s)
    ((eventually_ge_nhds hts).mono fun _ h v => term_bound ψ v h)

private lemma error_bound (v : FinPlace K) {s : ℝ} (hs : 1 ≤ s) :
    ‖error ψ s v‖ ≤ weight 2 v := by
  have h := term_bound_half ψ v hs
  have hlog := norm_log_one_add_sub_self_le (z := -(term ψ s v)) (by rw [norm_neg]; linarith)
  rw [norm_neg, sub_neg_eq_add] at hlog
  calc
    _ ≤ _ := hlog
    _ ≤ weight 1 v ^ 2 * (1 / 2 : ℝ)⁻¹ / 2 := by
      have h1 := term_bound ψ v hs
      have hw := weight_pos 1 v
      have h2 : (1 / 2 : ℝ) ≤ 1 - ‖term ψ s v‖ := by linarith
      gcongr
    _ = _ := by
      rw [weight, weight, ← Real.rpow_mul_natCast (q_pos v).le]
      norm_num

private lemma slit (v : FinPlace K) {s : ℝ} (hs : 1 ≤ s) :
    1 - term ψ s v ∈ slitPlane := by
  left
  simp only [sub_re, one_re, sub_pos]
  exact lt_of_le_of_lt ((re_le_norm _).trans (term_bound_half ψ v hs)) (by norm_num)

private lemma sum_error_tendsto :
    Tendsto (fun s => ∑' v, error ψ s v) (𝓝[>] 1) (𝓝 (∑' v, error ψ 1 v)) := by
  refine tendsto_tsum_of_dominated_convergence (summable_weight (show (1 : ℝ) < 2 by norm_num))
    (fun v => ?_) ?_
  · have h := ((term_cont ψ v).tendsto 1).comp approach_one
    exact ((tendsto_const_nhds.sub h).clog (slit ψ v le_rfl)).add h
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s) v using error_bound ψ v hs.le

variable [Thesis.LTheory.{u}]

/-- Dirichlet mean value of a Hecke character (Euler values). -/
lemma hasMean_euler :
    HasMean (fun v => (ψ.euler v : ℂ)) (if ψ = 1 then 1 else 0) := by
  have ht {s : ℝ} (hs : 1 < s) : Summable (term ψ s) :=
    (summable_weight hs).of_norm_bounded fun v => term_bound ψ v le_rfl
  refine ⟨ht, ?_⟩
  let m : ℤ := if ψ = 1 then 1 else 0
  have hm : meromorphicOrderAt (ψ.L ∅) 1 = ↑(-m) := by
    rw [ψ.L_order_one]; unfold m; split <;> simp
  rw [show (if ψ = 1 then (1 : ℂ) else 0) = m by simp [m]]
  refine log_order_limit (sum_term_cont ψ) (sum_error_tendsto ψ)
    (ψ.L_meromorphicAt _ _) hm ?_
  intro s hs
  have he : Summable (error ψ s) :=
    (summable_weight (show (1 : ℝ) < 2 by norm_num)).of_norm_bounded fun v =>
      error_bound ψ v hs.le
  refine (ht hs).hasSum.cexp.unique ?_
  have euler := ψ.L_empty_hasProd (show 1 < (s : ℂ).re from hs)
  convert! euler.mul he.hasSum.cexp using 1
  all_goals try with_reducible_and_instances rfl
  funext v
  simp only [Function.comp_apply, error]
  have heq : ψ.eulerDen v s = 1 - term ψ s v := by
    rw [Hecke.eulerDen, term, weight, ofReal_cpow (q_pos v).le,
      ofReal_natCast, ofReal_neg]
  have hn := slitPlane_ne_zero (slit ψ v hs.le)
  rw [heq, exp_add, exp_log hn, inv_mul_cancel_left₀ hn]

end


/-! ### Orthogonality -/

private lemma avg_char {A : Type*} [Group A] [Fintype A] (t u : A →* qbar) :
    (Fintype.card A : qbar)⁻¹ * ∑ a, (t a)⁻¹ * u a =
      if ∀ a, u a = t a then 1 else 0 := by
  have hn (a : A) : t a ≠ 0 := (t.toHomUnits a).ne_zero
  split_ifs with h
  · simp [h, hn]
  obtain ⟨b, hb⟩ := not_forall.mp h
  suffices ∑ a, (t a)⁻¹ * u a = 0 by rw [this, mul_zero]
  by_contra hne
  have eq : (t b)⁻¹ * u b = 1 := by
    refine mul_right_cancel₀ hne ?_
    rw [one_mul, Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft b) (fun a => (t a)⁻¹ * u a)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Equiv.coe_mulLeft, map_mul, map_mul, mul_inv_rev]
    ring
  exact hb ((inv_mul_eq_one₀ (hn b)).mp eq).symm

variable [Thesis.LTheory.{u}]

lemma hasMean_one : HasMean (fun _ : FinPlace K => 1) 1 := by
  simpa [Hecke.euler_one] using hasMean_euler (1 : Hecke K)

lemma hasMean_varpi (ψ : Hecke K) :
    HasMean (fun v => (ψ (varpi v) : ℂ)) (if ψ = 1 then 1 else 0) := by
  apply (hasMean_euler ψ).congr
  filter_upwards [ψ.eventually_unramified] with _ hv
  rw [hv.euler_eq]
  rfl

/-- If `A` injects into the group of Hecke characters, primes inducing any
given character of `A` have Dirichlet density `1/#A`. -/
theorem orthogonality {A : Type*} [Group A] [Finite A] (ψ : A →* Hecke K)
    (hinj : Function.Injective ψ) (t : A →* qbar) :
    HasMean (fun v => if ∀ a, ψ a (varpi v) = t a then 1 else 0)
      (Nat.card A : ℂ)⁻¹ := by
  let := Fintype.ofFinite A
  have hone (a : A) : ψ a = 1 ↔ a = 1 := by rw [← map_one ψ, hinj.eq_iff]
  have hm := HasMean.sum Finset.univ (fun a _ =>
    (hasMean_varpi (ψ a)).const_mul (t a : ℂ)⁻¹)
  simp only [hone, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, if_true,
    map_one, IntermediateField.coe_one, inv_one] at hm
  rw [Nat.card_eq_fintype_card, ← mul_one ((Fintype.card A : ℂ)⁻¹)]
  refine (hm.const_mul _).congr (Eventually.of_forall fun v => ?_)
  have h := congrArg (fun z : qbar => (z : ℂ)) (avg_char t ((Hecke.eval (varpi v)).comp ψ))
  by_cases hh : ∀ a, ψ a (varpi v) = t a <;> simpa [hh] using h

end OAI.NumberTheory.Transcendence.Arith.PrimeDensity
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Prime_Chebotarev
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsAddHaarMeasureCompletionDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.SUnits.finite _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Adele.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_diag _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_single _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.cycChar_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_single _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Place.psi_ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.dim_res _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.mem_above _root_.OAI.NumberTheory.Transcendence.Artin.res_refl _root_.OAI.NumberTheory.Transcendence.Artin.res_res _root_.OAI.NumberTheory.Transcendence.GalLift.coe_pull _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local instance] OAI.starSubalgebraCommCStarAlgebra

/-!
# Upper norm inequality and (topological) Chebotarev

Assembly steps:

* `CFT.UpperNorm` (assuming `Thesis.LTheory`). For the Hecke characters of
  the norm quotient, impose value 1.
  `PrimeDensity.orthogonality` computes the Dirichlet density. On the other hand
  the resulting set includes all primes below degree-one primes of L, giving
  the upper norm inequality.
* `Local.FrobeniusDensity` (assuming `Thesis.LTheory` and `CFT.Reciprocity`).
  This topological version of Chebotarev is an existence/density-of-elements
  statement, not an asymptotic. Reduce to an abelian extension with prescribed
  values of Galois characters on Frobenius elements of degree-one primes.
  Reciprocity converts this to prescribing values of Hecke characters, then
  the analytic existence argument applies.
-/

noncomputable section

open Filter Topology Set NumberField
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith
open PrimeDensity

/-! ### Upper bound on norm index -/

namespace CFT

/-- A mean can increase by at most the field degree if pulling back
a nonnegative function (or taking a minorant). -/
private lemma le_pullback {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] {f : FinPlace K → ℂ} {g : FinPlace L → ℂ} {x y : ℂ}
    (hf : HasMean f x) (hg : HasMean g y) (hn : ∀ v, 0 ≤ (f v).re)
    (h : ∀ w, (g w).re ≤ (f (w.comap (algebraMap K L))).re) :
    y.re ≤ Module.finrank K L * x.re := by
  refine le_of_tendsto_of_tendsto
    ((Complex.continuous_re.tendsto _).comp hg.tendsto)
    (((Complex.continuous_re.tendsto _).comp hf.tendsto).const_mul _) ?_
  filter_upwards [self_mem_nhdsWithin,
    scale_tendsto.eventually (eventually_ge_atTop 0)] with s (hs : 1 < s) hscale
  dsimp
  rw [Complex.div_ofReal_re, Complex.div_ofReal_re, ← mul_div_assoc,
    Complex.re_tsum (hg.summable hs), Complex.re_tsum (hf.summable hs)]
  apply div_le_div_of_nonneg_right _ hscale
  obtain ⟨sum, le⟩ := pullback_bound L (f := fun v => (f v * weight s v).re)
    (by
      intro v
      simpa [Complex.mul_re] using mul_nonneg (hn v) (weight_pos s v).le)
    ((hf.summable hs).map Complex.reCLM Complex.reCLM.continuous)
  refine le_trans (Summable.tsum_le_tsum ?_ ?_ sum) le
  · intro w
    let i := algebraMap K L
    let v := w.comap i
    change _ ≤ (_ * weight s v : ℂ).re
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    refine mul_le_mul (h w) ?_ (weight_pos s w).le (hn _)
    rw [weight, weight, FinPlace.absNorm_relF (show w.comap i = v from rfl)]
    have hz := HeightOneSpectrum.one_lt_absNorm v
    exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (zero_lt_one.trans hz))
      (by exact_mod_cast Nat.le_self_pow (FinPlace.relF_pos i w).ne' _)
      (neg_nonpos.mpr (zero_lt_one.trans hs).le)
  · exact (hg.summable hs).map Complex.reCLM Complex.reCLM.continuous

theorem UpperNorm.assemblyStep [Thesis.LTheory.{0}] : UpperNorm := by
  intro K L _ _ _ _ _ _ hopen
  let i := algebraMap K L
  let U := Idele.diag.range ⊔ (Idele.normMap i).range
  change U.index ≤ _
  have hd : Idele.diag.range ≤ U := le_sup_left
  have hu : IsOpen (U : Set (Idele K)) := Subgroup.isOpen_mono le_sup_right hopen
  have := Idele.finiteIndex hu hd

  -- Density of the primes where all characters take value 1.
  let A := Hecke.ann U
  have hcard : Nat.card A = U.index := Hecke.card_ann hu hd
  have hpos : 0 < U.index := Nat.pos_of_ne_zero (Subgroup.FiniteIndex.index_ne_zero)
  have : Finite A := (Nat.card_pos_iff.mp (hcard.symm ▸ hpos)).2
  have hf := orthogonality A.subtype A.subtype_injective 1

  -- These include the contractions of all primes of absolute local degree one.
  have hg := (hasMean_one (K := L)).degreeOne (by simp)
  suffices (1 : ℝ) ≤ Module.finrank K L * (U.index : ℝ)⁻¹ by
    rw [← div_eq_mul_inv, one_le_div (by exact_mod_cast hpos)] at this
    exact_mod_cast this
  suffices (1 : ℂ).re ≤ Module.finrank K L * ((Nat.card A : ℂ)⁻¹).re by
    rwa [hcard, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re,
      Complex.one_re] at this
  refine le_pullback hf hg (by intro; split <;> simp) ?_
  intro w
  by_cases hw : w.deg = 1
  swap
  · rw [ite_eq_right hw]; split <;> simp

  -- At local degree one every element is a norm.
  let v := w.comap i
  have hcv : (Place.fin w).comap i = Place.fin v := FinPlace.over rfl
  have hr : (Place.fin w).relDeg i = 1 :=
    Nat.eq_one_of_mul_eq_one_left ((Place.deg_eq hcv).symm.trans hw)
  have hm : varpi v ∈ U := by
    apply (show (Idele.normMap i).range ≤ U from le_sup_right)
    refine ⟨Idele.single _ (Place.mapUnits hcv v.uniformizer), ?_⟩
    rw [Idele.normMap_single hcv, Place.normMap_mapUnits, hr, pow_one]
    rfl
  rw [ite_eq_left hw, ite_eq_left]
  intro a
  exact Hecke.mem_ann.mp a.prop hm

end CFT


/-! ### Density of Frobenius elements -/

open CFT

end OAI.NumberTheory.Transcendence.Arith
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Thesis_Local
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instDiscreteTopologySubtypeMemAddSubgroupPrincipal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instSecondCountableTopology _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instDiscreteTopologySubtypeMemSubgroupRangeUnitsDiag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instSecondCountableTopology _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsPretransitiveAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Arith.SUnits.finite _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instSecondCountableTopologyUnitsCompletion _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Adele.algebraMap_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_diag _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_single _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Adele.smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.apply_diag _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.coe_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_div _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_mul _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_pow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_zpow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.norm_coe_component _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.orderOf_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_twist _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_id _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_mul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_one _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_uniformizer _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.block_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.block_packs _root_.OAI.NumberTheory.Transcendence.Arith.Idele.classMap_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.count_ideal _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.diag_apply_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.diag_mem_restricted _root_.OAI.NumberTheory.Transcendence.Arith.Idele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.extend_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.extend_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.ideal_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.map_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.moduleCharacter_single _root_.OAI.NumberTheory.Transcendence.Arith.Idele.normMap_id _root_.OAI.NumberTheory.Transcendence.Arith.Idele.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.norm_completionEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_ratEquiv _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.ratEquiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Above.val_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.base_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_mapUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.deg_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subgroup_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subring_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.normMap_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.rat_deg _root_.OAI.NumberTheory.Transcendence.Arith.Place.rat_weight _root_.OAI.NumberTheory.Transcendence.Arith.Place.relDeg_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.relDeg_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.resEmb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.subgroup_inf _root_.OAI.NumberTheory.Transcendence.Arith.Place.subring_inf _root_.OAI.NumberTheory.Transcendence.Arith.Place.weight_smul _root_.OAI.NumberTheory.Transcendence.Arith.comap_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.fin_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.inf_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces _root_.OAI.NumberTheory.Transcendence.Artin.mem_above
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local instance] OAI.circleMeasurableSpace OAI.circleBorelSpace

/-! # Local Fourier data

The additive character ψ (positive sign at infinity), module and Haar measures,
Fourier with negative sign and self-dual normalization, and test functions.
-/

section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K]

open Thesis

namespace Place

variable (v : Place K)

lemma psi_inf (w : InfinitePlace K) (x) :
    (inf w).psi x = phase (Infinity.localTrace w x) := rfl

lemma psi_inf_real {w : InfinitePlace K} (hw : w.IsReal) (x) :
    (inf w).psi x = phase (Infinity.equivReal hw x) := by
  rw [psi_inf]
  congr 1
  change _ * (Infinity.embedding w x).re = _
  rw [← Infinity.coe_equivReal hw, Complex.ofReal_re]
  simp [InfinitePlace.mult, hw]

lemma moduleCharacter_pos (x : v.Completionˣ) : 0 < v.moduleCharacter x := by
  rw [moduleCharacter_def]; exact pow_pos (norm_pos_iff.mpr x.ne_zero) _

lemma test_zero : v.Test (fun _ => 0) := by
  cases v with
  | inf w => exact ⟨0,rfl⟩
  | fin w => exact ⟨.const 0, .zero⟩

variable {v} {f g : v.Completion → ℂ}

lemma Test.add (hf : v.Test f) (hg : v.Test g) : v.Test (fun x => f x + g x) := by
  cases v with
  | inf w =>
    obtain ⟨f,rfl⟩ := hf
    obtain ⟨g,rfl⟩ := hg
    exact ⟨f+g,rfl⟩
  | fin w => exact ⟨hf.1.add hg.1, hf.2.add hg.2⟩

lemma Test.const_mul (hf : v.Test f) (z : ℂ) : v.Test (fun x => z * f x) := by
  cases v with
  | inf w =>
    obtain ⟨f,rfl⟩ := hf
    exact ⟨z • f,rfl⟩
  | fin w =>
    exact ⟨hf.1.comp (z * ·), hf.2.mul_left (f := fun _ => z)⟩

lemma Test.continuous (hf : v.Test f) : Continuous f := by
  cases v with
  | inf w =>
    obtain ⟨f,rfl⟩ := hf
    exact f.continuous
  | fin w => exact hf.1.continuous

lemma Test.integrable (hf : v.Test f) : Integrable f v.dx := by
  cases v with
  | inf w =>
    obtain ⟨f,rfl⟩ := hf
    exact f.integrable
  | fin w => exact hf.continuous.integrable_of_hasCompactSupport hf.2

lemma Test.dilate (hf : v.Test f) (a : v.Completionˣ) :
    v.Test (fun x => f (a * x)) := by
  cases v with
  | inf w =>
    obtain ⟨f,rfl⟩ := hf
    let e := ((LinearEquiv.smulOfUnit (M := (inf w).Completion) a).restrictScalars ℝ).toContinuousLinearEquiv
    exact ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e f, rfl⟩
  | fin w =>
    let e := Homeomorph.mulLeft₀ _ a.ne_zero
    exact ⟨hf.1.comp_continuous e.continuous, hf.2.comp_homeomorph e⟩

lemma test_indicator {w : FinPlace K} {s : Set (fin w).Completion}
    (hc : IsCompact s) (ho : IsOpen s) (z : ℂ) :
    (fin w).Test (s.indicator (fun _ => z)) := by
  refine ⟨?_, .of_support_subset_isCompact hc support_indicator_subset⟩
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  by_cases hx : x ∈ s
  · filter_upwards [ho.mem_nhds hx] with y hy
    simp [hx,hy]
  filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hx] with y hy
  simp [hx, show y ∉ s from hy]

lemma test_basic (w : FinPlace K) : (fin w).Test (fin w).basic := by
  rw [basic, show {x : (fin w).Completion | ‖x‖ ≤ 1} = Metric.closedBall 0 1 by
    ext; simp]
  exact test_indicator (isCompact_closedBall ..)
    (IsUltrametricDist.isClopen_closedBall _ one_ne_zero).isOpen _

lemma Test.norm_decay (hf : v.Test f) (n : ℕ) :
    ∃ C, ∀ x, ‖x‖ ^ n * ‖f x‖ ≤ C := by
  cases v with
  | inf w =>
    obtain ⟨f,rfl⟩ := hf
    simpa using! f.decay' n 0
  | fin w =>
    let g (x : (fin w).Completion) := ‖x‖ ^ n
    have h : HasCompactSupport (fun x => g x * ‖f x‖) :=
      hf.2.norm.mul_left (f := g)
    obtain ⟨C,hC⟩ := h.exists_bound_of_continuous
      ((continuous_norm.pow _).mul hf.continuous.norm)
    exact ⟨C, fun x => (le_abs_self _).trans (hC x)⟩

lemma Test.decay (hf : v.Test f) (n : ℕ) :
    ∃ C, 0 < C ∧ ∀ x, max 1 (v.moduleCharacter x) ^ n * ‖f x‖ ≤ C := by
  obtain ⟨C,hC⟩ := hf.norm_decay (v.deg*n)
  obtain ⟨D,hD⟩ := hf.norm_decay 0
  refine ⟨max 1 (max C D), lt_of_lt_of_le zero_lt_one (le_max_left ..), fun x => ?_⟩
  refine le_trans ?_ (le_max_right ..)
  rcases le_total 1 (v.moduleCharacter x) with h|h
  · rw [max_eq_right h, moduleCharacter_def, ← pow_mul]
    exact (hC x).trans (le_max_left ..)
  · rw [max_eq_left h]
    refine le_trans ?_ (le_max_right ..)
    simpa using hD x

lemma basic_eq_one (x : v.Completion) (hx : ‖x‖ ≤ 1) : v.basic x = 1 :=
  indicator_of_mem (s := {x : v.Completion | ‖x‖ ≤ 1}) hx _

lemma basic_dilate (a : v.Completion) (ha : ‖a‖ = 1) (x) :
    v.basic (a*x) = v.basic x := by
  simp only [basic, indicator, mem_ofPred, norm_mul, ha, one_mul]

lemma basic_decay (n : ℕ) (x : v.Completion) :
    max 1 (v.moduleCharacter x) ^ n * ‖v.basic x‖ ≤ 1 := by
  by_cases hx : ‖x‖ ≤ 1
  · rw [moduleCharacter_def, max_eq_left (pow_le_one₀ (norm_nonneg x) hx), basic_eq_one x hx]
    simp
  simp [basic,hx]

end Place
end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Thesis_Global
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instDiscreteTopologySubtypeMemAddSubgroupPrincipal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsCyclicAlgEquivSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instDiscreteTopologySubtypeMemSubgroupRangeUnitsDiag _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCompactSpaceSubtypeGQpMemSubgroupLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteDimensionalPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteIndexGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsGaloisPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalInertia _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsPretransitiveAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Arith.SUnits.finite _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Adele.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_diag _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_single _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onH_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onRel_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.cycChar_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.norm_coe_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.norm_coe_component _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeHom_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_id _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.block_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.block_packs _root_.OAI.NumberTheory.Transcendence.Arith.Idele.classMap_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.count_ideal _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.diag_mem_restricted _root_.OAI.NumberTheory.Transcendence.Arith.Idele.extend_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.extend_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.ideal_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.map_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.normMap_id _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixedField_localGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixingSubgroup_localField _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.mem_localInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.norm_completionEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_ratEquiv _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.ratEquiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Above.val_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.base_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_mapUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.deg_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.normMap_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.relDeg_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.relDeg_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.resEmb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.weight_smul _root_.OAI.NumberTheory.Transcendence.Arith.apply_archConj _root_.OAI.NumberTheory.Transcendence.Arith.archConjK_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_one _root_.OAI.NumberTheory.Transcendence.Arith.coe_archConjK _root_.OAI.NumberTheory.Transcendence.Arith.coe_conjQ _root_.OAI.NumberTheory.Transcendence.Arith.comap_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.conjQ_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.fin_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.inf_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.dim_res _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.mem_above _root_.OAI.NumberTheory.Transcendence.Artin.res_refl _root_.OAI.NumberTheory.Transcendence.Artin.res_res _root_.OAI.NumberTheory.Transcendence.GKEquiv_apply _root_.OAI.NumberTheory.Transcendence.GK_apply_inclAlg _root_.OAI.NumberTheory.Transcendence.GKrel_self _root_.OAI.NumberTheory.Transcendence.GalLift.coe_pull _root_.OAI.NumberTheory.Transcendence.coe_inclAlg _root_.OAI.NumberTheory.Transcendence.coe_restrictRel _root_.OAI.NumberTheory.Transcendence.galRelEquiv_mk _root_.OAI.NumberTheory.Transcendence.inclAlg_restrictRel _root_.OAI.NumberTheory.Transcendence.ker_restrictRel _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Global tests and twists

Tests here are pure tensors, basic at almost every place.
-/

section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K]

open Function

namespace RProd

/- Elementary helpers -/

open scoped RestrictedProduct

lemma continuous_tensor {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    {A : (i : ι) → Set (X i)} {M : Type*} [CommMonoid M] [TopologicalSpace M]
    [ContinuousMul M]
    (ha : ∀ i, IsOpen (A i)) (f : ∀ i, X i → M) (hc : ∀ i, Continuous (f i))
    (h : ∀ᶠ i in cofinite, ∀ x ∈ A i, f i x = 1) :
    Continuous (fun x : Πʳ i, [X i, A i] => ∏ᶠ i, f i (x i)) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  let S := {i | x i ∈ A i ∧ ∀ y ∈ A i, f i y = 1}
  have hs : Sᶜ.Finite := x.2.and h
  have nh : {y : Πʳ i, [X i, A i] | ∀ i ∈ S, y i ∈ A i} ∈ 𝓝 x :=
    (RestrictedProduct.isOpen_forall_imp_mem ha).mem_nhds fun i hi => hi.1
  have hf : Continuous (fun y : Πʳ i, [X i, A i] => ∏ i ∈ hs.toFinset, f i (y i)) :=
    continuous_finsetProd _ fun i _ => (hc i).comp (RestrictedProduct.continuous_eval i)
  refine hf.continuousAt.congr ?_
  filter_upwards [nh] with y hy
  refine (finprod_eq_prod_of_mulSupport_subset _ ?_).symm
  rw [hs.coe_toFinset]
  intro i hi his
  exact hi (his.2 _ (hy i his))

end RProd

namespace Adele

@[fun_prop] lemma continuous_height : Continuous (height (K := K)) := by
  apply RProd.continuous_tensor Place.isOpen_subring (fun v x => max 1 (Place.moduleCharacter v x))
  · intro v; fun_prop
  filter_upwards [Place.eventually_not_isInf] with v hv x hx
  exact max_eq_left (pow_le_one₀ (norm_nonneg x) ((v.mem_subring _).mp hx hv))

lemma finite_height (x : Adele K) :
    HasFiniteMulSupport (fun v => max 1 (Place.moduleCharacter v (x v))) :=
  show ∀ᶠ v in cofinite, max 1 (Place.moduleCharacter v (x v)) = 1 by
    filter_upwards [x.eventually_norm_le] with v hv
    exact max_eq_left (pow_le_one₀ (norm_nonneg _) hv)

lemma one_le_height (x : Adele K) : 1 ≤ x.height :=
  one_le_finprod (fun _ => le_max_left ..)

lemma height_pos (x : Adele K) : 0 < x.height :=
  zero_lt_one.trans_le x.one_le_height

end Adele

namespace Idele

@[fun_prop] lemma continuous_moduleCharacter : Continuous (moduleCharacter (K := K)) := by
  apply RProd.continuous_tensor Place.isOpen_subgroup
    (fun v x => v.moduleCharacter x)
  · intro v; fun_prop
  filter_upwards [Place.eventually_not_isInf] with v hv x hx
  rw [Place.moduleCharacter_def, (v.mem_subgroup _).mp hx hv, one_pow]

instance instSigmaFiniteClassSlice : SigmaFinite (classSlice K) := by
  unfold classSlice
  first | (set_option synthInstance.maxHeartbeats 20000 in infer_instance) | exact Measure.isProbabilityMeasure_map (by first | fun_prop | assumption | (apply Measurable.aemeasurable; solve_by_elim) | (apply Continuous.aemeasurable; solve_by_elim) | (apply MeasureTheory.MeasurePreserving.aemeasurable; solve_by_elim) | (apply MeasureTheory.Measure.QuasiMeasurePreserving.aemeasurable; solve_by_elim) | exact (continuous_eval_const _).aemeasurable | (apply Measurable.aemeasurable; measurability) | measurability)

end Idele

namespace Thesis

variable {f : Tests K}

lemma Test.eventually_one (hf : Test f) :
    ∀ᶠ v : Place K in cofinite, ∀ x ∈ v.subring, f v x = 1 := by
  filter_upwards [hf.basic, Place.eventually_not_isInf] with v hv hv' x hx
  rw [hv]
  exact Place.basic_eq_one _ ((v.mem_subring _).mp hx hv')

lemma Test.finite (hf : Test f) (x : Adele K) :
    HasFiniteMulSupport (fun v => f v (x v)) :=
  show ∀ᶠ v in cofinite, f v (x v) = 1 by
    filter_upwards [hf.eventually_one, x.eventually_mem] with v hv hx
    exact hv _ hx

lemma Test.continuous (hf : Test f) : Continuous (tensor f) :=
  RProd.continuous_tensor Place.isOpen_subring f (fun v => (hf.each v).continuous) hf.eventually_one

lemma Test.dilate (hf : Test f) (t : Idele K) : Test (Thesis.dilate f t) where
  each v := (hf.each v).dilate (t v)
  basic := by
    filter_upwards [hf.basic, t.eventually_norm_eq] with v hv ht
    funext x
    rw [Thesis.dilate, hv, Place.basic_dilate _ ht]

end Thesis

namespace Thesis

lemma val_unitOf {F : Type*} [GroupWithZero F] {x : F} (hx : x ≠ 0) :
    (unitOf x).val = x := by
  rw [unitOf, dite_eq_left hx]; rfl

lemma continuousAt_unitOf {F : Type*} [NormedField F] {x : F} (hx : x ≠ 0) :
    ContinuousAt unitOf x := by
  rw [Units.isEmbedding_val₀.isInducing.continuousAt_iff]
  exact continuousAt_id.congr (by
    filter_upwards [eventually_ne_nhds hx] with y hy
    exact (val_unitOf hy).symm)

end Thesis
open Thesis

namespace CFT

lemma Char.unitTest_val (v : Place K) (χ : Char v.Completionˣ) (x : v.Completionˣ) :
    χ.unitTest v x = if ‖x.val‖ = 1 then (χ x : ℂ) else 0 := by simp [unitTest]

lemma Char.test_unitTest (v : FinPlace K) (χ : Char (Place.fin v).Completionˣ) :
    (Place.fin v).Test (χ.unitTest (Place.fin v)) := by
  constructor
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    by_cases hx : ‖x‖ = 1
    · have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by simp [hx])
      have ho : IsOpen (Metric.sphere (0 : (Place.fin v).Completion) 1) :=
        IsUltrametricDist.isOpen_sphere _ one_ne_zero
      filter_upwards [ho.mem_nhds (x := x) (by simpa),
        (continuousAt_unitOf hx0).eventually
          (χ.locallyConstant.eventually_eq (unitOf x))] with y hy hχ
      simp [unitTest,hx,show ‖y‖ = 1 by simpa using hy,hχ]
    filter_upwards [continuous_norm.continuousAt.eventually (eventually_ne_nhds hx)]
      with y hy
    simp [unitTest,hx,hy]
  · refine .of_support_subset_isCompact (isCompact_sphere 0 1) ?_
    intro x hx
    by_contra hn
    exact hx (ite_eq_right (by simpa using hn))

namespace Hecke

variable (ψ : Hecke K)

lemma zetaTwist_apply (s : ℂ) (t) :
    ψ.zetaTwist s t = (ψ t : ℂ) * (Idele.moduleCharacter t : ℂ)^s := rfl

@[fun_prop] lemma continuous_zetaTwist (s : ℂ) : Continuous (ψ.zetaTwist s) :=
  (continuous_subtype_val.comp ψ.continuous).mul
    ((Complex.continuous_ofReal.comp Idele.continuous_moduleCharacter).cpow continuous_const
      (fun t => Complex.ofReal_mem_slitPlane.mpr (Idele.moduleCharacter_pos t)))

@[simp] lemma zetaTwist_diag (s) (x : Kˣ) : ψ.zetaTwist s (Idele.diag x) = 1 := by
  simp [zetaTwist_apply]

lemma localTwist_apply (v : Place K) (s) (x) :
    ψ.localTwist v s x = (ψ.component v x : ℂ) * (v.moduleCharacter x : ℂ)^s := by
  rw [localTwist, MonoidHom.comp_apply, zetaTwist_apply, Idele.moduleCharacter_single]
  rfl

@[fun_prop] lemma continuous_localTwist (v : Place K) (s : ℂ) :
    Continuous (ψ.localTwist v s) :=
  (ψ.continuous_zetaTwist s).comp (Idele.continuous_single v)

end Hecke
end CFT
end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Thesis_LocalHaar
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instDiscreteTopologySubtypeMemAddSubgroupPrincipal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instDiscreteTopologySubtypeMemSubgroupRangeUnitsDiag _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsPretransitiveAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Arith.SUnits.finite _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Adele.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_diag _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_single _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.norm_coe_component _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_id _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.block_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.block_packs _root_.OAI.NumberTheory.Transcendence.Arith.Idele.classMap_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.count_ideal _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.diag_mem_restricted _root_.OAI.NumberTheory.Transcendence.Arith.Idele.extend_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.extend_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.ideal_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.map_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.normMap_id _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.norm_completionEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_ratEquiv _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.ratEquiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Above.val_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.base_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_mapUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.deg_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.normMap_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.relDeg_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.relDeg_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.resEmb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.weight_smul _root_.OAI.NumberTheory.Transcendence.Arith.comap_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.fin_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.inf_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces _root_.OAI.NumberTheory.Transcendence.Artin.mem_above
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local Haar module

Scaling of `dx` by the module character, normalization of `dmul`. Also local integrability
and estimates for height and Mellin integrals via contraction.
-/

section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith.Place

variable {K : Type*} [Field K] [NumberField K]

open scoped Pointwise NNReal ENNReal
open Metric Thesis

lemma dx_fin_closedBall_one (v : FinPlace K) :
    (fin v).dx (closedBall 0 1) =
      v.asIdeal.absNorm * (fin v).dx (ball 0 1) := by
  let : v.asIdeal.IsMaximal := v.isMaximal
  let : Fintype (𝓞 K ⧸ v.asIdeal) := Fintype.ofFinite _
  choose r hr using (Ideal.Quotient.mk_surjective (I := v.asIdeal))
  let j (a : 𝓞 K) := algebraMap K (fin v).Completion (a : K)
  have hdist (a b : 𝓞 K) :
      dist (j a) (j b) < 1 ↔ Ideal.Quotient.mk v.asIdeal a = Ideal.Quotient.mk v.asIdeal b := by
    rw [Ideal.Quotient.eq, ← FinPlace.abv_lt_one_iff]
    simp [j, dist_eq_norm, ← map_sub]
  have d : Pairwise (Function.onFun Disjoint (fun i => ball (j (r i)) 1)) := by
    intro i k ne
    refine disjoint_left.mpr fun x h h' => ne ?_
    have e := (hdist (r i) (r k)).mp ((IsUltrametricDist.dist_triangle_max _ x _).trans_lt
      (max_lt (by rw [dist_comm]; exact h) h'))
    rwa [hr,hr] at e
  have cover : closedBall 0 1 = ⋃ i, ball (j (r i)) 1 := by
    ext x
    rw [mem_closedBall, mem_iUnion]
    constructor
    · intro hx
      rw [dist_zero_right] at hx
      obtain ⟨a,ha⟩ := v.approx_integer x hx zero_lt_one
      refine ⟨Ideal.Quotient.mk v.asIdeal a, (IsUltrametricDist.dist_triangle_max x (j a) _).trans_lt
        (max_lt (by rw [dist_comm, dist_eq_norm]; exact ha)
          ((hdist ..).mpr (hr _).symm))⟩
    · rintro ⟨i,hi⟩
      refine (IsUltrametricDist.dist_triangle_max x (j (r i)) _).trans (max_le (le_of_lt hi) ?_)
      simpa [j] using v.abv_le_one (r i)
  rw [cover, measure_iUnion d (fun i => measurableSet_ball)]
  have vol (x) : (fin v).dx (ball x 1) = (fin v).dx (ball 0 1) := by
    rw [← vadd_ball_zero 1 x, measure_vadd]
  simp_rw [show ∀ i, _ from fun i => vol (j (r i))]
  let := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  rfl

variable (v : Place K)

lemma distrib_eq (a : v.Completionˣ) :
    (distribHaarChar v.Completion a : ℝ≥0∞) =
      v.dx (ball 0 ‖a.val‖) / v.dx (ball 0 1) := by
  rw [distribHaarChar_eq_div (measure_ball_pos v.dx 0 zero_lt_one).ne'
    measure_ball_lt_top.ne, Units.smul_def, smul_unitBall a.ne_zero]

private lemma distrib_real_of {a : v.Completionˣ} (r : ℝ) (hr : 0 ≤ r)
    (h : v.dx (ball 0 ‖a.val‖) = ENNReal.ofReal r * v.dx (ball 0 1)) :
    (distribHaarChar v.Completion a : ℝ) = r := by
  rw [← ENNReal.coe_toReal]
  rw [distrib_eq, h, ENNReal.mul_div_cancel_right (measure_ball_pos _ _ zero_lt_one).ne'
    measure_ball_lt_top.ne, ENNReal.toReal_ofReal hr]

private lemma distrib_step (w : FinPlace K) (a : (fin w).Completionˣ) (ha : ‖a.val‖ = w.step) :
    (distribHaarChar (fin w).Completion a : ℝ) = w.step ^ w.deg := by
  rw [w.step_pow_deg]
  apply distrib_real_of _ _ (by positivity)
  have heq : ball (0 : (fin w).Completion) w.step = closedBall 0 1 := by
    ext x; simpa using w.norm_lt_step_iff x
  rw [ha, heq, dx_fin_closedBall_one, ENNReal.ofReal_natCast]

lemma distribHaarChar_eq (a : v.Completionˣ) :
    (distribHaarChar v.Completion a : ℝ) = v.moduleCharacter a := by
  cases v with
  | inf w =>
    apply distrib_real_of _ _ ((inf w).moduleCharacter_nonneg _)
    rw [Measure.addHaar_ball _ _ (norm_nonneg _), Infinity.finrank]
    rfl
  | fin w =>
    obtain ⟨n,hn⟩ := w.norm_eq_step a.ne_zero
    obtain ⟨b,hb⟩ := w.ord_surjective (-1)
    have hb' : ‖b.val‖ = w.step := by rw [w.norm_eq, hb, neg_neg, zpow_one]
    have e : distribHaarChar (fin w).Completion a = distribHaarChar (fin w).Completion (b^n) := by
      apply ENNReal.coe_injective
      rw [distrib_eq, distrib_eq, Units.val_zpow_eq_zpow_val, norm_zpow, hb', hn]
    rw [e, map_zpow, NNReal.coe_zpow, distrib_step _ _ hb', moduleCharacter_def, hn, deg_fin,
      ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]

lemma dx_smul (a : v.Completionˣ) (s : Set v.Completion) :
    v.dx (a • s) = ENNReal.ofReal (v.moduleCharacter a) * v.dx s := by
  rw [← distribHaarChar_mul, ← distribHaarChar_eq, ENNReal.ofReal_coe_nnreal]

lemma map_mul_dx (a : v.Completionˣ) :
    Measure.map (fun x => a.val * x) v.dx =
      ENNReal.ofReal ((v.moduleCharacter a)⁻¹) • v.dx := by
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs]
  change v.dx ((a • ·) ⁻¹' s) = _
  rw [preimage_smul, dx_smul, Units.val_inv_eq_inv_val, map_inv₀]
  rfl

lemma integral_mul_dx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : v.Completionˣ) (f : v.Completion → E) :
    ∫ x, f (a.val * x) ∂v.dx = (v.moduleCharacter a)⁻¹ • ∫ x, f x ∂v.dx := by
  have he : MeasurableEmbedding (a.val * ·) :=
    (Homeomorph.mulLeft₀ _ a.ne_zero).measurableEmbedding
  rw [← he.integral_map, map_mul_dx, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_pos.mpr (v.moduleCharacter_pos _)).le]

lemma fourier_dilate (f : v.Completion → ℂ) (a : v.Completionˣ) (x) :
    v.fourier (fun y => f (a.val * y)) x =
      ((v.moduleCharacter a : ℝ) : ℂ)⁻¹ * v.fourier f (a.val⁻¹ * x) := by
  unfold fourier
  rw [← Complex.ofReal_inv, ← Complex.real_smul, ← integral_mul_dx]
  congr 1
  funext y
  rw [mul_mul_mul_comm, inv_mul_cancel₀ a.ne_zero, one_mul]

lemma measurableEmbedding_val : MeasurableEmbedding (Units.val : v.Completionˣ → _) :=
  Units.isOpenEmbedding_val.measurableEmbedding

lemma map_unitsDx : v.unitsDx.map Units.val = v.dx := by
  rw [unitsDx, v.measurableEmbedding_val.map_comap]
  apply Measure.restrict_eq_self_of_ae_mem
  filter_upwards [show ∀ᵐ x ∂v.dx, x ≠ 0 by simp [ae_iff]] with x hx
  exact ⟨Units.mk0 x hx, rfl⟩

lemma map_mul_unitsDx (a : v.Completionˣ) :
    v.unitsDx.map (a * ·) = ENNReal.ofReal ((v.moduleCharacter a)⁻¹) • v.unitsDx := by
  have h := v.measurableEmbedding_val
  apply h.map_injective
  rw [Measure.map_smul, map_unitsDx, ← map_mul_dx]
  conv_rhs =>
    rw [← map_unitsDx, Measure.map_map (by fun_prop) h.measurable]
  · rw [Measure.map_map h.measurable (by fun_prop)]
    rfl

instance instIsFiniteMeasureOnCompactsUnitsCompletionUnitsDx : IsFiniteMeasureOnCompacts v.unitsDx := by
  constructor
  intro s hs
  rw [unitsDx, v.measurableEmbedding_val.comap_apply]
  exact (hs.image Units.continuous_val).measure_lt_top

private lemma densityDmul_def :
    v.densityDmul = v.unitsDx.withDensity v.weightDmul := rfl

private lemma weightDmul_pos (a) : 0 < v.weightDmul a :=
  ENNReal.ofReal_pos.mpr (inv_pos.mpr (v.moduleCharacter_pos _))

private lemma weightDmul_fin (a) : v.weightDmul a < ∞ := ENNReal.ofReal_lt_top

private lemma weightDmul_mul (a b) :
    v.weightDmul (a*b) = v.weightDmul a * v.weightDmul b := by
  rw [weightDmul, Units.val_mul, map_mul, mul_inv,
    ENNReal.ofReal_mul (inv_pos.mpr (v.moduleCharacter_pos _)).le]
  rfl

lemma continuous_inv_moduleCharacter :
    Continuous (fun a : v.Completionˣ => (v.moduleCharacter a)⁻¹) :=
  Continuous.inv₀ (by fun_prop) (fun a => (v.moduleCharacter_pos a).ne')

private lemma weightDmul_measurable : Measurable v.weightDmul :=
  (ENNReal.continuous_ofReal.comp v.continuous_inv_moduleCharacter).measurable

instance instIsHaarMeasureUnitsCompletionDensityDmul : v.densityDmul.IsHaarMeasure := by
  rw [densityDmul_def]
  have : IsLocallyFiniteMeasure (v.unitsDx.withDensity v.weightDmul) :=
    IsLocallyFiniteMeasure.withDensity_ofReal v.continuous_inv_moduleCharacter
  have : (v.unitsDx.withDensity v.weightDmul).IsOpenPosMeasure :=
    (withDensity_absolutelyContinuous' v.weightDmul_measurable.aemeasurable
      (Eventually.of_forall fun a => (v.weightDmul_pos a).ne')).isOpenPosMeasure
  refine { map_mul_left_eq_self := fun a => ?_ }
  ext s hs
  have hm : Measurable (a * ·) := by fun_prop
  rw [Measure.map_apply hm hs, withDensity_apply _ (hm hs), withDensity_apply _ hs]
  apply (ENNReal.mul_right_inj (v.weightDmul_pos a).ne' (v.weightDmul_fin a).ne).mp
  have h := setLIntegral_map (μ := v.unitsDx) hs v.weightDmul_measurable hm
  simp_rw [map_mul_unitsDx, Measure.restrict_smul, lintegral_smul_measure, weightDmul_mul] at h
  rw [lintegral_const_mul' _ _ (v.weightDmul_fin _).ne] at h
  exact h.symm

lemma dmul_of_isInf (hv : v.IsInf) : v.dmul = v.densityDmul := by
  rw [dmul, ite_eq_left hv, ite_eq_left (inferInstance : v.densityDmul.IsHaarMeasure)]

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma weightDmul_toReal (a) :
    (v.weightDmul a).toReal = (v.moduleCharacter a.val)⁻¹ :=
  ENNReal.toReal_ofReal (inv_pos.mpr (v.moduleCharacter_pos a)).le

/-- Archimedean multiplicative integration = additive with density.
State the two conclusions together; the variant with explicit `unitOf` follows. -/
lemma dmul_transfer (hv : v.IsInf)
    (f : v.Completionˣ → E) (g : v.Completion → E)
    (h : ∀ x : v.Completionˣ, (v.moduleCharacter x)⁻¹ • f x = g x) :
    (Integrable f v.dmul ↔ Integrable g v.dx) ∧
    ∫ x, f x ∂v.dmul = ∫ x, g x ∂v.dx := by
  rw [dmul_of_isInf v hv, densityDmul_def, ← map_unitsDx,
    v.measurableEmbedding_val.integral_map, v.measurableEmbedding_val.integrable_map_iff,
    integrable_withDensity_iff_integrable_smul' v.weightDmul_measurable
      (Eventually.of_forall v.weightDmul_fin),
    integral_withDensity_eq_integral_toReal_smul v.weightDmul_measurable
      (Eventually.of_forall v.weightDmul_fin)]
  simp [weightDmul_toReal,h,Function.comp_def]

end

private lemma scaled_volume {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Set α) (h₀ : 0 < μ s) (h₁ : μ s < ∞) :
    (ENNReal.ofReal (positiveOrOne ((μ.real s)⁻¹)) • μ) s = 1 := by
  have hp := ENNReal.toReal_pos h₀.ne' h₁.ne
  rw [Measure.smul_apply, smul_eq_mul, measureReal_def, positiveOrOne, ite_eq_left (inv_pos.mpr hp),
    ENNReal.ofReal_inv_of_pos hp, ENNReal.ofReal_toReal h₁.ne, ENNReal.inv_mul_cancel h₀.ne' h₁.ne]

lemma dmul_units (w : FinPlace K) :
    (fin w).dmul ((fin w).subgroup : Set _) = 1 := by
  have hv := not_isInf_fin w
  have e : {x : (fin w).Completionˣ | ‖x.val‖ = 1} = ((fin w).subgroup : Set _) := by
    ext; simp
  rw [dmul, ite_eq_right hv, e]
  exact scaled_volume _ _
    ((fin w).isOpen_subgroup.measure_pos _ ⟨1, Subgroup.one_mem _⟩)
    (((fin w).isCompact_subgroup hv).measure_lt_top)

namespace Infinity

variable {w : InfinitePlace K}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NumberField K] in
lemma degReal (hw : w.IsReal) : (inf w).deg = 1 :=
  InfinitePlace.mult_isReal ⟨w,hw⟩

omit [NumberField K] in
lemma degComplex (hw : w.IsComplex) : (inf w).deg = 2 :=
  InfinitePlace.mult_isComplex ⟨w,hw⟩

lemma moduleReal (hw : w.IsReal) (x) :
    (inf w).moduleCharacter x = |equivReal hw x| := by
  rw [moduleCharacter_def, degReal hw, pow_one, ← Real.norm_eq_abs, norm_equivReal]

lemma moduleComplex (hw : w.IsComplex) (x) :
    (inf w).moduleCharacter x = ‖equivComplex hw x‖^2 := by
  rw [moduleCharacter_def, degComplex hw, norm_equivComplex]

lemma integral_dx_real (hw : w.IsReal) (f : (inf w).Completion → E) :
    ∫ x, f x ∂(inf w).dx = ∫ x, f ((equivReal hw).symm x) := by
  rw [dx_real hw]
  let e := (equivReal hw).symm.toLinearEquiv.toContinuousLinearEquiv.toHomeomorph
  exact e.measurableEmbedding.integral_map f

lemma integral_dx_complex (hw : w.IsComplex) (f : (inf w).Completion → E) :
    ∫ x, f x ∂(inf w).dx = (2 : ℝ) • ∫ x, f ((equivComplex hw).symm x) := by
  rw [dx_complex hw]
  have he : MeasurableEmbedding (equivComplex hw).symm :=
    (equivComplex hw).symm.toLinearEquiv.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  rw [he.integral_map, integral_smul_measure]
  simp

/-- Multiplicative integral at a real place as a Lebesgue integral.
`g` should include the density factor; no need to know its value at 0. -/
lemma dmul_real (hw : w.IsReal)
    (f : (inf w).Completionˣ → ℂ) (g : ℝ → ℂ)
    (h : ∀ x : (inf w).Completionˣ, f x / (|equivReal hw x| : ℝ) = g (equivReal hw x)) :
    (Integrable f (inf w).dmul ↔ Integrable g) ∧
    ∫ x, f x ∂(inf w).dmul = ∫ x, g x := by
  obtain ⟨hi,he⟩ := dmul_transfer (inf w) rfl f (fun x => g (equivReal hw x)) (by
    intro x
    rw [←h, moduleReal hw, Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul])
  refine ⟨hi.trans ?_, he.trans ?_⟩
  · have emb : MeasurableEmbedding (equivReal hw).symm :=
      (equivReal hw).symm.toLinearEquiv.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
    rw [dx_real hw, emb.integrable_map_iff]
    simp [Function.comp_def]
  · rw [integral_dx_real hw]; simp

lemma dmul_complex (hw : w.IsComplex)
    (f : (inf w).Completionˣ → ℂ) (g : ℂ → ℂ)
    (h : ∀ x : (inf w).Completionˣ,
      f x / (‖equivComplex hw x‖^2 : ℝ) = g (equivComplex hw x)) :
    (Integrable f (inf w).dmul ↔ Integrable g) ∧
    ∫ x, f x ∂(inf w).dmul = 2 * ∫ x, g x := by
  obtain ⟨hi,he⟩ := dmul_transfer (inf w) rfl f (fun x => g (equivComplex hw x)) (by
    intro x
    rw [←h, moduleComplex hw, Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul])
  refine ⟨hi.trans ?_, he.trans ?_⟩
  · have emb : MeasurableEmbedding (equivComplex hw).symm :=
      (equivComplex hw).symm.toLinearEquiv.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
    rw [dx_complex hw, emb.integrable_map_iff,
      integrable_smul_measure (by norm_num) (by simp)]
    simp [Function.comp_def]
  · rw [integral_dx_complex hw, Complex.real_smul]; simp

end Infinity

/-! ## Local integrability and estimates -/

private lemma eLp_le_iff {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hm : Measurable f) (hp : ∀ x, 0 ≤ f x) {C : ℝ} (hc : 0 ≤ C) :
    eLpNorm f 1 μ ≤ ENNReal.ofReal C ↔ Integrable f μ ∧ ∫ x, f x ∂μ ≤ C := by
  by_cases hi : Integrable f μ
  · rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm hi,
      ENNReal.ofReal_le_ofReal_iff hc]
    simp [hi, abs_of_nonneg (hp _)]
  simp only [hi, false_and, iff_false]
  intro h
  have hf : MemLp f 1 μ := ⟨hm.aestronglyMeasurable, h.trans_lt ENNReal.ofReal_lt_top⟩
  exact hi (memLp_one_iff_integrable.mp hf)

/-- Contraction bound. Used with powers of the module, on the additive or
multiplicative group. -/
private lemma contraction_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {T : α → α} (ht : MeasurableEmbedding T) {c d : ℝ} (hc : 0 ≤ c) (hc' : c < 1)
    (hd : 0 ≤ d) (hcd : c*d < 1) (hmap : μ.map T = ENNReal.ofReal d • μ)
    {s : Set α} (hs : MeasurableSet s) (hs' : μ s < ∞)
    {f : α → ℝ} (hm : Measurable f) (hp : ∀ x, 0 ≤ f x) (hb : ∀ x, f x ≤ 1)
    (h : ∀ x ∉ s, f x ≤ c * f (T x)) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ μ.real s / (1 - c*d) := by
  have hd' := sub_pos.mpr hcd
  have hc0 := div_nonneg (measureReal_nonneg (μ := μ) (s := s)) hd'.le
  let F (n : ℕ) (x) := max 0 (f x - c^n)
  have hfm (n) : Measurable (F n) := measurable_const.max (hm.sub_const _)
  have hfp (n x) : 0 ≤ F n x := le_max_left ..
  rw [← eLp_le_iff hm hp hc0]
  have htend (x) : Tendsto (fun n => F n x) atTop (𝓝 (f x)) := by
    simpa only [sub_zero,max_eq_right (hp x)] using
      (tendsto_const_nhds (x := (0:ℝ))).max
        ((tendsto_const_nhds (x := f x)).sub (tendsto_pow_atTop_nhds_zero_of_lt_one hc hc'))
  refine Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall fun n => ?_)
    (fun n => (hfm n).aestronglyMeasurable) (Eventually.of_forall htend)
  rw [eLp_le_iff (hfm n) (hfp n) hc0]
  induction n with
  | zero =>
    have he : F 0 = 0 := by funext x; simp [F,hb]
    simp [he,hc0]
  | succ n ih =>
    have step (x) : F (n+1) x ≤ s.indicator 1 x + c * F n (T x) := by
      have hmul := mul_nonneg hc (hfp n (T x))
      by_cases hx : x ∈ s
      · rw [indicator_of_mem hx, Pi.one_apply]
        exact (max_le zero_le_one ((sub_le_self _ (pow_nonneg hc _)).trans (hb _))).trans
          (le_add_of_nonneg_right hmul)
      rw [indicator_of_notMem hx, zero_add]
      refine max_le hmul (le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right ..) hc))
      rw [pow_succ', mul_sub]
      gcongr
      exact h x hx
    have hi : Integrable (s.indicator (1 : α → ℝ)) μ :=
      (integrable_indicator_iff hs).mpr (integrableOn_const hs'.ne)
    have hi' : Integrable (fun x => c * F n (T x)) μ := by
      apply Integrable.const_mul
      apply (ht.integrable_map_iff (g := F n)).mp
      rw [hmap]
      exact ih.1.smul_measure ENNReal.ofReal_ne_top
    have hi'' := (hi.add hi').mono_nonneg (hfm _).aestronglyMeasurable
      (Eventually.of_forall (hfp _)) (Eventually.of_forall step)
    refine ⟨hi'', (integral_mono hi'' (hi.add hi') step).trans ?_⟩
    rw [integral_add' hi hi', integral_indicator_one hs, integral_const_mul,
      ← ht.integral_map, hmap, integral_smul_measure, ENNReal.toReal_ofReal hd, smul_eq_mul,
      ← mul_assoc]
    have hmul := mul_le_mul_of_nonneg_left ih.2 (mul_nonneg hc hd)
    linarith [div_mul_cancel₀ (μ.real s) hd'.ne']

lemma exists_large_unit : ∃ a : v.Completionˣ, 1 < ‖a.val‖ := by
  obtain ⟨a,ha⟩ := NormedField.exists_one_lt_norm v.Completion
  exact ⟨Units.mk0 a (norm_pos_iff.mp (zero_lt_one.trans ha)), ha⟩

lemma one_lt_mc {x : v.Completion} (hx : 1 < ‖x‖) : 1 < v.moduleCharacter x :=
  one_lt_pow₀ hx v.deg_pos.ne'

lemma one_le_mc {x : v.Completion} (hx : 1 ≤ ‖x‖) : 1 ≤ v.moduleCharacter x :=
  one_le_pow₀ hx

lemma mc_le_one {x : v.Completion} (hx : ‖x‖ ≤ 1) : v.moduleCharacter x ≤ 1 :=
  pow_le_one₀ (norm_nonneg _) hx

lemma invCube_small (x : v.Completion) (hx : ‖x‖ ≤ 1) : v.invCube x = 1 := by
  simp [invCube, mc_le_one v hx]

lemma invCube_nonneg (x) : 0 ≤ v.invCube x := by
  unfold invCube; positivity

lemma invCube_le (x) : v.invCube x ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (le_max_left ..))

lemma invCube_bound (a : v.Completionˣ) (ha : 1 < ‖a.val‖) :
    Integrable v.invCube v.dx ∧
    (∫ x, v.invCube x ∂v.dx) ≤ v.dx.real (ball 0 ‖a.val‖) / (1 - (v.moduleCharacter a ^ 2)⁻¹) := by
  have ha' := v.one_lt_mc ha
  have hp := zero_lt_one.trans ha'
  have he : (v.moduleCharacter a ^ 2)⁻¹ = (v.moduleCharacter a ^ 3)⁻¹ * v.moduleCharacter a := by
    field_simp
  rw [he]
  refine contraction_bound
    (T := fun x => (a⁻¹).val * x)
    (Homeomorph.mulLeft₀ _ (a⁻¹).ne_zero).measurableEmbedding (by positivity)
    (inv_lt_one_of_one_lt₀ (one_lt_pow₀ ha' (by decide))) hp.le
    (by rw [←he]; exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ ha' (by decide)))
    ?_ measurableSet_ball measure_ball_lt_top v.continuous_invCube.measurable v.invCube_nonneg
    v.invCube_le ?_
  · rw [map_mul_dx, Units.val_inv_eq_inv_val, map_inv₀, inv_inv]
  intro x hx
  have hx' : ‖a.val‖ ≤ ‖x‖ := by simpa using hx
  rw [Units.val_inv_eq_inv_val]
  have h : 1 ≤ ‖a.val⁻¹ * x‖ := by
    rw [norm_mul,norm_inv,le_inv_mul_iff₀ (zero_lt_one.trans ha),mul_one]
    exact hx'
  rw [invCube, invCube, max_eq_right (v.one_le_mc (ha.le.trans hx')),
    max_eq_right (v.one_le_mc h), map_mul, map_inv₀,
    ← mul_inv, ← mul_pow, mul_inv_cancel_left₀ hp.ne']

lemma integrable_invCube : Integrable v.invCube v.dx := by
  obtain ⟨a,ha⟩ := v.exists_large_unit
  exact (v.invCube_bound a ha).1

lemma invCube_bound_fin (w : FinPlace K)
    (hv : (fin w).dx ((fin w).subring : Set _) = 1) :
    (∫ x, (fin w).invCube x ∂(fin w).dx) ≤
      (1 - (w.asIdeal.absNorm : ℝ) ^ (-(2:ℝ)))⁻¹ := by
  obtain ⟨a,ha⟩ := w.ord_surjective (-1)
  have ha' : ‖a.val‖ = w.step := by rw [w.norm_eq,ha,neg_neg,zpow_one]
  have he : ball (0 : (fin w).Completion) w.step = ((fin w).subring : Set _) := by
    ext x; simpa using w.norm_lt_step_iff x
  refine ((fin w).invCube_bound a (ha'.symm ▸ w.one_lt_step)).2.trans_eq ?_
  rw [moduleCharacter_def, ha', deg_fin, w.step_pow_deg, he, measureReal_def, hv,
    ENNReal.toReal_one, one_div, Real.rpow_neg (by positivity)]
  norm_num

lemma smallPower_nonneg (s) (x) : 0 ≤ v.smallPower s x := by
  unfold smallPower
  split
  · exact Real.rpow_nonneg (v.moduleCharacter_pos x).le _
  exact le_rfl

lemma isCompact_units_preimage {s : Set v.Completion}
    (hs : IsCompact s) (h0 : 0 ∉ s) : IsCompact (Units.val ⁻¹' s) := by
  have sub : s ⊆ range Units.val := fun x hx =>
    ⟨Units.mk0 x (by rintro rfl; contradiction), rfl⟩
  rwa [Units.isEmbedding_val₀.isInducing.isCompact_iff, image_preimage_eq_of_subset sub]

lemma isCompact_units_shell {r : ℝ} (hr : 0 < r) (R : ℝ) :
    IsCompact {x : v.Completionˣ | ‖x.val‖ ∈ Icc r R} := by
  apply v.isCompact_units_preimage (s := {x | ‖x‖ ∈ Icc r R})
  · apply (isCompact_closedBall 0 R).of_isClosed_subset (isClosed_Icc.preimage continuous_norm)
    intro x hx
    simpa using hx.2
  simp [hr.not_ge]

lemma integrable_smallPower {s : ℝ} (hs : 0 < s) :
    Integrable (v.smallPower s) v.dmul := by
  obtain ⟨a,ha⟩ := v.exists_large_unit
  have hp := Real.one_lt_rpow (v.one_lt_mc ha) hs
  have hc := inv_lt_one_of_one_lt₀ hp
  have hc0 := inv_pos.mpr (zero_lt_one.trans hp)
  have ha' := zero_lt_one.trans ha
  have hcp := v.isCompact_units_shell (inv_pos.mpr ha') 1
  refine (contraction_bound (T := fun x => a*x) (Homeomorph.mulLeft a).measurableEmbedding hc0.le hc
    zero_le_one (by rwa [mul_one]) (by simpa using map_mul_left_eq_self v.dmul a)
    hcp.measurableSet hcp.measure_lt_top ?_ (v.smallPower_nonneg s) ?_ ?_).1
  · exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
      (by fun_prop) measurable_const
  · intro x
    unfold smallPower
    split
    · next hx => exact Real.rpow_le_one (v.moduleCharacter_pos x).le (v.mc_le_one hx) hs.le
    · exact zero_le_one
  · intro x hx
    rw [smallPower]
    split
    · next hx' =>
      have h : ‖x.val‖ ≤ ‖a.val‖⁻¹ := le_of_not_ge fun h => hx ⟨h,hx'⟩
      have h' : ‖(a*x).val‖ ≤ 1 := by rwa [Units.val_mul,norm_mul,← le_inv_mul_iff₀ ha',mul_one]
      rw [smallPower, ite_eq_left h', Units.val_mul, map_mul,
        Real.mul_rpow (v.moduleCharacter_pos a).le (v.moduleCharacter_pos x).le,
        inv_mul_cancel_left₀ (zero_lt_one.trans hp).ne']
    · exact mul_nonneg hc0.le (v.smallPower_nonneg _ _)

lemma Test.integrable_mul_power {v : Place K} {f : v.Completion → ℂ}
    (hf : v.Test f) {s : ℝ} (hs : 0 < s) :
    Integrable (fun x : v.Completionˣ => ‖f x‖ * (v.moduleCharacter x)^s) v.dmul := by
  obtain ⟨n,hn⟩ := exists_nat_gt s
  obtain ⟨C,hc,hb⟩ := hf.decay n
  have hi := ((v.integrable_smallPower hs).add
    (v.integrable_smallPower (sub_pos.mpr hn)).comp_inv).const_mul C
  have hfc := hf.continuous
  apply hi.mono_nonneg
  · apply Measurable.aestronglyMeasurable; fun_prop
  · exact Eventually.of_forall fun x =>
      mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (v.moduleCharacter_pos x).le _)
  refine Eventually.of_forall fun x => ?_
  rw [Pi.add_apply,mul_add]
  specialize hb x
  have hp := v.moduleCharacter_pos x
  rcases le_total ‖x.val‖ 1 with h|h
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg hc.le (v.smallPower_nonneg _ _))
    rw [max_eq_left (v.mc_le_one h), one_pow, one_mul] at hb
    rw [smallPower, ite_eq_left h]
    exact mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hp.le _)
  · refine le_add_of_nonneg_of_le (mul_nonneg hc.le (v.smallPower_nonneg _ _)) ?_
    rw [max_eq_right (v.one_le_mc h)] at hb
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (v.smallPower_nonneg _ _))
    have h' : ‖(x⁻¹).val‖ ≤ 1 := by simpa using inv_le_one_of_one_le₀ h
    rw [smallPower, ite_eq_left h', Units.val_inv_eq_inv_val, map_inv₀, Real.inv_rpow hp.le,
      ← Real.rpow_neg hp.le, mul_comm (_^n), mul_assoc, ← Real.rpow_natCast,
      ← Real.rpow_add hp, neg_sub, add_sub_cancel]

end OAI.NumberTheory.Transcendence.Arith.Place
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Thesis_Psi
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instDiscreteTopologySubtypeMemAddSubgroupPrincipal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instDiscreteTopologySubtypeMemSubgroupRangeUnitsDiag _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsFiniteMeasureOnCompactsUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDensityDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsPretransitiveAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Arith.SUnits.finite _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.norm_coe_component _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_id _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.classMap_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.count_ideal _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.ideal_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.map_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.normMap_id _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.norm_completionEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_ratEquiv _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.ratEquiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Above.val_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.base_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_mapUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.deg_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.normMap_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.relDeg_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.relDeg_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.resEmb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.weight_smul _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces _root_.OAI.NumberTheory.Transcendence.Artin.mem_above
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Global additive character and separation

We use archimedean coordinates given by ordinary field trace; they suffice to
prove separation modulo the principal adeles and boundedness of local dual
balls. Also prove existence of compact representatives.
-/

section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K]

open Function

namespace Thesis

namespace ArchPart

open Place.Infinity

variable (K) in
lemma compact_reps :
    ∃ s : Set (ArchPart K), IsCompact s ∧
      ∀ x, ∃ a : 𝓞 K, x - algebraMap K _ (a : K) ∈ s := by
  let g (r : Module.Free.ChooseBasisIndex ℤ (𝓞 K) → ℝ) : ArchPart K :=
    ∑ i, r i • algebraMap K _ ((integralBasis K) i)
  refine ⟨g '' Icc 0 1, isCompact_Icc.image ?_, fun x => ?_⟩
  · unfold g; fun_prop
  let c := fun i => tr (x * algebraMap K _ ((integralBasis K).traceDual i))
  refine ⟨∑ i, ⌊c i⌋ • (RingOfIntegers.basis K) i, fun i => Int.fract (c i),
    ⟨fun i => Int.fract_nonneg _, fun i => (Int.fract_lt_one _).le⟩, ?_⟩
  have hc : g c = x := by
    simpa only [Module.Basis.traceDual_traceDual] using expand (integralBasis K).traceDual x
  unfold g
  simp_rw [Int.fract, sub_smul, Finset.sum_sub_distrib]
  refine congrArg₂ (· - ·) hc ?_
  simp only [integralBasis_apply, map_zsmul, map_sum,
    Int.cast_smul_eq_zsmul]

end ArchPart

end Thesis
open Thesis

namespace Adele

@[fun_prop] lemma continuous_psi : Continuous (psi (K := K)) :=
  RProd.continuous_tensor Place.isOpen_subring _ Place.continuous_psi eventually_psi

variable {x y : Adele K}

lemma FinIntegral.sub (hx : FinIntegral x) (hy : FinIntegral y) :
    FinIntegral (x-y) := by
  intro v
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ (- y (.fin v))).trans
    (max_le (hx v) ((norm_neg _).trans_le (hy v)))

variable (K) in
lemma compact_reps :
    ∃ s : Set (Adele K), IsCompact s ∧ ∀ x, ∃ a, x - algebraMap K _ a ∈ s := by
  obtain ⟨s,hc,hs⟩ := ArchPart.compact_reps K
  let U : ∀ v : Place K, Set v.Completion
    | .fin w => (Place.fin w).subring
    | .inf w => (fun x : ArchPart K => x w) '' s
  refine ⟨pi U, isCompact_pi ?_ ?_, fun x => ?_⟩
  · rintro (w|w)
    · exact hc.image (continuous_apply w)
    · exact (Place.fin w).isCompact_subring (by simp)
  · exact Place.eventually_iff_fin.mpr (Eventually.of_forall fun _ => Subset.rfl)
  obtain ⟨a,ha⟩ := exists_finIntegral x
  obtain ⟨b,hb⟩ := hs (archPart (x - algebraMap K _ a))
  refine ⟨a + (b : K), ?_⟩
  rw [map_add, ← sub_sub]
  rintro (w|w)
  · exact ⟨_,hb,rfl⟩
  · exact (Place.mem_subring_fin ..).mpr (ha.sub (finIntegral_diag b) w)

lemma psi_separates (x : Adele K)
    (h : ∀ a : K, psi (x * algebraMap K _ a) = 1) :
    ∃ z : K, algebraMap K _ z = x := by
  obtain ⟨z,hz,-⟩ := near_principal x (fun a => h a)
  refine ⟨z, (sub_eq_zero.mp ?_).symm⟩
  let y := x - algebraMap K _ z
  have hy : archPart y = 0 := by rw [map_sub, hz, AlgHom.commutes, sub_self]
  change y = 0
  apply ext
  rintro (w|w)
  · exact congrFun hy w
  change y (.fin w) = 0
  have hb (a : K) : ‖y (.fin w)‖ * w.abv a ≤ ArchPart.denomBound w := by
    have hx : archPart (y * algebraMap K _ a) = 0 := by rw [map_mul,hy,zero_mul]
    have h' := norm_le_of_orthogonal _ hx (by
      intro b
      unfold y
      rw [mul_assoc, ← map_mul, sub_mul, AddChar.map_sub_eq_div, h, ← map_mul, psi_diag, div_one]) w
    simpa using h'
  by_contra hn
  obtain ⟨n,hn'⟩ := pow_unbounded_of_one_lt
    (ArchPart.denomBound w / ‖y (.fin w)‖) w.one_lt_step
  obtain ⟨a,ha⟩ := w.exists_abv_eq_step_zpow n
  rw [zpow_natCast] at ha
  rw [← ha, div_lt_iff₀' (norm_pos_iff.mpr hn)] at hn'
  exact hn'.not_ge (hb a)

end Adele

namespace Place

open Metric

variable (w : FinPlace K)

lemma exists_dual_radius :
    ∃ a : (fin w).Completionˣ, (fin w).dualBall = closedBall 0 ‖a.val‖ := by
  have h1 : 1 ∈ (fin w).dualBall := closedBall_subset_dualBall w (by simp)
  obtain ⟨x,hx,h⟩ := (isCompact_dualBall w).exists_isMaxOn ⟨1,h1⟩ continuous_norm.continuousOn
  have hx' : 1 ≤ ‖x‖ := by simpa using h h1
  have hx0 := zero_lt_one.trans_le hx'
  have hxne := norm_pos_iff.mp hx0
  refine ⟨Units.mk0 x hxne, Subset.antisymm ?_ ?_⟩
  · intro y hy; simpa using h hy
  · intro y hy z hz
    have hb : ‖y / x‖ ≤ 1 := by
      rw [norm_div, div_le_one hx0]; simpa using hy
    rw [show y*z = x*(y/x*z) by field_simp]
    exact hx _ ((norm_mul ..).trans_le ((mul_le_of_le_one_left (norm_nonneg _) hb).trans hz))

end Place
end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Thesis_Fourier
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instDiscreteTopologySubtypeMemAddSubgroupPrincipal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instDiscreteTopologySubtypeMemSubgroupRangeUnitsDiag _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsPretransitiveAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Arith.SUnits.finite _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.norm_coe_component _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_id _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.classMap_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.count_ideal _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.ideal_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.map_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.normMap_id _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.norm_completionEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_ratEquiv _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.ratEquiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Above.val_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.base_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_mapUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.deg_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.normMap_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.relDeg_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.relDeg_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.resEmb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.weight_smul _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces _root_.OAI.NumberTheory.Transcendence.Artin.mem_above
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local Fourier inversion

At finite places, induct on test functions starting with the unit-ball indicator
and using dilation, translation and linearity. At infinity reduce to the real
inner-product-space Fourier transform.
-/

section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith.Place

variable {K : Type*} [Field K] [NumberField K]

open Metric Function

/-! ## Finite -/

section Finite

variable (w : FinPlace K)

local notation "F" => Completion (fin w)

lemma finite_induction {p : (F → ℂ) → Prop} {f} (hf : (fin w).Test f)
    (zero : p 0)
    (add : ∀ g h, p g → p h → p (g + h))
    (ballCase : ∀ (x : F) (a : Fˣ) (z : ℂ),
      p ((closedBall x ‖a.val‖).indicator (fun _ => z))) :
    p f := by
  have hc : IsCompact (tsupport f) := hf.2
  obtain ⟨δ,hδ,h⟩ := lebesgue_number_lemma_of_metric hc hf.1.isOpen_fiber
    (fun x _ => mem_iUnion.mpr ⟨f x,rfl⟩)
  obtain ⟨a,ha,ha'⟩ := NormedField.exists_norm_lt F hδ
  let I := {s : Set F // ∃ x z, s = closedBall x ‖a‖ ∧ ∀ y ∈ s, f y = z}
  let U : I → Set F := Subtype.val
  have op (i : I) : IsOpen (U i) := by
    obtain ⟨_,x,z,rfl,-⟩ := i
    exact (IsUltrametricDist.isClopen_closedBall x ha.ne').isOpen
  have cover : tsupport f ⊆ ⋃ i, U i := by
    intro x hx
    obtain ⟨z,hz⟩ := h x hx
    exact mem_iUnion.mpr ⟨⟨_, x, z, rfl, fun y hy => hz (closedBall_subset_ball ha' hy)⟩,
      mem_closedBall_self ha.le⟩
  obtain ⟨t,ht⟩ := hc.elim_finite_subcover U op cover
  have disj : Pairwise (fun i j => Disjoint (U i) (U j)) := by
    rintro ⟨_,x,z,rfl,_⟩ ⟨_,y,z',rfl,_⟩ ne
    exact (IsUltrametricDist.closedBall_eq_or_disjoint x y ‖a‖).resolve_left
      (fun he => ne (Subtype.ext he))
  have he : ∑ i ∈ t, (U i).indicator f = f := by
    funext y
    rw [Finset.sum_apply]
    by_cases hy : f y = 0
    · simp [indicator,hy]
    obtain ⟨i,hi,hiy⟩ := mem_iUnion₂.mp (ht (subset_tsupport f hy))
    rw [Finset.sum_eq_single_of_mem i hi, indicator_of_mem hiy]
    intro j _ hji
    exact indicator_of_notMem (fun hj => disjoint_left.mp (disj hji) hj hiy) _
  rw [← he]
  apply Finset.sum_induction _ p add zero
  rintro ⟨_,x,z,rfl,hz⟩ _
  change p ((closedBall x ‖a‖).indicator f)
  rw [indicator_congr hz]
  exact ballCase x (Units.mk0 a (norm_pos_iff.mp ha)) z

end Finite

section

variable {v : Place K} {f g : v.Completion → ℂ}

lemma Test.integrable_psi (hf : v.Test f) (x) :
    Integrable (fun y => f y * v.psi (-(x*y))) v.dx := by
  have hc := hf.continuous
  exact hf.integrable.mono (by fun_prop) (by simp)

lemma fourier_add (hf : v.Test f) (hg : v.Test g) :
    v.fourier (f+g) = v.fourier f + v.fourier g := by
  funext x
  simp only [fourier,Pi.add_apply,add_mul]
  exact integral_add (hf.integrable_psi x) (hg.integrable_psi x)

variable (v f)

lemma fourier_zero : v.fourier 0 = 0 := by ext; simp [fourier]

lemma fourier_mul (z : ℂ) :
    v.fourier (fun y => z * f y) = fun x => z * v.fourier f x := by
  funext x; simp only [fourier,mul_assoc,integral_const_mul]

lemma fourier_translate (b : v.Completion) :
    v.fourier (fun y => f (y-b)) = fun x => v.fourier f x * v.psi (-(x*b)) := by
  funext x
  unfold fourier
  rw [← integral_mul_const, ← integral_add_right_eq_self _ b]
  simp only [add_sub_cancel_right, mul_add, neg_add, AddChar.map_add_eq_mul, mul_assoc]

lemma fourier_modulate (b x : v.Completion) :
    v.fourier (fun y => f y * v.psi (-(y*b))) x = v.fourier f (b+x) := by
  simp only [fourier, add_mul, neg_add, AddChar.map_add_eq_mul, mul_assoc, mul_comm b]

lemma fourier_indicator (s t : Set v.Completion) (hs : MeasurableSet s)
    (h : ∀ b ∈ s, ∀ y, y-b ∈ s ↔ y ∈ s)
    (ht : ∀ x, x ∈ t ↔ ∀ y ∈ s, v.psi (x*y) = 1) (z : ℂ) :
    v.fourier (s.indicator (fun _ => z)) = t.indicator (fun _ => v.dx.real s * z) := by
  funext x
  by_cases hx : x ∈ t
  · rw [indicator_of_mem hx, fourier]
    have eq (y) :
        s.indicator (fun _ => z) y * v.psi (-(x*y)) = s.indicator (fun _ => z) y := by
      by_cases hy : y ∈ s
      · rw [AddChar.map_neg_eq_inv, (ht x).mp hx y hy, inv_one, mul_one]
      simp [hy]
    simp_rw [eq, integral_indicator hs, setIntegral_const, Complex.real_smul]
  rw [indicator_of_notMem hx]
  rw [ht] at hx
  push Not at hx
  obtain ⟨b,hb,hxb⟩ := hx
  have htr := congrFun (v.fourier_translate (s.indicator (fun _ => z)) b) x
  have eq : (fun y => s.indicator (fun _ => z) (y-b)) = s.indicator (fun _ => z) := by
    funext y
    simp only [indicator,h b hb]
  rw [eq, AddChar.map_neg_eq_inv] at htr
  by_contra hn
  exact hxb (by simpa using (mul_eq_left₀ hn).mp htr.symm)

end

section

variable (w : FinPlace K)
local notation "F" => Completion (fin w)

lemma dual_dual (x : F) :
    x ∈ closedBall (0:F) 1 ↔ ∀ y ∈ (fin w).dualBall, (fin w).psi (x*y) = 1 := by
  simp only [mem_closedBall,dist_zero_right]
  constructor
  · intro hx y hy
    rw [mul_comm]
    exact hy _ hx
  intro h
  obtain ⟨a,ha⟩ := exists_dual_radius w
  have hx : x * a.val ∈ (fin w).dualBall := by
    intro y hy
    rw [mul_assoc]
    apply h
    rw [ha,mem_closedBall,dist_zero_right,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hy
  rw [ha,mem_closedBall,dist_zero_right,norm_mul] at hx
  exact le_of_mul_le_mul_right (by rwa [one_mul]) (norm_pos_iff.mpr a.ne_zero)

private lemma stable (r : ℝ) (b : F) (hb : b ∈ closedBall (0:F) r) (y : F) :
    y-b ∈ closedBall (0:F) r ↔ y ∈ closedBall (0:F) r := by
  rw [mem_closedBall,dist_zero_right, IsUltrametricDist.closedBall_eq_of_mem hb,
    mem_closedBall,dist_eq_norm]

lemma basic_eq_closedBall :
    (fin w).basic = (closedBall (0:F) 1).indicator (fun _ => 1) := by
  funext x; simp [basic,indicator]

lemma fourier_basic_fin :
    (fin w).fourier (fin w).basic = (fin w).dualBall.indicator
      (fun _ => ((fin w).dx.real (closedBall 0 1) : ℂ)) := by
  rw [basic_eq_closedBall, fourier_indicator _ _ (fin w).dualBall measurableSet_closedBall
    (stable w 1), mul_one]
  intro x
  simp [dualBall]

lemma fourier_fourier_basic_fin :
    (fin w).fourier ((fin w).fourier (fin w).basic) = (fin w).basic := by
  rw [fourier_basic_fin, fourier_indicator _ _ _ (isCompact_dualBall w).measurableSet _
    (dual_dual w), basic_eq_closedBall, ← Complex.ofReal_mul,
    mul_comm, dx_dualBall, Complex.ofReal_one]
  obtain ⟨a,ha⟩ := exists_dual_radius w
  rw [ha]
  exact stable w _

lemma fourier_basic :
    ∀ᶠ v : Place K in cofinite, v.fourier v.basic = v.basic := by
  rw [eventually_iff_fin]
  filter_upwards [eventually_dualBall,eventually_dx] with w hw hv
  rw [fourier_basic_fin, basic_eq_closedBall, hw, measureReal_def, hv]
  simp

lemma basic_scaled (a : Fˣ) (x : F) :
    (fin w).basic (a.val⁻¹ * x) = if ‖x‖ ≤ ‖a.val‖ then 1 else 0 := by
  rw [basic,indicator]
  simp only [mem_ofPred, norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr a.ne_zero), mul_one]

lemma exists_fourier_basic_scaled :
    ∃ (a : Fˣ) (z : ℂ), (fin w).fourier (fin w).basic =
      fun x => z * (fin w).basic (a.val * x) := by
  obtain ⟨a,ha⟩ := exists_dual_radius w
  refine ⟨a⁻¹, ((fin w).dx.real (closedBall 0 1) : ℂ), ?_⟩
  funext x
  rw [fourier_basic_fin, ha, Units.val_inv_eq_inv_val, basic_scaled]
  simp [indicator]

private lemma basic_inverts : Inverts w (fin w).basic where
  test := test_basic _
  test_hat := by
    obtain ⟨a,z,he⟩ := exists_fourier_basic_scaled w
    rw [he]
    exact ((test_basic w).dilate a).const_mul z
  inversion x := by rw [fourier_fourier_basic_fin]; simp [basic,indicator]

private lemma zero_inverts : Inverts w 0 where
  test := test_zero _
  test_hat := by rw [fourier_zero]; exact test_zero _
  inversion _ := by rw [fourier_zero,fourier_zero]; rfl

variable {w} {f g : (fin w).Completion → ℂ}

private lemma Inverts.add (hf : Inverts w f) (hg : Inverts w g) : Inverts w (f+g) where
  test := hf.test.add hg.test
  test_hat := by rw [fourier_add hf.test hg.test]; exact hf.test_hat.add hg.test_hat
  inversion x := by
    rw [fourier_add hf.test hg.test, fourier_add hf.test_hat hg.test_hat, Pi.add_apply,
      hf.inversion,hg.inversion]
    rfl

private lemma Inverts.const_mul (hf : Inverts w f) (z : ℂ) :
    Inverts w (fun y => z * f y) where
  test := hf.test.const_mul z
  test_hat := by rw [fourier_mul]; exact hf.test_hat.const_mul z
  inversion x := by simp only [fourier_mul, hf.inversion]

private lemma Inverts.translate (hf : Inverts w f) (b : F) :
    Inverts w (fun y => f (y-b)) where
  test := by
    let e := Homeomorph.subRight b
    have h := hf.test.1.comp_continuous e.continuous
    exact ⟨h,hf.test.2.comp_homeomorph e⟩
  test_hat := by
    rw [fourier_translate]
    let g (x : F) := (fin w).psi (-(x*b))
    have hc : Continuous (fun x : F => -(x*b)) := (continuous_id.mul continuous_const).neg
    have hg := (locallyConstant_psi_fin w).comp_continuous hc
    change IsLocallyConstant g at hg
    exact ⟨hf.test_hat.1.mul hg, hf.test_hat.2.mul_right (f' := g)⟩
  inversion x := by
    rw [fourier_translate, fourier_modulate, hf.inversion, neg_add_rev, ← sub_eq_add_neg]

private lemma Inverts.dilate (hf : Inverts w f) (a : Fˣ) :
    Inverts w (fun y => f (a.val * y)) := by
  have e := funext (fourier_dilate (fin w) f a)
  rw [← Units.val_inv_eq_inv_val] at e
  refine ⟨hf.test.dilate a, ?_, fun x => ?_⟩
  · rw [e]
    exact (hf.test_hat.dilate a⁻¹).const_mul _
  rw [e, fourier_mul]
  dsimp only
  rw [fourier_dilate, hf.inversion, Units.val_inv_eq_inv_val,
    inv_inv, map_inv₀, Complex.ofReal_inv, inv_inv, inv_mul_cancel_left₀, mul_neg]
  exact_mod_cast ((fin w).moduleCharacter_pos a).ne'

private lemma inverts_of_finite (hf : (fin w).Test f) : Inverts w f := by
  refine finite_induction w (p := Inverts w) hf (zero_inverts _) (fun _ _ => Inverts.add)
    (fun x a z => ?_)
  have he : (closedBall x ‖a.val‖).indicator (fun _ => z) =
      fun y => z * (fin w).basic ((a⁻¹).val * (y-x)) := by
    funext y
    rw [Units.val_inv_eq_inv_val,basic_scaled]
    simp [indicator,dist_eq_norm]
  rw [he]
  exact (((basic_inverts w).dilate a⁻¹).translate x).const_mul z

end

/-! ## Archimedean -/

open scoped FourierTransform SchwartzMap ComplexConjugate

namespace Infinity

private lemma mathlib_inversion {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (f : 𝓢(E, ℂ)) (x : E) :
    𝓕 (𝓕 (f : E → ℂ)) x = f (-x) := by
  have h := congrArg (fun g : 𝓢(E, ℂ) => g (-x)) (FourierPair.fourierInv_fourier_eq (F := 𝓢(E, ℂ)) f)
  simpa only [SchwartzMap.fourierInv_coe,SchwartzMap.fourier_coe,
    Real.fourierInv_eq_fourier_neg, neg_neg] using h

variable {w : InfinitePlace K}

lemma test_iff_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : (inf w).Completion ≃L[ℝ] E) (f : (inf w).Completion → ℂ) :
    (inf w).Test f ↔ ∃ g : 𝓢(E, ℂ), f = (fun x => g (e x)) := by
  constructor
  · rintro ⟨g,rfl⟩
    refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e.symm g, ?_⟩
    funext x
    change g x = g (e.symm (e x))
    rw [e.symm_apply_apply]
  · rintro ⟨g,rfl⟩
    exact ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e g, rfl⟩

lemma test_iff_real (hw : w.IsReal) (f : (inf w).Completion → ℂ) :
    (inf w).Test f ↔ ∃ g : 𝓢(ℝ, ℂ), f = (fun x => g (equivReal hw x)) :=
  test_iff_comp (equivReal hw).toLinearEquiv.toContinuousLinearEquiv _

lemma test_iff_complex (hw : w.IsComplex) (f : (inf w).Completion → ℂ) :
    (inf w).Test f ↔ ∃ g : 𝓢(ℂ, ℂ), f = (fun x => g (equivComplex hw x)) :=
  test_iff_comp (equivComplex hw).toLinearEquiv.toContinuousLinearEquiv _

lemma fourier_real (hw : w.IsReal) (f : ℝ → ℂ) :
    (inf w).fourier (fun x => f (equivReal hw x)) = fun x => 𝓕 f (equivReal hw x) := by
  funext x
  rw [fourier, integral_dx_real hw, Real.fourier_real_eq]
  congr 1
  funext y
  rw [AlgEquiv.apply_symm_apply, psi_inf_real hw, map_neg, map_mul,
    AlgEquiv.apply_symm_apply, mul_comm _ y, mul_comm (f y)]
  rfl

private lemma inversion_real (hw : w.IsReal) (f) (hf : (inf w).Test f) :
    (inf w).Test ((inf w).fourier f) ∧
    ∀ x, (inf w).fourier ((inf w).fourier f) x = f (-x) := by
  obtain ⟨g,rfl⟩ := (test_iff_real hw _).mp hf
  rw [fourier_real, fourier_real, test_iff_real hw]
  exact ⟨⟨𝓕 g,rfl⟩, fun x => by simpa using mathlib_inversion g (equivReal hw x)⟩

lemma psi_inf_complex (hw : w.IsComplex) (x) :
    (inf w).psi x = Thesis.phase (2 * (equivComplex hw x).re) := by
  rw [psi_inf]
  change Thesis.phase (((inf w).deg : ℝ) * (embedding w x).re) = _
  rw [degComplex hw, equivComplex_apply, Nat.cast_ofNat]

lemma fourier_complex (hw : w.IsComplex) (f : ℂ → ℂ) :
    (inf w).fourier (fun x => f (equivComplex hw x)) =
      fun x => 2 * 𝓕 f (conj (equivComplex hw (2 * x))) := by
  funext x
  rw [fourier, integral_dx_complex hw, Complex.real_smul, Complex.ofReal_ofNat, Real.fourier_eq]
  congr 2
  funext y
  have h : inner ℝ y (conj (equivComplex hw (2*x))) = 2 * (equivComplex hw x * y).re := by
    rw [Complex.inner, ← map_mul, Complex.conj_re, map_mul, map_ofNat, mul_assoc]
    simp only [two_mul,Complex.add_re]
  rw [h, psi_inf_complex hw, AlgEquiv.apply_symm_apply, map_neg, map_mul (equivComplex hw),
    AlgEquiv.apply_symm_apply, Complex.neg_re, mul_neg, mul_comm (f y)]
  rfl

private lemma complex_dual (hw : w.IsComplex) (f : 𝓢(ℂ, ℂ)) :
    let g (x : (inf w).Completion) := 2 * f (conj (equivComplex hw (2*x)))
    (inf w).Test g ∧ ∀ x, (inf w).fourier g x = 𝓕 f (equivComplex hw x) := by
  let a : (inf w).Completionˣ := Units.mk0 2 two_ne_zero
  let h : ℂ → ℂ := f ∘ Complex.conjLIE
  let k (y) := h (equivComplex hw y)
  have hk : (inf w).Test k := (test_iff_complex hw _).mpr
    ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
      Complex.conjLIE.toContinuousLinearEquiv f, rfl⟩
  refine ⟨(hk.dilate a).const_mul 2, fun x => ?_⟩
  change (inf w).fourier (fun y => 2 * k (a.val*y)) x = _
  have hd : (inf w).moduleCharacter a = 4 := by
    rw [moduleComplex hw]
    change ‖equivComplex hw 2‖ ^ 2 = 4
    rw [map_ofNat]; norm_num
  have he : 2 * (a.val⁻¹ * x) = x := mul_inv_cancel_left₀ a.ne_zero _
  rw [fourier_mul]
  dsimp only
  rw [fourier_dilate, hd, fourier_complex hw h]
  dsimp only [h]
  rw [he, Real.fourier_comp_linearIsometry, Complex.conjLIE_apply, starRingEnd_self_apply,
    ← SchwartzMap.fourier_coe]
  push_cast
  ring

private lemma inversion_complex (hw : w.IsComplex) (f) (hf : (inf w).Test f) :
    (inf w).Test ((inf w).fourier f) ∧
    ∀ x, (inf w).fourier ((inf w).fourier f) x = f (-x) := by
  obtain ⟨g,rfl⟩ := (test_iff_complex hw _).mp hf
  obtain ⟨h,e⟩ := complex_dual hw (𝓕 g)
  rw [fourier_complex, ← SchwartzMap.fourier_coe]
  refine ⟨h, fun x => ?_⟩
  rw [e x, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe,
    mathlib_inversion]
  simp only [map_neg]

end Infinity

variable {v : Place K} {f : v.Completion → ℂ}

lemma Test.inversion (hf : v.Test f) :
    v.Test (v.fourier f) ∧ ∀ x, v.fourier (v.fourier f) x = f (-x) := by
  cases v with
  | fin w =>
    exact ⟨(inverts_of_finite hf).test_hat,(inverts_of_finite hf).inversion⟩
  | inf w =>
    rcases w.isReal_or_isComplex with h|h
    · exact Infinity.inversion_real h _ hf
    · exact Infinity.inversion_complex h _ hf

lemma Test.fourier (hf : v.Test f) : v.Test (v.fourier f) := hf.inversion.1

lemma Test.fourier_fourier (hf : v.Test f) (x) :
    v.fourier (v.fourier f) x = f (-x) := hf.inversion.2 x

end OAI.NumberTheory.Transcendence.Arith.Place

namespace OAI.NumberTheory.Transcendence.Arith.Thesis

variable {K : Type*} [Field K] [NumberField K] {f : Tests K}

lemma Test.hat (hf : Test f) : Test (hat f) where
  each v := (hf.each v).fourier
  basic := by
    filter_upwards [hf.basic, Place.fourier_basic] with v hv hb
    rw [Thesis.hat,hv,hb]

lemma tensor_hat_hat (hf : Test f) (x) :
    tensor (hat (hat f)) x = tensor f (-x) := by
  exact finprod_congr (fun v => (hf.each v).fourier_fourier (x v))

lemma tensor_hat_dilate (hf : Test f) (t : Idele K) (x) :
    tensor (hat (dilate f t)) x = (Idele.moduleCharacter t : ℂ)⁻¹ *
      tensor (hat f) (Idele.toAdele (t⁻¹) * x) := by
  unfold tensor
  rw [Idele.moduleCharacter_def]
  have ht := t.finite_moduleCharacter
  rw [show ((∏ᶠ v : Place K, v.moduleCharacter (t v) : ℝ) : ℂ) = _
        from map_finprod Complex.ofRealHom ht,
    ← finprod_inv_distrib, ← finprod_mul_distrib _ (hf.hat.finite _)]
  · refine finprod_congr fun v => ?_
    change _ = _ * v.fourier (f v) (((t v)⁻¹).val * x v)
    rw [Units.val_inv_eq_inv_val]
    exact v.fourier_dilate (f v) (t v) (x v)
  · exact (ht.fun_comp (map_one Complex.ofRealHom)).inv

end OAI.NumberTheory.Transcendence.Arith.Thesis
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Thesis_Mellin
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsCyclicAlgEquivSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCompactSpaceSubtypeGQpMemSubgroupLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteDimensionalPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteIndexGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsGaloisPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalInertia _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.SUnits.finite _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Adele.norm_psi _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_diag _root_.OAI.NumberTheory.Transcendence.Arith.Adele.psi_single _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onH_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onRel_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.cycChar_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeHom_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixedField_localGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixingSubgroup_localField _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.mem_localInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.norm_completionEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.apply_archConj _root_.OAI.NumberTheory.Transcendence.Arith.archConjK_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_one _root_.OAI.NumberTheory.Transcendence.Arith.coe_archConjK _root_.OAI.NumberTheory.Transcendence.Arith.coe_conjQ _root_.OAI.NumberTheory.Transcendence.Arith.conjQ_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.dim_res _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.mem_above _root_.OAI.NumberTheory.Transcendence.Artin.res_refl _root_.OAI.NumberTheory.Transcendence.Artin.res_res _root_.OAI.NumberTheory.Transcendence.GKEquiv_apply _root_.OAI.NumberTheory.Transcendence.GK_apply_inclAlg _root_.OAI.NumberTheory.Transcendence.GKrel_self _root_.OAI.NumberTheory.Transcendence.GalLift.coe_pull _root_.OAI.NumberTheory.Transcendence.coe_inclAlg _root_.OAI.NumberTheory.Transcendence.coe_restrictRel _root_.OAI.NumberTheory.Transcendence.galRelEquiv_mk _root_.OAI.NumberTheory.Transcendence.inclAlg_restrictRel _root_.OAI.NumberTheory.Transcendence.ker_restrictRel _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Zeta factors at finite places

Also general twists, analytic behavior under absolute convergence throughout ℂ.
-/

section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K]

namespace Thesis

lemma analyticAt_power_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (m : X → ℝ) (hm : Measurable m) (hp : ∀ x, 0 < m x)
    (f : X → ℂ) (hi : ∀ s : ℂ, Integrable (fun x => f x * (m x : ℂ)^s) μ)
    (s : ℂ) :
    AnalyticAt ℂ (fun s : ℂ => ∫ x, f x * (m x : ℂ)^s ∂μ) s := by
  let F (t : ℂ) x := f x * (m x : ℂ)^t
  let G (t : ℂ) x := F t x * Complex.log (m x)
  have hd (x) (t) : HasDerivAt (F · x) (G t x) t := by
    have hn : (m x : ℂ) ≠ 0 := by exact_mod_cast (hp x).ne'
    unfold G F
    simp_rw [Complex.cpow_def_of_ne_zero hn, mul_assoc]
    exact (by simpa using (((hasDerivAt_id' t).const_mul (Complex.log (m x))).cexp.const_mul (f x)))
  suffices h : Differentiable ℂ (fun t => ∫ x, F t x ∂μ) from h.analyticAt _
  intro t
  have hb (x u) (hu : u.re ∈ Ioo (t.re-1) (t.re+1)) :
      ‖G u x‖ ≤ ‖F (t-2) x‖ + ‖F (t+2) x‖ := by
    simp only [G,F,norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hp x),
      ← Complex.ofReal_log (hp x).le, Complex.norm_real, Real.norm_eq_abs,
      Complex.sub_re, Complex.add_re, Complex.re_ofNat]
    rw [mul_assoc, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rcases le_total 1 (m x) with h|h
    · refine le_add_of_nonneg_of_le (Real.rpow_nonneg (hp x).le _) ?_
      rw [abs_of_nonneg (Real.log_nonneg h)]
      calc
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.log_le_self (hp x).le)
          (Real.rpow_nonneg (hp x).le _)
        _ ≤ _ := by
          rw [← Real.rpow_add_one (hp x).ne']
          exact Real.rpow_le_rpow_of_exponent_le h (by linarith [hu.2])
    · refine le_add_of_le_of_nonneg ?_ (Real.rpow_nonneg (hp x).le _)
      rw [abs_of_nonpos (Real.log_nonpos (hp x).le h), ← Real.log_inv]
      calc
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.log_le_self (inv_nonneg.mpr (hp x).le))
          (Real.rpow_nonneg (hp x).le _)
        _ ≤ _ := by
          rw [← div_eq_mul_inv, ← Real.rpow_sub_one (hp x).ne']
          exact Real.rpow_le_rpow_of_exponent_ge (hp x) h (by linarith [hu.1])
  have hs : Complex.re ⁻¹' Ioo (t.re-1) (t.re+1) ∈ 𝓝 t :=
    Complex.continuous_re.continuousAt (Ioo_mem_nhds (by linarith) (by linarith))
  have hm' : AEStronglyMeasurable (G t) μ :=
    (hi t).1.mul (Measurable.aestronglyMeasurable (by fun_prop))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) hs (Eventually.of_forall fun u => (hi u).1) (hi t)
    hm' (Eventually.of_forall hb)
    ((hi (t-2)).norm.add (hi (t+2)).norm)
    (Eventually.of_forall fun x u _ => hd x u)).2.differentiableAt

end Thesis

namespace CFT.Hecke

open Thesis Place

variable (ψ : Hecke K)

lemma norm_zetaTwist (s : ℂ) (t : Idele K) :
    ‖ψ.zetaTwist s t‖ = Idele.moduleCharacter t ^ s.re := by
  rw [zetaTwist_apply,norm_mul,norm_coe_apply,one_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos (Idele.moduleCharacter_pos t)]

lemma norm_localTwist (v : Place K) (s : ℂ) (x) :
    ‖ψ.localTwist v s x‖ = v.moduleCharacter x ^ s.re := by
  rw [localTwist_apply,norm_mul,norm_coe_component,one_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos (v.moduleCharacter_pos x)]

lemma localZeta_integrable {v : Place K} {f : v.Completion → ℂ} (hf : v.Test f)
    {s : ℂ} (hs : 0 < s.re) :
    Integrable (fun x : v.Completionˣ => f x * ψ.localTwist v s x) v.dmul := by
  have hc := hf.continuous
  exact (hf.integrable_mul_power hs).mono' (by fun_prop) (Eventually.of_forall fun x => by
    rw [norm_mul,norm_localTwist])

lemma localTwist_of_unit (w : FinPlace K) (h : ψ.Unramified w)
    (x : (fin w).Completionˣ) (hx : x ∈ (fin w).subgroup) (s) :
    ψ.localTwist (fin w) s x = 1 := by
  simp [localTwist_apply,h x hx,moduleCharacter_def,(mem_subgroup_fin ..).mp hx]

lemma eventually_localTwist :
    ∀ᶠ v : Place K in cofinite, ∀ x ∈ v.subgroup, ∀ s, ψ.localTwist v s x = 1 :=
  eventually_iff_fin.mpr (ψ.eventually_unramified.mono fun w h => ψ.localTwist_of_unit w h)

lemma finite_localTwist (s) (t : Idele K) :
    Function.HasFiniteMulSupport (fun v => ψ.localTwist v s (t v)) :=
  show ∀ᶠ v in cofinite, ψ.localTwist v s (t v) = 1 by
    filter_upwards [ψ.eventually_localTwist,t.eventually_mem] with v hv hx
    exact hv _ hx _

lemma prod_localTwist (s) (t : Idele K) :
    ψ.zetaTwist s t = ∏ᶠ v, ψ.localTwist v s (t v) := by
  have h : HasProd (fun v => ψ.localTwist v s (t v)) (ψ.zetaTwist s t) :=
    (Idele.hasProd_single t).map (ψ.zetaTwist s) (ψ.continuous_zetaTwist s)
  exact h.tprod_eq.symm.trans (tprod_eq_finprod (ψ.finite_localTwist ..))

lemma localZeta_dilate (v : Place K) (f : v.Completion → ℂ) (a : v.Completionˣ) (s) :
    ψ.localZeta v (fun x => f (a.val * x)) s =
      ψ.localTwist v s (a⁻¹) * ψ.localZeta v f s := by
  unfold localZeta
  rw [← integral_mul_left_eq_self _ a⁻¹, ← integral_const_mul]
  congr 1
  funext x
  dsimp only
  rw [Units.val_mul, Units.val_inv_eq_inv_val, mul_inv_cancel_left₀ a.ne_zero,
    map_mul,mul_left_comm]

lemma localZeta_mul (v : Place K) (f : v.Completion → ℂ) (c : ℂ) (s) :
    ψ.localZeta v (fun x => c * f x) s = c * ψ.localZeta v f s := by
  simp only [localZeta,mul_assoc,integral_const_mul]

lemma localZeta_sub {v : Place K} {f g : v.Completion → ℂ}
    (hf : v.Test f) (hg : v.Test g) {s : ℂ} (hs : 0 < s.re) :
    ψ.localZeta v (fun x => f x - g x) s = ψ.localZeta v f s - ψ.localZeta v g s := by
  simp only [localZeta,sub_mul]
  exact integral_sub (ψ.localZeta_integrable hf hs) (ψ.localZeta_integrable hg hs)

variable (w : FinPlace K)

lemma localTwist_uniformizer (h : ψ.Unramified w) (s) :
    ψ.localTwist (fin w) s w.uniformizer = (ψ.euler w : ℂ) * (w.asIdeal.absNorm : ℂ) ^ (-s) := by
  rw [localTwist_apply, h.euler_eq, moduleCharacter_def, deg_fin, w.norm_eq,
    w.ord_uniformizer, zpow_neg, zpow_one, inv_pow, w.step_pow_deg]
  rw [Complex.ofReal_inv, Complex.inv_cpow_eq_ite,
    Complex.arg_ofReal_of_nonneg (by positivity), ite_eq_right Real.pi_ne_zero.symm,
    Complex.ofReal_natCast, Complex.cpow_neg]

private lemma basic_diff (x : (fin w).Completion) :
    (fin w).basic x - (fin w).basic ((w.uniformizer⁻¹).val * x) =
      if ‖x‖ = 1 then 1 else 0 := by
  have e : ‖(w.uniformizer⁻¹).val * x‖ ≤ 1 ↔ ‖x‖ < 1 := by
    rw [← w.norm_lt_step_iff, norm_mul, Units.val_inv_eq_inv_val, norm_inv,
      w.norm_eq, w.ord_uniformizer, zpow_neg_one, inv_inv,
      mul_lt_iff_lt_one_right w.step_pos]
  simp only [basic,indicator,mem_ofPred,e]
  rcases lt_trichotomy ‖x‖ 1 with h|h|h
  · simp [h,h.le,h.ne]
  · simp [h]
  · simp [h.not_ge,h.not_gt,h.ne']

lemma localZeta_unitTest (s) :
    ψ.localZeta (fin w)
      (CFT.Char.unitTest _ ((ψ.component (fin w))⁻¹)) s = 1 := by
  have e (x : (fin w).Completionˣ) :
      CFT.Char.unitTest _ ((ψ.component (fin w))⁻¹) x * ψ.localTwist (fin w) s x =
        ((fin w).subgroup : Set _).indicator (fun _ => (1 : ℂ)) x := by
    rw [Char.unitTest_val,localTwist_apply,moduleCharacter_def]
    have h : ((ψ.component (fin w) x) : ℂ) ≠ 0 := by
      apply norm_ne_zero_iff.mp; simp
    by_cases hx : ‖x.val‖ = 1 <;> simp [indicator,hx,h]
  simp_rw [localZeta,e]
  rw [integral_indicator (fin w).isOpen_subgroup.measurableSet, setIntegral_const,
    measureReal_def, dmul_units]
  simp

lemma localZeta_basic (h : ψ.Unramified w) {s : ℂ} (hs : 0 < s.re) :
    ψ.localZeta (fin w) (fin w).basic s = (ψ.eulerDen w s)⁻¹ := by
  have hv := test_basic w
  have e := ψ.localZeta_sub hv (hv.dilate w.uniformizer⁻¹) hs
  rw [localZeta_dilate, inv_inv, localTwist_uniformizer _ _ h] at e
  apply eq_inv_of_mul_eq_one_left
  rw [eulerDen, mul_comm, sub_mul, one_mul, ← e, ← ψ.localZeta_unitTest w s]
  unfold localZeta
  congr 1
  funext x
  dsimp only
  rw [basic_diff,Char.unitTest_val]
  split
  · next hx => simp [h x ((mem_subgroup_fin ..).mpr hx)]
  rfl

lemma localZeta_basic_ram (h : ¬ ψ.Unramified w) (s : ℂ) :
    ψ.localZeta (fin w) (fin w).basic s = 0 := by
  unfold Unramified at h
  push Not at h
  obtain ⟨a,ha,hn⟩ := h
  have e := ψ.localZeta_dilate (fin w) (fin w).basic a⁻¹ s
  have hx := (mem_subgroup_fin ..).mp ha
  rw [funext (basic_dilate (a⁻¹).val (by simp [hx])),
    inv_inv,localTwist_apply,moduleCharacter_def,hx,one_pow,
    Complex.ofReal_one,Complex.one_cpow,mul_one] at e
  by_contra h
  exact hn (Subtype.ext ((mul_eq_right₀ h).mp e.symm))

private lemma one_lt_q : 1 < (w.asIdeal.absNorm : ℝ) := by
  exact_mod_cast HeightOneSpectrum.one_lt_absNorm w

lemma integral_norm_basic {s : ℂ} (hs : 0 < s.re) :
    (∫ x : (fin w).Completionˣ, ‖(fin w).basic x * ψ.localTwist (fin w) s x‖ ∂(fin w).dmul)
      = (1 - (w.asIdeal.absNorm : ℝ)^(-s.re))⁻¹ := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_inv,Complex.ofReal_sub,Complex.ofReal_one,
    Complex.ofReal_cpow (by positivity),Complex.ofReal_natCast,Complex.ofReal_neg,
    ← integral_complex_ofReal]
  have e := localZeta_basic (1 : Hecke K) w unramified_one (s := s.re) (by simpa)
  rw [eulerDen,euler_one] at e
  change _ = (1 - 1 * _)⁻¹ at e
  rw [one_mul] at e
  rw [←e,localZeta]
  congr 1
  funext x
  rw [norm_mul,norm_localTwist,Complex.ofReal_mul,
    Complex.ofReal_cpow ((fin w).moduleCharacter_pos x).le, localTwist_apply]
  by_cases h : ‖x.val‖ ≤ 1 <;> simp [basic,h]

lemma norm_euler_term (h : ψ.Unramified w) (s : ℂ) :
    ‖(ψ.euler w : ℂ) * (w.asIdeal.absNorm : ℂ) ^ (-s)‖ =
      (w.asIdeal.absNorm : ℝ) ^ (-s.re) := by
  rw [norm_mul,← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans (one_lt_q w)),
    Complex.neg_re,h.euler_eq,norm_coe_component,one_mul]

lemma norm_euler_term_le (s : ℂ) :
    ‖(ψ.euler w : ℂ) * (w.asIdeal.absNorm : ℂ) ^ (-s)‖ ≤
      (w.asIdeal.absNorm : ℝ) ^ (-s.re) := by
  by_cases h : ψ.Unramified w
  · exact (ψ.norm_euler_term w h s).le
  simp [euler,h, Real.rpow_nonneg]

lemma den_ne {s : ℂ} (hs : s.re ≠ 0) : ψ.eulerDen w s ≠ 0 := by
  by_cases h : ψ.Unramified w
  · intro he
    have eq := ψ.norm_euler_term w h s
    rw [←sub_eq_zero.mp he,norm_one] at eq
    have e : -s.re = 0 := (Real.strictMono_rpow_of_base_gt_one (one_lt_q w)).injective
      (eq.symm.trans (Real.rpow_zero _).symm)
    exact hs (by simpa using e)
  simp [eulerDen,euler,h]

variable {w} {f : (fin w).Completion → ℂ}

lemma localZeta_entire_of_vanish (hf : (fin w).Test f) (h0 : f 0 = 0) (s) :
    AnalyticAt ℂ (ψ.localZeta (fin w) f) s := by
  have hc : HasCompactSupport (fun x : (fin w).Completionˣ => f x) := by
    have h : 0 ∉ tsupport f := notMem_tsupport_iff_eventuallyEq.mpr (by
      filter_upwards [hf.1.eventually_eq 0] with x hx
      exact hx.trans h0)
    exact .of_support_subset_isCompact ((fin w).isCompact_units_preimage hf.2 h)
      (fun _ hx => subset_tsupport _ hx)
  unfold localZeta
  simp_rw [localTwist_apply, ← mul_assoc]
  apply analyticAt_power_integral (fun x : (fin w).Completionˣ => (fin w).moduleCharacter x)
    (by fun_prop) ((fin w).moduleCharacter_pos) (fun x => f x * (ψ.component (fin w) x : ℂ))
  intro t
  simp_rw [mul_assoc, ← localTwist_apply]
  have hfc := hf.continuous
  exact Continuous.integrable_of_hasCompactSupport (by fun_prop) hc.mul_right

lemma exists_localZeta_num (hf : (fin w).Test f) :
    ∃ F : ℂ → ℂ, (∀ s, AnalyticAt ℂ F s) ∧
      ∀ s : ℂ, 0 < s.re → ψ.localZeta (fin w) f s = F s * (ψ.eulerDen w s)⁻¹ := by
  let g (x) := f x - f 0 * (fin w).basic x
  have hg : (fin w).Test g := by
    unfold g
    simp_rw [sub_eq_add_neg, ← neg_mul]
    exact hf.add ((test_basic w).const_mul _)
  have h0 : g 0 = 0 := by simp [g,basic]
  refine ⟨fun s => ψ.localZeta (fin w) g s * ψ.eulerDen w s +
      (if ψ.Unramified w then f 0 else 0), fun s => ?_, fun s hs => ?_⟩
  · exact ((ψ.localZeta_entire_of_vanish hg h0 s).mul
      (ψ.analyticAt_eulerDen w s)).add analyticAt_const
  have e := ψ.localZeta_sub hf ((test_basic w).const_mul (f 0)) hs
  rw [localZeta_mul] at e
  rw [add_mul,mul_assoc,mul_inv_cancel₀ (ψ.den_ne w hs.ne'),mul_one,e]
  split
  · next h => rw [localZeta_basic _ _ h hs, sub_add_cancel]
  · next h => simp [localZeta_basic_ram _ _ h]

end CFT.Hecke

namespace CFT.Hecke
open Place Place.Infinity

variable (ψ : Hecke K) {w : InfinitePlace K}

lemma component_real_pow (hw : w.IsReal) (k : ℕ) (hk : ψ.parity w = (-1)^k)
    (x : (inf w).Completionˣ) :
    (ψ.component (inf w) x : ℂ) = (Real.sign (equivReal hw x) : ℂ)^k := by
  have hx : equivReal hw x ≠ 0 := (map_ne_zero_iff _ (equivReal hw).injective).mpr x.ne_zero
  simp only [component_inf, sign_real hw]
  split
  · next h => rw [Real.sign_of_pos h]; simp
  · next h =>
    rw [Real.sign_of_neg (lt_of_le_of_ne (not_lt.mp h) hx),hk]
    simp

lemma localZeta_real (hw : w.IsReal) (k : ℕ) (hk : ψ.parity w = (-1)^k)
    (f : ℝ → ℂ) (s : ℂ) :
    ψ.localZeta (inf w) (fun x => f (equivReal hw x)) s =
      ∫ x : ℝ, f x * (Real.sign x : ℂ)^k * (↑|x| : ℂ)^(s-1) := by
  apply (dmul_real hw _ _ _).2
  intro x
  rw [localTwist_apply, component_real_pow _ hw k hk, moduleReal hw]
  have hp := (inf w).moduleCharacter_pos x
  rw [moduleReal hw] at hp
  rw [Complex.cpow_sub _ _ (by exact_mod_cast hp.ne'), Complex.cpow_one,
    ← mul_assoc, mul_div_assoc]

lemma localZeta_complex (hw : w.IsComplex) (f : ℂ → ℂ) (s : ℂ) :
    ψ.localZeta (inf w) (fun x => f (equivComplex hw x)) s =
      2 * ∫ x : ℂ, f x * (‖x‖ : ℂ)^(2*(s-1)) := by
  apply (dmul_complex hw _ _ _).2
  intro x
  have hp := (inf w).moduleCharacter_pos x
  rw [moduleComplex hw] at hp
  have e (r : ℝ) (hr : 0 ≤ r) :
      (r : ℂ)^(2*(s-1)) = ((r^2 : ℝ) : ℂ)^(s-1) := by
    simpa using Complex.cpow_mul_ofReal_nonneg hr 2 (s-1)
  rw [localTwist_apply, component_inf, ite_eq_left (sign_complex hw _), moduleComplex hw,
    e _ (norm_nonneg _), Complex.cpow_sub _ _ (by exact_mod_cast hp.ne'), Complex.cpow_one]
  have h1 : ((1:qbar) : ℂ) = 1 := rfl
  rw [h1,one_mul,mul_div_assoc]

end CFT.Hecke
end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Thesis_Spec
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instDiscreteTopologySubtypeMemAddSubgroupPrincipal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instDiscreteTopologySubtypeMemSubgroupRangeUnitsDiag _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsFiniteMeasureOnCompactsUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDensityDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsPretransitiveAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Arith.SUnits.finite _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Tate thesis — interface for Eisenstein series

Assembly node `Thesis.Theory`. Also see independent `Thesis.LTheory` for
Hecke continuation.
-/

section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith.Thesis



open CFT

universe u

variable {K : Type u} [Field K] [NumberField K]

lemma hasProd_places {M : Type*} [CommMonoid M] [TopologicalSpace M] [ContinuousMul M]
    (f : Place K → M) {p : M} (h : HasProd (fun v => f (.fin v)) p) :
    HasProd f ((∏ v, f (.inf v)) * p) := by
  let e : InfinitePlace K ⊕ FinPlace K ≃ Place K :=
    { toFun := Sum.elim Place.inf Place.fin
      invFun := fun v =>
        match v with
        | .inf w => .inl w
        | .fin w => .inr w
      left_inv := by intro x; cases x <;> rfl
      right_inv := by intro x; cases x <;> rfl }
  apply e.hasProd_iff.mp
  exact HasProd.sum (hasProd_fintype _) h

end OAI.NumberTheory.Transcendence.Arith.Thesis
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Shared_Wave
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instSecondCountableTopology _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instSecondCountableTopology _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gaussian and Hermite waves

For the real place calculations in Tate's thesis and the diagonal
restriction of Eisenstein series. The Fourier convention throughout
is the negative-sign one.
-/

section

noncomputable section

open Filter MeasureTheory
open scoped SchwartzMap ContDiff Real

namespace OAI.NumberTheory.Transcendence.Wave

/-! ## A Hermite recursion

The same family works simultaneously for Fourier, Mellin and hyperbolic
orbit integrals. Use a monic recurrence at variance `a` so no square roots
enter.
-/

variable (k : ℕ)

theorem H_zero (x : ℝ) : H 0 x = 1 := by rw [H]

theorem H_one (x : ℝ) : H 1 x = x := by rw [H]

theorem H_step (x : ℝ) :
    H (k+2) x = x * H (k+1) x - (k+1 : ℝ)*a * H k x := by rw [H]

theorem H_temperate : Function.HasTemperateGrowth (H k) := by
  induction k using Nat.twoStepInduction with
  | zero => rw [H]; fun_prop
  | one => rw [H]; fun_prop
  | more k ih ih' => rw [H]; fun_prop

theorem H_neg (x : ℝ) : H k (-x) = (-1)^k * H k x := by
  induction k using Nat.twoStepInduction with
  | zero => simp [H_zero]
  | one => simp [H_one]
  | more k ih ih' =>
    rw [H_step, H_step k x, ih, ih', pow_succ _ k, pow_add]
    ring

theorem H_deriv (x : ℝ) :
    HasDerivAt (H k) (2*π * (x * H k x - H (k+1) x)) x := by
  have ha : 2*π*a = 1 := by unfold a; field_simp
  induction k using Nat.twoStepInduction with
  | zero => simp [H]; exact hasDerivAt_const _ _
  | one =>
    rw [H_step]
    simp [H,ha]
    exact hasDerivAt_id' x
  | more k ih ih' =>
    rw [show k+2+1 = k+1+2 from rfl, H_step (k+1), H]
    convert! ((hasDerivAt_id' x).mul ih').sub (ih.const_mul _) using 1
    all_goals try with_reducible_and_instances rfl
    rw [H_step]
    push_cast
    linear_combination H (k+1) x * ha

theorem G_neg (y x : ℝ) : G k (-y) (-x) = (-1)^k * G k y x := by
  rw [G, G, ← neg_add, H_neg]
  simp [gaussian, mul_assoc]

theorem G_step (y x : ℝ) :
    G (k+2) y x = (x+y)*G (k+1) y x - (k+1 : ℝ)*a * G k y x := by
  rw [G, H_step, G, G]
  ring

theorem G_deriv {x y : ℝ → ℝ} {x' y' t : ℝ} (hx : HasDerivAt x x' t)
    (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s => G k (y s) (x s))
      (2*π*((x'*y t+y'*x t)*G k (y t) (x t) - (x'+y')*G (k+1) (y t) (x t))) t := by
  unfold G gaussian
  convert! ((H_deriv k _).comp t (hx.add hy)).mul
    ((((hx.pow 2).const_mul _).exp).mul (((hy.pow 2).const_mul _).exp)) using 1
  all_goals try with_reducible_and_instances rfl
  simp only [Function.comp_apply, Pi.pow_apply, Pi.add_apply, Pi.mul_apply]
  ring

theorem G_schwartz (y : ℝ) :
    ∃ f : 𝓢(ℝ, ℂ), ∀ x, f x = (G k y x : ℂ) := by
  have ht : Function.HasTemperateGrowth
      (fun x => (H k (x+y) : ℂ) * gaussian y) := by
    have : Function.HasTemperateGrowth (fun x => H k (x+y)) :=
      (H_temperate k).comp (by fun_prop)
    fun_prop
  refine ⟨(SchwartzMap.smulLeftCLM ℂ (fun x => (H k (x+y):ℂ) * gaussian y))
    (schwartz ℝ Real.pi_pos), fun x => ?_⟩
  rw [SchwartzMap.smulLeftCLM_apply_apply ht, smul_eq_mul]
  change _ * (Real.exp (-π*‖x‖^2) : ℂ) = _
  simp [G, gaussian]
  ring

theorem G_integrable (y : ℝ) :
    Integrable (fun x => (G k y x : ℂ)) := by
  obtain ⟨f,hf⟩ := G_schwartz k y
  simp_rw [← hf]
  exact f.integrable

section Fourier

open FourierTransform

private theorem transform_step (y b : ℝ) :
    transform (k+1) y b = ((y:ℂ) - Complex.I * b) * transform k y b := by
  let f (x : ℝ) := (G k y x : ℂ)
  let g (x : ℝ) := (G (k+1) y x : ℂ)
  have d (x : ℝ) : HasDerivAt f (2 * (π:ℂ) * ((y:ℂ) * f x - g x)) x := by
    simpa using (G_deriv k (hasDerivAt_id' x) (hasDerivAt_const x y)).ofReal_comp
  have eq : deriv f = _ := funext fun x => (d x).deriv
  have hd : Integrable (deriv f) := by
    rw [eq]
    exact (((G_integrable k y).const_mul _).sub (G_integrable _ y)).const_mul _
  have h : 2 * (π:ℂ) * ((y:ℂ)*transform k y b - transform (k+1) y b)
      = 2 * π * Complex.I * b * transform k y b := by
    calc
      _ = 𝓕 (deriv f) b := by
        rw [Real.fourier_real_eq_integral_exp_smul, eq]
        have hi (l) : Integrable (fun x : ℝ => twist b x * (G l y x : ℂ)) :=
          (G_integrable l y).bdd_mul (c := 1) (by unfold twist; fun_prop)
            (Eventually.of_forall fun x => by simp only [twist, Complex.norm_exp_ofReal_mul_I, le_rfl])
        unfold transform
        rw [← integral_const_mul, ← integral_sub ((hi k).const_mul _) (hi (k+1)),
          ← integral_const_mul]
        apply integral_congr_ae
        refine Eventually.of_forall fun x => ?_
        simp only [smul_eq_mul, twist, f, g]
        ring
      _ = _ := by
        rw [Real.fourier_deriv (G_integrable k y) (fun x => (d x).differentiableAt) hd]
        beta_reduce
        rw [Real.fourier_real_eq_integral_exp_smul]
        rfl
  apply mul_left_cancel₀ (show 2*(π:ℂ) ≠ 0 by exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero)
  linear_combination -h

private theorem transform_eq (y b : ℝ) :
    transform k y b = ((y:ℂ) - Complex.I * b)^k * (gaussian b * gaussian y) := by
  induction k with
  | zero =>
    have hg := congrFun (fourier_gaussian_pi (b := 1) (by simp)) b
    have h : ∫ x : ℝ, twist b x * (gaussian x:ℂ) = gaussian b := by
      simpa [Real.fourier_real_eq_integral_exp_smul, twist, gaussian] using hg
    rw [pow_zero, one_mul, ← h, ← integral_mul_const]
    simp [transform, G, H_zero, mul_assoc]
  | succ k ih =>
    rw [transform_step, ih, pow_succ', mul_assoc]

theorem G_fourier (y b : ℝ) :
    ∫ x : ℝ, (G k y x:ℂ) * Complex.exp (-2 * π * Complex.I * x * b)
      = ((y:ℂ) - Complex.I * b)^k * (gaussian b * gaussian y) := by
  rw [← transform_eq]
  unfold transform
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [twist]
  push_cast
  ring_nf

end Fourier

/-! ## Mellin transform -/

open Set

theorem radial_gaussian_mellin {b : ℝ} (hb : 0 < b) {s : ℂ} (hs : 0 < s.re) :
    2 * ∫ x : ℝ in Ioi 0, (x:ℂ)^(s-1) * (Real.exp (-b*x^2):ℂ)
      = (b:ℂ)^(-(s/2)) * Complex.Gamma (s/2) := by
  have hp : 0 < (s/2).re := by simpa using hs
  have hb' := Complex.cpow_mul_ofReal_nonneg hb.le (-1) (s/2)
  simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul,
    Real.rpow_neg_one, ← one_div, Complex.ofReal_div] at hb'
  rw [hb', ← Complex.integral_cpow_mul_exp_neg_mul_Ioi hp hb]
  conv_rhs => rw [← integral_comp_rpow_Ioi_of_pos (p := 2) (by norm_num)]
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  have hx' : (x:ℂ) ≠ 0 := by exact_mod_cast (mem_Ioi.mp hx).ne'
  rw [Complex.real_smul, ← Complex.cpow_mul_ofReal_nonneg (mem_Ioi.mp hx).le]
  rw [show s-1=1+2*(s/2-1) by ring, Complex.cpow_add _ _ hx', Complex.cpow_one]
  push_cast
  norm_num
  ring

/-- Recover an even function's integral if its positive-axis
integral is nonzero (which implies integrability). -/
theorem even_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a : E}
    (he : ∀ x, f (-x) = f x) (ha : ∫ x in Ioi 0, f x = a) (hne : a ≠ 0) :
    Integrable f ∧ ∫ x, f x = a + a := by
  have hb : ∫ x in Iic 0, f x = a := by
    simpa only [he, ha, neg_zero] using (integral_comp_neg_Ioi 0 f).symm
  have hi₁ : IntegrableOn f (Ioi 0) :=
    of_not_not (fun h => hne (ha.symm.trans (integral_undef h)))
  have hi₂ : IntegrableOn f (Iic 0) :=
    of_not_not (fun h => hne (hb.symm.trans (integral_undef h)))
  have hi : Integrable f := by simpa using hi₂.union hi₁
  exact ⟨hi, by simpa [ha,hb] using (integral_add_compl (s := Ioi 0) measurableSet_Ioi hi).symm⟩

theorem J_zero (s : ℂ) : J 0 s = Complex.Gammaℝ s := by rw [J]

theorem J_one (s : ℂ) : J 1 s = Complex.Gammaℝ (s+1) := by rw [J]

private theorem mellin_zero {s : ℂ} (hs : 0 < s.re) :
    Integrable (mellin 0 s) ∧ ∫ x, mellin 0 s x = J 0 s := by
  have hi : ∫ x in Ioi 0, mellin 0 s x = Complex.Gammaℝ s / 2 := by
    rw [eq_div_iff (by simp), mul_comm, Complex.Gammaℝ_def,
      neg_div, ← radial_gaussian_mellin Real.pi_pos hs]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    simp [mellin, G, H_zero, gaussian, abs_of_pos (mem_Ioi.mp hx), mul_comm]
  simpa [J_zero] using even_integral (by simp [mellin, G, H_zero, gaussian]) hi
    (div_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hs) (by simp))

private theorem mellin_even (s : ℂ) :
    ∀ x, mellin k s (-x) = mellin k s x := by
  intro x
  have h := G_neg k 0 x
  rw [neg_zero] at h
  rw [mellin, h, Real.sign_neg, abs_neg, mellin]
  push_cast
  rw [mul_right_comm ((-1:ℂ)^k), ← mul_pow]
  simp [mul_comm]

private theorem mellin_one_step (s : ℂ) :
    mellin 1 s =ᵐ[volume] mellin 0 (s+1) := by
  filter_upwards [volume.ae_ne 0] with x hx
  wlog hp : 0 < x generalizing x
  · rw [← mellin_even, ← mellin_even 0 _ x]
    exact this (-x) (neg_ne_zero.mpr hx) (by grind)
  simp only [mellin, Real.sign_of_pos hp, abs_of_pos hp, G, H_zero, H_one]
  rw [show s+1-1=s-1+1 by ring, Complex.cpow_add _ _ (by exact_mod_cast hx),
    Complex.cpow_one]
  push_cast
  ring

private theorem mellin_step (s : ℂ) :
    mellin (k+2) s =ᵐ[volume]
      fun x => mellin (k+1) (s+1) x - (k+1:ℂ)*a * mellin k s x := by
  filter_upwards [volume.ae_ne 0] with x hx
  wlog hp : 0 < x generalizing x
  · simpa only [mellin_even] using this (-x) (neg_ne_zero.mpr hx) (by grind)
  simp only [mellin, Real.sign_of_pos hp, abs_of_pos hp, G_step]
  rw [show s+1-1=s-1+1 by ring, Complex.cpow_add _ _ (by exact_mod_cast hx),
    Complex.cpow_one]
  push_cast
  simp only [one_pow]
  ring

theorem G_mellin {s : ℂ} (hs : 0 < s.re) :
    let f (x : ℝ) :=
      (G k 0 x:ℂ) * (Real.sign x:ℂ)^k * (↑|x|:ℂ)^(s-1)
    Integrable f ∧ ∫ x, f x = J k s := by
  change Integrable (mellin k s) ∧ ∫ x, mellin k s x = _
  induction k using Nat.twoStepInduction generalizing s with
  | zero => exact mellin_zero hs
  | one =>
    rw [J_one, integral_congr_ae (mellin_one_step s)]
    exact ⟨(mellin_zero (by simpa using add_pos hs one_pos)).1.congr (mellin_one_step s).symm,
      (mellin_zero (by simpa using add_pos hs one_pos)).2.trans (J_zero _)⟩
  | more k ih ih' =>
    obtain ⟨hi,he⟩ := ih hs
    obtain ⟨hi',he'⟩ := ih' (s := s+1) (by simpa using add_pos hs one_pos)
    refine ⟨(hi'.sub (hi.const_mul _)).congr (mellin_step k s).symm, ?_⟩
    rw [integral_congr_ae (mellin_step k s), integral_sub hi' (hi.const_mul _),
      integral_const_mul, he', he]
    exact (by conv_rhs => rw [J])

/-- Companion Gaussian integral for a complex place. -/
theorem complex_mellin {s : ℂ} (hs : 0 < s.re) :
    2 * ∫ z : ℂ, (Real.exp (-(2*π)*‖z‖^2):ℂ) * (‖z‖:ℂ)^(2*(s-1))
      = π * Complex.Gammaℂ s := by
  rw [integral_fun_norm_addHaar (volume : Measure ℂ)
    (fun x => (Real.exp (-(2*π)*x^2):ℂ) * (x:ℂ)^(2*(s-1)))]
  have h : ∫ x : ℝ in Ioi 0, x • ((Real.exp (-(2*π)*x^2):ℂ) * (x:ℂ)^(2*(s-1)))
      = ∫ x : ℝ in Ioi 0, (x:ℂ)^(2*s-1) * (Real.exp (-(2*π)*x^2):ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    have hx' : (x:ℂ) ≠ 0 := by exact_mod_cast (mem_Ioi.mp hx).ne'
    rw [Complex.real_smul, show 2*s-1=2*(s-1)+1 by ring,
      Complex.cpow_add _ _ hx', Complex.cpow_one]
    ring
  have hm := radial_gaussian_mellin (b := 2*π) (by positivity) (s := 2*s) (by simpa)
  rw [show 2*s/2=s by ring, Complex.ofReal_mul, Complex.ofReal_ofNat] at hm
  have hv : volume.real (Metric.ball (0:ℂ) 1) = π := by
    simp [Measure.real, Complex.volume_ball]
  rw [show Module.finrank ℝ ℂ = 2 by simp, hv]
  simp only [Nat.reduceSub, pow_one]
  rw [h, Complex.real_smul, two_smul, Complex.Gammaℂ_def]
  linear_combination 2 * (π:ℂ) * hm

end OAI.NumberTheory.Transcendence.Wave
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Thesis_Standard
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsCyclicAlgEquivSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCompactSpaceSubtypeGQpMemSubgroupLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteDimensionalPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteIndexGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsAlgClosedRes _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsGaloisPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalInertia _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.SUnits.finite _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onH_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onRel_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.cycChar_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeHom_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixedField_localGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixingSubgroup_localField _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.mem_localInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.norm_completionEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.apply_archConj _root_.OAI.NumberTheory.Transcendence.Arith.archConjK_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_one _root_.OAI.NumberTheory.Transcendence.Arith.coe_archConjK _root_.OAI.NumberTheory.Transcendence.Arith.coe_conjQ _root_.OAI.NumberTheory.Transcendence.Arith.conjQ_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.dim_res _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.mem_above _root_.OAI.NumberTheory.Transcendence.Artin.res_refl _root_.OAI.NumberTheory.Transcendence.Artin.res_res _root_.OAI.NumberTheory.Transcendence.GKEquiv_apply _root_.OAI.NumberTheory.Transcendence.GK_apply_inclAlg _root_.OAI.NumberTheory.Transcendence.GKrel_self _root_.OAI.NumberTheory.Transcendence.GalLift.coe_pull _root_.OAI.NumberTheory.Transcendence.coe_inclAlg _root_.OAI.NumberTheory.Transcendence.coe_restrictRel _root_.OAI.NumberTheory.Transcendence.galRelEquiv_mk _root_.OAI.NumberTheory.Transcendence.inclAlg_restrictRel _root_.OAI.NumberTheory.Transcendence.ker_restrictRel _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Standard test tensors and gamma factors

See also `Shared.Wave` for the wave computations.
-/

section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K]

namespace Place.Infinity

variable {w : InfinitePlace K}

lemma test_wave (hw : w.IsReal) (k : ℕ) (y : ℝ) :
    (inf w).Test (wave hw k y) := by
  obtain ⟨g,hg⟩ := Wave.G_schwartz k y
  exact (test_iff_real hw _).mpr ⟨g,funext fun _ => (hg _).symm⟩

lemma fourier_wave (hw : w.IsReal) (k : ℕ) (y : ℝ) (x) :
    (inf w).fourier (wave hw k y) x =
      ((y : ℂ) - Complex.I * equivReal hw x)^k *
        ((Wave.gaussian (equivReal hw x) : ℂ) * (Wave.gaussian y : ℂ)) := by
  rw [show wave hw k y = (fun z => (Wave.G k y (equivReal hw z) : ℂ)) by rfl,
    fourier_real hw (fun z => (Wave.G k y z : ℂ))]
  dsimp only
  rw [Real.fourier_real_eq_integral_exp_smul, ← Wave.G_fourier]
  congr 1
  funext t
  rw [smul_eq_mul, mul_comm]
  congr 2
  push_cast <;> ring

lemma fourier_wave_small (hw : w.IsReal) {k : ℕ} (hk : k = 0 ∨ k = 1) :
    (inf w).fourier (wave hw k 0) = fun x => (-Complex.I)^k * wave hw k 0 x := by
  funext x
  rw [fourier_wave]
  rcases hk with rfl|rfl
  · simp [wave,Wave.G,Wave.H_zero]
  · simp [wave,Wave.G,Wave.H_one,mul_assoc]

end Place.Infinity

namespace CFT.Hecke
open Thesis Place Infinity

variable (ψ : Hecke K)

lemma localZeta_wave {w : InfinitePlace K} (hw : w.IsReal) (k : ℕ)
    (hk : ψ.parity w = (-1)^k) {s : ℂ} (hs : 0 < s.re) :
    ψ.localZeta (inf w) (wave hw k 0) s = Wave.J k s :=
  (ψ.localZeta_real hw k hk (fun x => Wave.G k 0 x) s).trans (Wave.G_mellin k hs).2

lemma parityBit_small (w : InfinitePlace K) :
    ψ.parityBit w = 0 ∨ ψ.parityBit w = 1 := by
  unfold parityBit; split <;> simp

lemma parity_eq_bit (w : InfinitePlace K) : ψ.parity w = (-1)^(ψ.parityBit w) := by
  unfold parityBit; split
  · simpa
  · next h => simpa using (ψ.parity_eq_or w).resolve_left h

lemma parityBit_inv (w : InfinitePlace K) : ψ⁻¹.parityBit w = ψ.parityBit w := by
  simp [parityBit, parity]
  rfl

lemma parityBit_one (w : InfinitePlace K) : (1 : Hecke K).parityBit w = 0 := by
  simp [parityBit, parity]

lemma standard_real {w : InfinitePlace K} (hw : w.IsReal) :
    ψ.standard (inf w) = wave hw (ψ.parityBit w) 0 := by
  rw [standard,dite_eq_left hw]

lemma standard_complex {w : InfinitePlace K} (hw : w.IsComplex) :
    ψ.standard (inf w) =
      fun x => (Real.exp (-(2*Real.pi) * ‖equivComplex hw x‖^2) : ℂ) := by
  rw [standard,dite_eq_right (InfinitePlace.not_isReal_iff_isComplex.mpr hw)]
  simp

lemma test_standard : Thesis.Test ψ.standard where
  each v := by
    cases v with
    | inf w =>
      rcases w.isReal_or_isComplex with hw|hw
      · rw [standard_real _ hw]; exact test_wave ..
      · rw [standard_complex _ hw,test_iff_complex hw]
        exact ⟨Wave.schwartz ℂ (show 0 < 2*Real.pi by positivity),rfl⟩
    | fin w =>
      rw [standard]
      split
      · exact test_basic _
      · exact CFT.Char.test_unitTest ..
  basic := eventually_iff_fin.mpr (ψ.eventually_unramified.mono fun w h => by rw [standard,ite_eq_left h])

lemma localZeta_standard_fin (w : FinPlace K) {s : ℂ} (hs : 0 < s.re) :
    ψ.localZeta (fin w) (ψ.standard (fin w)) s = (ψ.eulerDen w s)⁻¹ := by
  rw [standard]
  split
  · next h => exact ψ.localZeta_basic w h hs
  · next h => simp [localZeta_unitTest,eulerDen,euler,h]

lemma localZeta_standard_inf (w : InfinitePlace K) {s : ℂ} (hs : 0 < s.re) :
    ψ.localZeta (inf w) (ψ.standard (inf w)) s = ψ.gammaFactor w s := by
  rw [gammaFactor]
  split
  · next hw =>
    rw [standard_real _ hw,localZeta_wave _ hw _ (ψ.parity_eq_bit w) hs]
    rcases ψ.parityBit_small w with h|h <;> simp [h,Wave.J_zero,Wave.J_one]
  · next hw =>
    have hc := InfinitePlace.not_isReal_iff_isComplex.mp hw
    rw [standard_complex _ hc]
    exact (ψ.localZeta_complex hc (fun z => Real.exp (-(2*Real.pi) * ‖z‖^2)) s).trans
      (Wave.complex_mellin hs)

lemma gammaFactor_ne (w : InfinitePlace K) {s : ℂ} (hs : 0 < s.re) :
    ψ.gammaFactor w s ≠ 0 := by
  unfold gammaFactor
  split
  · exact Complex.Gammaℝ_ne_zero_of_re_pos (by rw [Complex.add_re,Complex.natCast_re]; positivity)
  · rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one]
    exact mul_ne_zero (by exact_mod_cast Real.pi_ne_zero)
      (mul_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hs)
        (Complex.Gammaℝ_ne_zero_of_re_pos (by simpa using add_pos hs zero_lt_one)))

lemma differentiable_gammaFactor_inv (w : InfinitePlace K) :
    Differentiable ℂ (fun s => (ψ.gammaFactor w s)⁻¹) := by
  have h := Complex.differentiable_Gammaℝ_inv
  unfold gammaFactor
  split
  · exact h.comp (differentiable_id.add_const _)
  · simp_rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one, mul_inv]
    exact (differentiable_const _).mul (h.mul (h.comp (differentiable_id.add_const _)))

lemma analyticAt_invArch (s : ℂ) : AnalyticAt ℂ ψ.invArch s :=
  (Differentiable.fun_finsetProd (fun w _ => ψ.differentiable_gammaFactor_inv w)).analyticAt _

lemma invArch_ne {s : ℂ} (hs : 0 < s.re) : ψ.invArch s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun w _ => inv_ne_zero (ψ.gammaFactor_ne w hs)

lemma invArch_one_zero : (1 : Hecke K).invArch 0 = 0 := by
  have h : Complex.Gammaℝ 0 = 0 := Complex.Gammaℝ_eq_zero_iff.mpr ⟨0,by simp⟩
  let w := Classical.arbitrary (InfinitePlace K)
  unfold invArch
  apply Finset.prod_eq_zero (Finset.mem_univ w)
  unfold gammaFactor
  split
  · simp [parityBit_one,h]
  · simp [← Complex.Gammaℝ_mul_Gammaℝ_add_one,h]

lemma invArch_ne_int [IsTotallyReal K] (n : ℤ)
    (h : ∀ w, ψ.parity w = (-1)^(1-n)) : ψ.invArch n ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun w _ => inv_ne_zero ?_
  rw [gammaFactor, ite_eq_left (IsTotallyReal.isReal w)]
  intro he
  obtain ⟨m,hm⟩ := Complex.Gammaℝ_eq_zero_iff.mp he
  have hm' : n + ψ.parityBit w = -(2*m : ℤ) := by exact_mod_cast hm
  specialize h w
  rw [ψ.parity_eq_bit w,
    show 1-n = 1 + (ψ.parityBit w : ℤ) + 2*m by omega,
    zpow_add₀ (by simp), zpow_mul, zpow_ofNat, neg_one_sq,
    one_zpow, mul_one, zpow_add₀ (by simp), zpow_one,zpow_natCast] at h
  exact (show (-1 : qbar) ≠ 1 by norm_num) ((mul_eq_right₀ (by simp)).mp h.symm)

lemma standard_product {s L Z : ℂ} (hs : 0 < s.re)
    (hL : HasProd (fun w => (ψ.eulerDen w s)⁻¹) L)
    (hZ : HasProd (fun v => ψ.localZeta v (ψ.standard v) s) Z) :
    ψ.invArch s * Z = L := by
  have hf : HasProd (fun w => ψ.localZeta (fin w) (ψ.standard (fin w)) s) L := by
    simpa only [localZeta_standard_fin _ _ hs]
  rw [hZ.unique (hasProd_places _ hf), ← mul_assoc, invArch]
  simp_rw [localZeta_standard_inf _ _ hs, ← Finset.prod_mul_distrib,
    inv_mul_cancel₀ (ψ.gammaFactor_ne _ hs)]
  simp

private lemma hat_ratio [IsTotallyReal K] (v : Place K) :
    ∃ F : ℂ → ℂ, (∀ s, AnalyticAt ℂ F s) ∧
      ∀ s : ℂ, 0 < s.re →
        ψ.localZeta v (hat ψ⁻¹.standard v) s =
          ψ.localZeta v (ψ.standard v) s * F s := by
  cases v with
  | fin w =>
    obtain ⟨F,ha,h⟩ := ψ.exists_localZeta_num (ψ⁻¹.test_standard.hat.each (fin w))
    refine ⟨F,ha,fun s hs => ?_⟩
    rw [localZeta_standard_fin _ _ hs,h s hs,mul_comm]
  | inf w =>
    refine ⟨fun _ => (-Complex.I)^(ψ.parityBit w), fun _ => analyticAt_const, fun s _ => ?_⟩
    have hw := IsTotallyReal.isReal w
    rw [hat, standard_real _ hw, standard_real _ hw, parityBit_inv,
      fourier_wave_small hw (ψ.parityBit_small w), localZeta_mul, mul_comm]

/-- The right half-plane product for the dual test is that for the standard test
times an entire function. -/
lemma dual_product [IsTotallyReal K] :
    ∃ F : ℂ → ℂ, (∀ s, AnalyticAt ℂ F s) ∧
      ∀ (s Z Z' : ℂ), 0 < s.re →
        HasProd (fun v => ψ.localZeta v (ψ.standard v) s) Z →
        HasProd (fun v => ψ.localZeta v (hat ψ⁻¹.standard v) s) Z' →
        Z' = Z * F s := by
  choose F ha h using ψ.hat_ratio
  have he : ∀ᶠ v in cofinite, hat ψ⁻¹.standard v = ψ.standard v := by
    filter_upwards [ψ⁻¹.test_standard.hat.basic, ψ.test_standard.basic] with v hv hv'
    exact hv.trans hv'.symm
  obtain ⟨S,hS⟩ := outside_finset he
  refine ⟨fun s => ∏ v ∈ S, F v s, ?_, fun s Z Z' hs hZ hZ' => ?_⟩
  · intro s
    exact Finset.analyticAt_fun_prod _ (fun v _ => ha v s)
  have hP : HasProd (fun v => if v ∈ S then F v s else 1) (∏ v ∈ S, F v s) := by
    have eq : (∏ v ∈ S, if v ∈ S then F v s else 1) = ∏ v ∈ S, F v s :=
      Finset.prod_congr rfl fun _ hv => ite_eq_left hv
    rw [← eq]
    exact hasProd_prod_of_ne_finset_one (fun _ hv => ite_eq_right hv)
  apply hZ'.unique
  convert! hZ.mul hP using 1
  all_goals try with_reducible_and_instances rfl
  funext v
  by_cases hv : v ∈ S
  · rw [ite_eq_left hv, h v s hs]
  · rw [ite_eq_right hv, mul_one, hS v hv]

end CFT.Hecke
end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Thesis_Integration
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Integration on restricted products

`Projective μ ν`: for all sufficiently large finite blocks, projecting the measure μ
restricted to the corresponding open subgroup gives product of the local measures ν.

* `Projective.integral` — Euler product formula for pure tensors (absolute convergence).
* `projective_of_haar` turns normalization on one box into normalization on
  all large blocks, for Haar measures.

-/

section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith.RProd

open scoped RestrictedProduct ENNReal

variable {ι : Type*} {X : ι → Type*}

variable [∀ i, MeasurableSpace (X i)]

section Projective

variable {A : ∀ i, Set (X i)}

variable [MeasurableSpace (Πʳ i, [X i, A i])]

variable {μ : Measure (Πʳ i, [X i, A i])} {ν : ∀ i, Measure (X i)}
  [∀ i, SigmaFinite (ν i)] {k : Type*} [RCLike k]

/-- Euler integration with absolute convergence. -/
lemma Projective.integral [Countable ι] (h : Projective μ ν)
    (f : ∀ i, X i → k)
    (hf : ∀ i, Integrable (f i) (ν i))
    (he : ∀ᶠ i in cofinite, ∀ x ∈ A i, f i x = 1)
    (hp : Multipliable (fun i => ∫ x, ‖f i x‖ ∂ν i)) :
    let F (x : Πʳ i, [X i, A i]) := ∏ᶠ i, f i (x i)
    Integrable F μ ∧
    HasProd (fun i => ∫ x, f i x ∂ν i) (∫ x, F x ∂μ) ∧
    HasProd (fun i => ∫ x, ‖f i x‖ ∂ν i) (∫ x, ‖F x‖ ∂μ) := by
  intro F
  have e : ∀ᶠ S in atTop,
      IntegrableOn F (RProd.slice S) μ ∧
      (∫ x in RProd.slice S, F x ∂μ) = (∏ i ∈ S, ∫ x, f i x ∂ν i) ∧
      (∫ x in RProd.slice S, ‖F x‖ ∂μ) = ∏ i ∈ S, ∫ x, ‖f i x‖ ∂ν i := by
    filter_upwards [h.eventually, eventually_outside he] with S hm he'
    let g (x : (i : S) → X i) := ∏ i : S, f i (x i)
    have hg : Integrable g (.pi fun i => ν i) :=
      .fintype_prod_dep fun i => hf i
    have eq : F =ᵐ[μ.restrict (RProd.slice S)] fun x => g (block S x) := by
      filter_upwards [ae_restrict_mem (h.slice S)] with x hx
      refine Eq.trans ?_ (S.prod_attach fun i => f i (x i)).symm
      refine finprod_eq_prod_of_mulSupport_subset _ fun i hi => ?_
      by_contra hi'
      exact hi (he' i hi' _ (hx i hi'))
    refine ⟨((hm.integrable_comp hg.1).mpr hg).congr eq.symm, ?_, ?_⟩
    · rw [integral_congr_ae eq, ← integral_map hm.measurable.aemeasurable
        (hm.map_eq.symm ▸ hg.1), hm.map_eq]
      exact (integral_fintype_prod_eq_prod fun i : S => f i).trans
        (S.prod_attach fun i => ∫ x, f i x ∂ν i)
    · have eq' : (fun x => ‖F x‖) =ᵐ[μ.restrict (RProd.slice S)] fun x => ‖g (block S x)‖ :=
        eq.mono fun _ h' => congrArg norm h'
      rw [integral_congr_ae eq', ← integral_map (f := fun y => ‖g y‖) hm.measurable.aemeasurable
        (hm.map_eq.symm ▸ hg.norm.1), hm.map_eq]
      simp_rw [g, norm_prod]
      exact (integral_fintype_prod_eq_prod fun (i : S) x => ‖f i x‖).trans
        (S.prod_attach fun i => ∫ x, ‖f i x‖ ∂ν i)
  have hc : AECover μ atTop RProd.slice :=
    ⟨.of_forall fun x => eventually_outside x.2, h.slice⟩
  have hfi : Integrable F μ := by
    obtain ⟨I, hI⟩ := hp
    refine hc.integrable_of_integral_norm_tendsto I (fun S => ?_) ?_
    · obtain ⟨T, hT, hST⟩ := (e.and (eventually_ge_atTop S)).exists
      exact hT.1.mono_set fun _ hx i hi => hx i (mt (@hST i) hi)
    · exact hI.congr' (e.mono fun _ hS => hS.2.2.symm)
  exact ⟨hfi,
    (hc.integral_tendsto_of_countably_generated hfi).congr' (e.mono fun _ hS => hS.2.1),
    (hc.integral_tendsto_of_countably_generated hfi.norm).congr' (e.mono fun _ hS => hS.2.2)⟩

lemma Projective.integral_basic [Countable ι] (h : Projective μ ν)
    (f : ∀ i, X i → k) (hf : ∀ i, Integrable (f i) (ν i))
    (he : ∀ᶠ i in cofinite, MeasurableSet (A i) ∧ ν i (A i) = 1 ∧
        f i = (A i).indicator fun _ => 1) :
    let F (x : Πʳ i, [X i, A i]) := ∏ᶠ i, f i (x i)
    Integrable F μ ∧
    (∫ x, F x ∂μ) = (∏ᶠ i, ∫ x, f i x ∂ν i) ∧
    (∫ x, ‖F x‖ ∂μ) = ∏ᶠ i, ∫ x, ‖f i x‖ ∂ν i := by
  have hn : ∀ᶠ i in cofinite, (∫ x, ‖f i x‖ ∂ν i) = 1 := by
    filter_upwards [he] with i ⟨ha, hv, hi⟩
    simp [hi, norm_indicator_eq_indicator_norm, integral_indicator ha, Measure.real, hv]
  have hp : ∀ᶠ i in cofinite, (∫ x, f i x ∂ν i) = 1 := by
    filter_upwards [he] with i ⟨ha, hv, hi⟩
    simp [hi, integral_indicator ha, Measure.real, hv]
  obtain ⟨hi, h1, h2⟩ := h.integral f hf
    (he.mono fun i he x hx => by rw [he.2.2, indicator_of_mem hx])
    (multipliable_of_hasFiniteMulSupport hn)
  exact ⟨hi, h1.tprod_eq.symm.trans (tprod_eq_finprod hp),
    h2.tprod_eq.symm.trans (tprod_eq_finprod hn)⟩

end Projective

end OAI.NumberTheory.Transcendence.Arith.RProd
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_MixedTate_Rankin_Domain
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Integration, fundamental domains, and the Petersson product

We use honest (measurable) orbit representatives at a torsion-free
level; the extra condition in `SiegelDomain` is for growth control.
For level independence we prove a reusable abstract unfolding lemma,
`unfold_tile`. This file proves the interfaces of `Petersson`.
-/

section
noncomputable section

open scoped ComplexConjugate MatrixGroups
open CongruenceSubgroup UpperHalfPlane

namespace OAI.NumberTheory.Transcendence.MixedTate.Rankin

open MeasureTheory Set
open scoped NNReal Pointwise

open ModularGroup

/-- A measurable fundamental domain inside any measurable set meeting
all orbits. -/
lemma exact_tile (G X : Type*) [Group G] [Countable G] [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [LindelofSpace X] [T2Space X]
    [LocallyCompactSpace X] [Nonempty X] [MulAction G X] [ContinuousConstSMul G X]
    [ProperlyDiscontinuousSMul G X] (free : ∀ g : G, ∀ x : X, g • x = x → g = 1)
    (s : Set X) (hs : MeasurableSet s) (meet : ∀ x : X, ∃ g : G, g • x ∈ s) :
    ∃ t ⊆ s, MeasurableSet t ∧ ∀ x : X, ∃! g : G, g • x ∈ t := by
  classical
  choose U hU drop using ProperlyDiscontinuousSMul.exists_nhds_image_smul_eq_self G (T := X)
  obtain ⟨a, cover⟩ := isLindelof_univ.indexed_countable_subcover (fun x => interior (U x))
    (fun _ => isOpen_interior)
    (fun x _ => mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (hU x)⟩)
  let v n := s ∩ interior (U (a n))
  have mv (n) : MeasurableSet (v n) := hs.inter isOpen_interior.measurableSet
  refine ⟨⋃ n, v n \ (⋃ m < n, ⋃ g : G, (g • ·) ⁻¹' v m),
    iUnion_subset fun _ _ h => h.1.1, ?_, ?_⟩
  · exact .iUnion fun n => (mv n).diff (.iUnion fun m => .iUnion fun _ =>
      .iUnion fun g => (mv m).preimage (measurable_const_smul g))
  intro x
  have h : ∃ n, ∃ g : G, g • x ∈ v n := by
    obtain ⟨g,hg⟩ := meet x
    obtain ⟨n,hn⟩ := mem_iUnion.mp (cover (mem_univ (g • x)))
    exact ⟨n,g,hg,hn⟩
  obtain ⟨g,hg⟩ := Nat.find_spec h
  refine ⟨g, mem_iUnion.mpr ⟨_, hg, ?_⟩, ?_⟩
  · simp only [mem_iUnion, mem_preimage, not_exists]
    intro m hm k hk
    exact Nat.find_min h hm ⟨k*g, mul_smul k g x ▸ hk⟩
  · intro g' hg'
    obtain ⟨m,hm,hno⟩ := mem_iUnion.mp hg'
    have hle : Nat.find h ≤ m := Nat.find_min' h ⟨_, hm⟩
    rcases hle.eq_or_lt with rfl|hlt
    · have he := free (g' * g⁻¹) _ (drop (a (Nat.find h)) _
        ⟨_, ⟨_, interior_subset hg.2, by simp [mul_smul]⟩, interior_subset hm.2⟩)
      exact mul_inv_eq_one.mp he
    · refine (hno (mem_iUnion₂.mpr ⟨_, hlt, mem_iUnion.mpr ⟨g * g'⁻¹, ?_⟩⟩)).elim
      simpa only [mem_preimage, mul_smul, inv_smul_smul] using hg

open Matrix

open ModularForm

open scoped ComplexOrder

end OAI.NumberTheory.Transcendence.MixedTate.Rankin
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Thesis_Unfold
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Unfolding along a discrete subgroup

Existence of exact measurable fundamental domain (using `MixedTate.Rankin.exact_tile`).
Unfolding the periodization of an integrable function.
-/

section
noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology Pointwise ENNReal

namespace OAI.NumberTheory.Transcendence.Arith.Thesis

section
variable {G : Type*} [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

lemma tile [Group G] [IsTopologicalGroup G] (H : Subgroup G) [DiscreteTopology H]
    (s : Set G) (hs : MeasurableSet s) (hm : ∀ x, ∃ h : H, h • x ∈ s) :
    ∃ t ⊆ s, MeasurableSet t ∧ ∀ x, ∃! h : H, h • x ∈ t := by
  have : ProperlyDiscontinuousSMul H G :=
    H.properlyDiscontinuousSMul_of_tendsto_cofinite (by
      rw [← cocompact_eq_cofinite]
      have : IsClosed (H : Set G) := inferInstance
      exact this.isClosedEmbedding_subtypeVal.tendsto_cocompact)
  have : Countable H := countable_of_Lindelof_of_discrete
  exact MixedTate.Rankin.exact_tile H G
    (fun h _ hx => Subtype.ext (mul_right_cancel (hx.trans (one_mul _).symm))) s hs hm

lemma tile_add [AddGroup G] [IsTopologicalAddGroup G] (H : AddSubgroup G) [DiscreteTopology H]
    (s : Set G) (hs : MeasurableSet s) (hm : ∀ x, ∃ h : H, h +ᵥ x ∈ s) :
    ∃ t ⊆ s, MeasurableSet t ∧ ∀ x, ∃! h : H, h +ᵥ x ∈ t := by
  let H' := H.toSubgroup
  have : DiscreteTopology H' := inferInstanceAs (DiscreteTopology H)
  exact @tile (Multiplicative G) _ ‹T2Space G› ‹SecondCountableTopology G›
    ‹LocallyCompactSpace G› (inferInstanceAs (MeasurableSpace G)) ‹BorelSpace G› _ _ H' _ s hs hm
end

section
variable {G E : Type*} [CommGroup G] [MeasurableSpace G] [MeasurableMul G]
  {μ : Measure G} [μ.IsMulLeftInvariant]
  {H : Subgroup G} [Countable H] {s : Set G}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma invert [MeasurableInv G] [μ.IsInvInvariant] (hs : IsFundamentalDomain H s μ)
    (f : G → E) (hf : ∀ (h : H) x, f (h • x) = f x) :
    (IntegrableOn (fun x => f x⁻¹) s μ ↔ IntegrableOn f s μ) ∧
    (∫ x in s, f x⁻¹ ∂μ) = ∫ x in s, f x ∂μ := by
  have m := μ.measurePreserving_inv.restrict_image_emb measurableEmbedding_inv s
  have h : IsFundamentalDomain H (Inv.inv '' s) μ :=
    hs.image_of_equiv (Equiv.inv G)
      μ.measurePreserving_inv.quasiMeasurePreserving (Equiv.inv H) fun h x => by
        change ((h : G)⁻¹ * x)⁻¹ = h.val * x⁻¹
        simp [mul_comm]
  exact ⟨(m.integrable_comp_emb measurableEmbedding_inv).trans (h.integrableOn_iff hs hf),
    (m.integral_comp measurableEmbedding_inv f).trans (h.setIntegral_eq hs hf)⟩

end

end OAI.NumberTheory.Transcendence.Arith.Thesis
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Thesis_Measure
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsPretransitiveAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.SUnits.finite _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Adelic measures and fundamental domains
-/

section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K]

namespace Adele

variable (K)

lemma projective : RProd.Projective (dx K) Place.dx := (exists_dx K).choose_spec.2

instance principal_countable : Countable (principal K) := countable_of_Lindelof_of_discrete

lemma exists_domain :
    ∃ s, IsAddFundamentalDomain (principal K) s (dx K) ∧ dx K s ≠ ⊤ := by
  obtain ⟨S, hc, hS⟩ := compact_reps K
  obtain ⟨s, hs, hm, hu⟩ := Thesis.tile_add (principal K) S hc.measurableSet fun x => by
    obtain ⟨a, ha⟩ := hS x
    exact ⟨-(principalEquiv K a), by
      change -(algebraMap _ _ a) + x ∈ S
      rwa [add_comm, ← sub_eq_add_neg]⟩
  exact ⟨s, .mk' hm.nullMeasurableSet hu, ((measure_mono hs).trans_lt hc.measure_lt_top).ne⟩

lemma compact_quotient : CompactSpace (Adele K ⧸ principal K) := by
  obtain ⟨S, hc, hS⟩ := compact_reps K
  let q := QuotientAddGroup.mk' (principal K)
  have he : q '' S = univ := by
    apply eq_univ_of_forall
    rintro ⟨x⟩
    obtain ⟨a, ha⟩ := hS x
    have hq : q (algebraMap _ _ a) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr ⟨a, rfl⟩
    exact ⟨_, ha, by rw [map_sub, hq, sub_zero]; rfl⟩
  exact ⟨he ▸ hc.image (show Continuous q from QuotientAddGroup.continuous_mk)⟩

end Adele

lemma Place.eventually_dmul_one :
    ∀ᶠ v : Place K in cofinite, v.dmul v.subgroup = 1 :=
  Place.eventually_iff_fin.mpr (.of_forall Place.dmul_units)

namespace Idele

variable (K)

lemma correct_volume : CorrectVolume (dmul K) := by
  unfold dmul
  split
  · next h => exact h.choose_spec.2
  · next h =>
    exact (h (RProd.exists_normalized_haar (A := Place.subgroup)
      (Place.eventually_not_isInf.mono fun v => v.isCompact_subgroup) Place.dmul)).elim

lemma projective : RProd.Projective (dmul K) Place.dmul :=
  RProd.projective_of_haar (A := Place.subgroup) _ _ Place.eventually_dmul_one (correct_volume K)

instance principal_countable : Countable (diag (K := K)).range := countable_of_Lindelof_of_discrete

lemma domain : IsFundamentalDomain (diag (K := K)).range (fund K) (dmul K) := by
  obtain ⟨s, -, hm, hu⟩ := Thesis.tile (diag (K := K)).range univ MeasurableSet.univ
    (fun _ => ⟨1, trivial⟩)
  exact Classical.epsilon_spec (show ∃ t, IsFundamentalDomain (diag (K := K)).range t (dmul K)
    from ⟨s, .mk' hm.nullMeasurableSet hu⟩)

variable {K}

lemma periodize_unfold {f : Idele K → ℂ} (hf : Integrable f (dmul K)) :
    Integrable (periodize f) (classSlice K) ∧
    ((∫ t, periodize f t ∂classSlice K) = ∫ t, f t ∂dmul K) ∧
    (∫ t, ‖periodize f t‖ ∂classSlice K) ≤ ∫ t, ‖f t‖ ∂dmul K := by
  have he : periodize f = fun t => ∑' x, f (principalEquiv K x • t) := by
    funext t
    apply tsum_congr
    intro x
    rw [mul_comm]
    rfl
  rw [he]
  have h := Thesis.unfold_periodize (domain K) (principalEquiv K) hf
  exact ⟨h.1, h.2.1, h.2.2.1⟩

lemma Periodic.smul {E : Type*} {F : Idele K → E} (h : Periodic F)
    (x : (diag (K := K)).range) (t : Idele K) : F (x • t) = F t := by
  obtain ⟨_, x, rfl⟩ := x
  change F (diag x * t) = _
  rw [mul_comm, h]

lemma Periodic.shift {F : Idele K → ℂ} (h : Periodic F) (a : Idele K) :
    (Integrable (fun t => F (a * t)) (classSlice K) ↔ Integrable F (classSlice K)) ∧
    (∫ t, F (a * t) ∂classSlice K) = ∫ t, F t ∂classSlice K :=
  Thesis.shift (domain K) F h.smul a

lemma Periodic.invert {F : Idele K → ℂ} (h : Periodic F) :
    (Integrable (fun t => F t⁻¹) (classSlice K) ↔ Integrable F (classSlice K)) ∧
    (∫ t, F t⁻¹ ∂classSlice K) = ∫ t, F t ∂classSlice K :=
  Thesis.invert (domain K) F h.smul

end Idele

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Thesis_Mero
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Meromorphic identity principle

Convenience API for the complex plane.
* `mero_eq` propagate punctured identity
* `meroNF_ext` if functions in normal form
* `mero_extend` version on codiscrete filter
-/

section
open Filter Set
open scoped Topology

namespace OAI.NumberTheory.Transcendence.Arith.Thesis

variable {f g : ℂ → ℂ} {x : ℂ}

lemma mero_eq_on {U : Set ℂ} (hc : IsPreconnected U) (hf : MeromorphicOn f U)
    (hg : MeromorphicOn g U) (hx : x ∈ U) (h : f =ᶠ[𝓝[≠] x] g)
    {y} (hy : y ∈ U) : f =ᶠ[𝓝[≠] y] g := by
  suffices e : meromorphicOrderAt (f-g) y = ⊤ by
    simpa only [Pi.sub_apply, sub_eq_zero, EventuallyEq] using meromorphicOrderAt_eq_top_iff.mp e
  by_contra n
  exact (hf.sub hg).meromorphicOrderAt_ne_top_of_isPreconnected hc hy hx n
    (meromorphicOrderAt_eq_top_iff.mpr (by simpa only [Pi.sub_apply, sub_eq_zero, EventuallyEq] using h))

lemma mero_eq (hf : MeromorphicOn f univ) (hg : MeromorphicOn g univ)
    (h : f =ᶠ[𝓝[≠] x] g) (y : ℂ) : f =ᶠ[𝓝[≠] y] g :=
  mero_eq_on isPreconnected_univ hf hg (mem_univ _) h (mem_univ _)

lemma mero_eval (hf : MeromorphicNFAt f x) (hg : MeromorphicNFAt g x)
    (h : f =ᶠ[𝓝[≠] x] g) : f x = g x :=
  ((hf.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hg).mp h).eq_of_nhds

lemma meroNF_ext (hf : MeromorphicNFOn f univ) (hg : MeromorphicNFOn g univ)
    (h : f =ᶠ[𝓝[≠] x] g) : f = g := by
  funext y
  exact mero_eval (hf (mem_univ y)) (hg (mem_univ y))
    (mero_eq hf.meromorphicOn hg.meromorphicOn h y)

lemma mero_analytic (hf : MeromorphicNFAt f x) (hg : AnalyticAt ℂ g x)
    (h : f =ᶠ[𝓝[≠] x] g) : AnalyticAt ℂ f x :=
  hf.meromorphicOrderAt_nonneg_iff_analyticAt.mp
    ((meromorphicOrderAt_congr h).symm ▸ hg.meromorphicOrderAt_nonneg)

end OAI.NumberTheory.Transcendence.Arith.Thesis
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Thesis_Functional
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsCyclicAlgEquivSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCompactSpaceSubtypeGQpMemSubgroupLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteDimensionalPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteIndexGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsGaloisPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalInertia _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.SUnits.finite _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onH_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onRel_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.cycChar_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeHom_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixedField_localGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixingSubgroup_localField _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.mem_localInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.norm_completionEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.apply_archConj _root_.OAI.NumberTheory.Transcendence.Arith.archConjK_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_one _root_.OAI.NumberTheory.Transcendence.Arith.coe_archConjK _root_.OAI.NumberTheory.Transcendence.Arith.coe_conjQ _root_.OAI.NumberTheory.Transcendence.Arith.conjQ_mul_self _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.dim_res _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.res_refl _root_.OAI.NumberTheory.Transcendence.Artin.res_res _root_.OAI.NumberTheory.Transcendence.GKEquiv_apply _root_.OAI.NumberTheory.Transcendence.GK_apply_inclAlg _root_.OAI.NumberTheory.Transcendence.GKrel_self _root_.OAI.NumberTheory.Transcendence.GalLift.coe_pull _root_.OAI.NumberTheory.Transcendence.coe_inclAlg _root_.OAI.NumberTheory.Transcendence.coe_restrictRel _root_.OAI.NumberTheory.Transcendence.galRelEquiv_mk _root_.OAI.NumberTheory.Transcendence.inclAlg_restrictRel _root_.OAI.NumberTheory.Transcendence.ker_restrictRel _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith.Thesis

variable {K : Type*} [Field K] [NumberField K]

namespace Tate

open CFT Idele

variable {f g : Idele K → ℂ} {u v : ℂ} (ψ : Hecke K)

lemma Regular.periodic_twist (hf : Regular f) (s) : Periodic (twist f ψ s) := by
  intro t x
  simp [twist, hf.periodic t x]

lemma mc_ne (t : Idele K) : (moduleCharacter t : ℂ) ≠ 0 := by
  exact_mod_cast (moduleCharacter_pos t).ne'

lemma Pair.symm (hp : Pair f g u v) : Pair g f v u := by
  intro t
  rw [hp, inv_inv, map_inv, Complex.ofReal_inv, inv_inv, inv_mul_cancel_left₀ (mc_ne _)]

lemma twist_invert (s) (t) :
    ψ⁻¹.zetaTwist (1-s) t⁻¹ = (moduleCharacter t : ℂ)⁻¹ * ψ.zetaTwist s t := by
  rw [map_inv, Hecke.zetaTwist_apply, Hecke.zetaTwist_apply, Hecke.inv_apply,
    Complex.cpow_sub _ _ (mc_ne _), Complex.cpow_one]
  simp [div_eq_mul_inv]
  ring

lemma Pair.center_twist (hp : Pair f g 0 0) (s) :
    twist f ψ s = fun t => twist g ψ⁻¹ (1-s) t⁻¹ := by
  funext t
  have h := hp t
  simp only [add_zero] at h
  rw [twist, twist, twist_invert, h]
  ring

lemma Pair.center_zeta (hp : Pair f g 0 0) (hg : Regular g) (s) :
    zeta f ψ s = zeta g ψ⁻¹ (1-s) := by
  rw [zeta, hp.center_twist]
  exact (hg.periodic_twist ψ⁻¹ _).invert.2

lemma Pair.center_integrable (hp : Pair f g 0 0) (hf : Regular f) (hg : Regular g) (s) :
    Integrable (twist f ψ s) (classSlice K) := by
  obtain ⟨r, hr⟩ := exists_gt (max 1 |s.re|)
  have hr1 := (le_max_left ..).trans_lt hr
  have ⟨hm, hp'⟩ := abs_lt.mp ((le_max_right ..).trans_lt hr)
  have i₁ : Integrable (twist f ψ r) (classSlice K) := hf.int _ (by simpa)
  have i₂ : Integrable (twist f ψ (-r)) (classSlice K) := by
    rw [hp.center_twist, (hg.periodic_twist ψ⁻¹ _).invert.1]
    exact hg.int _ (by simp <;> linarith)
  refine (i₁.norm.add i₂.norm).mono' ?_ (.of_forall fun t => ?_)
  · have he : twist f ψ s =
        fun t => (twist f ψ r t * ψ.zetaTwist r t⁻¹) * ψ.zetaTwist s t := by
      funext t
      rw [twist, twist, mul_assoc (f t) _ (ψ.zetaTwist r t⁻¹),
        ← map_mul, mul_inv_cancel, map_one, mul_one]
    rw [he]
    exact (i₁.1.mul ((ψ.continuous_zetaTwist _).comp continuous_inv).aestronglyMeasurable).mul
      (ψ.continuous_zetaTwist _).aestronglyMeasurable
  simp only [twist, Pi.add_apply, norm_mul, Hecke.norm_zetaTwist, Complex.neg_re,
    Complex.ofReal_re, ← mul_add]
  have ht := moduleCharacter_pos t
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rcases le_total 1 (moduleCharacter t) with h | h
  · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_le h hp'.le) (by positivity)
  · exact le_add_of_nonneg_of_le (by positivity) (Real.rpow_le_rpow_of_exponent_ge ht h hm.le)

lemma Pair.center_analytic (hp : Pair f g 0 0) (hf : Regular f) (hg : Regular g) (s) :
    AnalyticAt ℂ (zeta f ψ) s := by
  unfold zeta twist
  simp_rw [Hecke.zetaTwist_apply, ← mul_assoc]
  refine analyticAt_power_integral _ continuous_moduleCharacter.measurable moduleCharacter_pos
    (fun t => f t * (ψ t : ℂ)) (fun u => ?_) s
  simp_rw [mul_assoc]
  exact hp.center_integrable ψ hf hg u

lemma Pair.diff (hp : Pair f g u v) (a : Idele K) (k : ℂ) :
    Pair (diff f a k) (diff g a⁻¹ (k / moduleCharacter a)) ((1-k)*u)
      ((1 - k/moduleCharacter a)*v) := by
  intro t
  have ha := hp (a*t)
  rw [map_mul, Complex.ofReal_mul, mul_inv, mul_inv] at ha
  unfold Tate.diff
  rw [div_eq_mul_inv]
  linear_combination hp t - k * ha

lemma twist_diff (f : Idele K → ℂ) (a : Idele K) (k : ℂ) (s) :
    twist (diff f a k) ψ s =
      fun t => twist f ψ s t - (k * ψ.zetaTwist s a⁻¹) * twist f ψ s (a*t) := by
  funext t
  unfold twist diff
  rw [mul_mul_mul_comm k, ← map_mul, inv_mul_cancel_left]
  exact sub_mul ..

lemma Regular.diff (hf : Regular f) (a : Idele K) (k : ℂ) : Regular (diff f a k) where
  periodic t x := by
    unfold Tate.diff
    rw [← mul_assoc, hf.periodic, hf.periodic]
  int φ s hs := by
    rw [twist_diff]
    have hi := hf.int φ hs
    exact hi.sub ((((hf.periodic_twist φ s).shift a).1.mpr hi).const_mul _)

lemma Regular.zeta_diff (hf : Regular f) (a : Idele K) (k : ℂ) {s : ℂ} (hs : 1 < s.re) :
    zeta (Tate.diff f a k) ψ s = (1 - k * ψ.zetaTwist s a⁻¹) * zeta f ψ s := by
  have hp := (hf.periodic_twist ψ s).shift a
  have hi := hf.int ψ hs
  rw [zeta, twist_diff, integral_sub hi ((hp.1.mpr hi).const_mul _), integral_const_mul, hp.2,
    sub_mul, one_mul]
  rfl

lemma Regular.centered (hf : Regular f) (a : Idele K) : Regular (centered f a) :=
  (hf.diff _ _).diff _ _

lemma Pair.centered (hp : Pair f g u v) (a : Idele K) :
    Pair (centered f a) (centered g a⁻¹) 0 0 := by
  have h := (hp.diff a 1).diff a (moduleCharacter a)
  rw [div_self (mc_ne _), sub_self, zero_mul, zero_mul, mul_zero] at h
  convert! h using 1
  all_goals try with_reducible_and_instances rfl
  funext t
  unfold Tate.centered Tate.diff
  rw [map_inv, Complex.ofReal_inv, one_div]
  ring

lemma exists_delta_ne (s : ℂ) (hs : ψ = 1 → s ≠ 0) :
    ∃ a, moduleCharacter a ≠ 1 ∧ delta ψ a s ≠ 0 := by
  by_contra! h
  have hd a (ha : moduleCharacter a ≠ 1) : ψ.zetaTwist s a = 1 := by
    have he := h a ha
    rw [delta, map_inv, sub_eq_zero, eq_comm, inv_eq_one] at he
    exact he
  have hall a : ψ.zetaTwist s a = 1 := by
    by_cases ha : moduleCharacter a = 1
    · obtain ⟨b, hb⟩ := exists_mc_ne K
      have e := hd (a*b) (by simpa [ha])
      simpa [hd b hb] using e
    exact hd a ha
  have eq : (fun x : ℝ => Complex.exp ((x : ℂ)*s)) = fun _ => 1 := by
    funext x
    obtain ⟨a, ha, he⟩ := exists_exp ψ x
    rw [← show Real.log (moduleCharacter a) = x by rw [ha, Real.log_exp]]
    simpa [Hecke.zetaTwist_apply, he, Complex.cpow_def_of_ne_zero (mc_ne a),
      ← Complex.ofReal_log (moduleCharacter_pos _).le] using hall a
  have der := ((hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const s).cexp
  rw [eq] at der
  have : s = 0 := by simpa using der.unique (hasDerivAt_const _ _)
  subst s
  exact hs (Hecke.ext fun a => Subtype.ext (by
    simpa [Hecke.zetaTwist_apply] using hall a)) rfl

lemma delta_ne {a : Idele K} (ha : moduleCharacter a ≠ 1)
    {s : ℂ} (hs : s.re ≠ 0) : delta ψ a s ≠ 0 := by
  intro he
  rw [delta, map_inv, sub_eq_zero, eq_comm, inv_eq_one] at he
  have h := congrArg (fun z => Real.log ‖z‖) he
  rw [Hecke.norm_zetaTwist, Real.log_rpow (moduleCharacter_pos _), norm_one, Real.log_one] at h
  exact mul_ne_zero hs (Real.log_ne_zero_of_pos_of_ne_one (moduleCharacter_pos _) ha) h

lemma denom_ne {a : Idele K} (ha : moduleCharacter a ≠ 1)
    {s : ℂ} (hs : 1 < s.re) : denom ψ a s ≠ 0 :=
  mul_ne_zero (delta_ne ψ ha (by linarith))
    (delta_ne ψ ha (by rw [Complex.sub_re, Complex.one_re]; linarith))

lemma exists_denom_ne (s : ℂ) (hs : ψ = 1 → s ≠ 0 ∧ s ≠ 1) :
    ∃ a, moduleCharacter a ≠ 1 ∧ denom ψ a s ≠ 0 := by
  by_cases h : s.re = 0
  · obtain ⟨a,ha,hsa⟩ := exists_delta_ne ψ s (fun he => (hs he).1)
    exact ⟨a, ha, mul_ne_zero hsa (delta_ne ψ ha (by simp [h]))⟩
  obtain ⟨a,ha,hsa⟩ := exists_delta_ne ψ (s-1) (fun he => sub_ne_zero.mpr (hs he).2)
  exact ⟨a, ha, mul_ne_zero (delta_ne ψ ha h) hsa⟩

lemma delta_analytic (a : Idele K) (s) : AnalyticAt ℂ (delta ψ a) s := by
  unfold delta
  simp_rw [Hecke.zetaTwist_apply, Complex.cpow_def_of_ne_zero (mc_ne _)]
  fun_prop

lemma denom_analytic (a : Idele K) (s) : AnalyticAt ℂ (denom ψ a) s :=
  (delta_analytic ..).mul ((delta_analytic ..).comp (analyticAt_id.sub analyticAt_const))

lemma delta_order {a : Idele K} (ha : moduleCharacter a ≠ 1) :
    meromorphicOrderAt (delta 1 a) 0 = 1 := by
  let z : ℂ := Real.log (moduleCharacter a⁻¹)
  have he : delta 1 a = fun s => 1 - Complex.exp (z*s) := by
    funext s
    simp only [delta, Hecke.zetaTwist_apply, Hecke.one_apply,
      Complex.cpow_def_of_ne_zero (mc_ne _), ← Complex.ofReal_log (moduleCharacter_pos _).le]
    change 1 - (1 : ℂ) * _ = _
    rw [one_mul]
  have hd : deriv (delta 1 a) 0 ≠ 0 := by
    rw [he, ((((hasDerivAt_id' _).const_mul z).cexp).const_sub 1).deriv]
    have h := Real.log_ne_zero_of_pos_of_ne_one (moduleCharacter_pos a⁻¹) (by rwa [map_inv, Ne, inv_eq_one])
    have hz : z ≠ 0 := by unfold z; exact_mod_cast h
    simpa
  rw [(delta_analytic ..).meromorphicOrderAt_eq,
    (delta_analytic ..).analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by simp [he]) hd]
  simp

lemma denom_order {a : Idele K} (ha : moduleCharacter a ≠ 1)
    {s : ℂ} (hs : s = 0 ∨ s = 1) : meromorphicOrderAt (denom 1 a) s = 1 := by
  let D := delta 1 a
  have hr : AnalyticAt ℂ (fun t => t-1) s := by fun_prop
  have hh t : AnalyticAt ℂ D t := delta_analytic ..
  have ho : meromorphicOrderAt D 0 = 1 := delta_order ha
  have hn {t : ℂ} (h : t.re ≠ 0) : meromorphicOrderAt D t = 0 :=
    (hh t).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (delta_ne _ ha h)
  change meromorphicOrderAt (D * (D ∘ (fun t => t-1))) _ = _
  rw [meromorphicOrderAt_mul (hh s).meromorphicAt ((hh _).comp hr).meromorphicAt,
    meromorphicOrderAt_comp_of_deriv_ne_zero hr (by simp)]
  rcases hs with rfl|rfl
  · rw [ho, hn (by simp), add_zero]
  · rw [sub_self, ho, hn (by simp), zero_add]

lemma delta_shift (a : Idele K) (s) :
    delta ψ a (s-1) = 1 - moduleCharacter a * ψ.zetaTwist s a⁻¹ := by
  rw [delta, Hecke.zetaTwist_apply, Hecke.zetaTwist_apply,
    Complex.cpow_sub _ _ (mc_ne _), Complex.cpow_one,
    map_inv moduleCharacter, Complex.ofReal_inv, div_eq_mul_inv, inv_inv]
  ring

lemma denom_dual (a : Idele K) (s) :
    denom ψ⁻¹ a⁻¹ (1-s) = denom ψ a s := by
  rw [denom, denom, delta_shift, delta_shift]
  simp only [delta]
  rw [show ψ⁻¹.zetaTwist (1-s) a⁻¹⁻¹ = _ from twist_invert ψ s a⁻¹, map_inv, Complex.ofReal_inv,
    inv_inv, inv_mul_cancel_left₀ (mc_ne _), mul_comm]

lemma Regular.zeta_centered (hf : Regular f) (a : Idele K) {s : ℂ} (hs : 1 < s.re) :
    zeta (Tate.centered f a) ψ s = denom ψ a s * zeta f ψ s := by
  rw [Tate.centered, (hf.diff ..).zeta_diff _ _ _ hs, hf.zeta_diff _ _ _ hs, one_mul,
    denom, delta_shift, delta, ← mul_assoc, mul_comm (1 - (moduleCharacter a : ℂ) * _)]

lemma completed_nf (f : Idele K → ℂ) (ψ : Hecke K) :
    MeromorphicNFOn (completed f ψ) univ :=
  meromorphicNFOn_toMeromorphicNFOn ..

lemma Regular.raw_eq (hf : Regular f) {a : Idele K} (ha : moduleCharacter a ≠ 1)
    {s : ℂ} (hs : 1 < s.re) :
    raw f ψ a s = zeta f ψ s := by
  rw [raw, Pi.div_apply, hf.zeta_centered ψ a hs, mul_div_cancel_left₀ _ (denom_ne ψ ha hs)]

namespace ZetaPair

lemma symm (h : ZetaPair f g) : ZetaPair g f := by
  obtain ⟨_, _, hp⟩ := h.pair
  exact ⟨h.right, h.left, _, _, hp.symm⟩

lemma center_analytic (h : ZetaPair f g) (a : Idele K) (s) :
    AnalyticAt ℂ (zeta (centered f a) ψ) s := by
  obtain ⟨_, _, hp⟩ := h.pair
  exact (hp.centered a).center_analytic ψ (h.left.centered _) (h.right.centered _) _

lemma raw_mero (h : ZetaPair f g) (a : Idele K) : MeromorphicOn (raw f ψ a) univ :=
  fun _ _ => (h.center_analytic ψ a _).meromorphicAt.div (denom_analytic ..).meromorphicAt

lemma completed_eq_raw (h : ZetaPair f g) {a : Idele K} (ha : moduleCharacter a ≠ 1) (s) :
    completed f ψ =ᶠ[𝓝[≠] s] raw f ψ a := by
  let b := (exists_mc_ne K).choose
  have hb : moduleCharacter b ≠ 1 := (exists_mc_ne K).choose_spec
  refine ((h.raw_mero ψ b).toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ _)).trans
    (mero_eq (x := 2) (h.raw_mero ψ b) (h.raw_mero ψ a) ?_ s)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Complex.continuous_re.continuousAt.eventually
    (lt_mem_nhds (show 1 < (2:ℂ).re by norm_num)))] with t ht
  exact (h.left.raw_eq ψ hb ht).trans (h.left.raw_eq ψ ha ht).symm

lemma completed_eq (h : ZetaPair f g) {s : ℂ} (hs : 1 < s.re) :
    completed f ψ s = zeta f ψ s := by
  obtain ⟨a, ha⟩ := exists_mc_ne K
  have hn : MeromorphicNFAt (raw f ψ a) s :=
    ((h.center_analytic ψ a s).div (denom_analytic ..) (denom_ne ψ ha hs)).meromorphicNFAt
  exact (mero_eval (completed_nf f ψ (mem_univ s)) hn
    (h.completed_eq_raw ψ ha s)).trans (h.left.raw_eq ψ ha hs)

lemma completed_analytic (h : ZetaPair f g) (s : ℂ) (hs : ψ = 1 → s ≠ 0 ∧ s ≠ 1) :
    AnalyticAt ℂ (completed f ψ) s := by
  obtain ⟨a, ha, hn⟩ := exists_denom_ne ψ s hs
  exact mero_analytic (completed_nf f ψ (mem_univ _))
    ((h.center_analytic ψ a s).div (denom_analytic ..) hn) (h.completed_eq_raw ψ ha s)

lemma completed_order (h : ZetaPair f g) {s : ℂ} (hs : s = 0 ∨ s = 1) :
    ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (completed f 1) s := by
  obtain ⟨a, ha⟩ := exists_mc_ne K
  have hc := h.center_analytic 1 a s
  rw [meromorphicOrderAt_congr (h.completed_eq_raw 1 ha s), raw,
    meromorphicOrderAt_div hc.meromorphicAt (denom_analytic ..).meromorphicAt,
    denom_order ha hs, sub_eq_add_neg]
  simpa using add_le_add_left hc.meromorphicOrderAt_nonneg (-1)

lemma completed_fe (h : ZetaPair f g) (s : ℂ) :
    completed f ψ s = completed g ψ⁻¹ (1-s) := by
  let j := fun t : ℂ => 1-t
  have hj : AnalyticAt ℂ j s := analyticAt_const.sub analyticAt_id
  have ht : Tendsto j (𝓝[≠] s) (𝓝[≠] (j s)) :=
    hj.continuousAt.continuousWithinAt.tendsto_nhdsWithin (fun t h => mt (sub_right_inj.mp) h)
  obtain ⟨a, ha⟩ := exists_mc_ne K
  have ha' : moduleCharacter a⁻¹ ≠ 1 := by rwa [map_inv, Ne, inv_eq_one]
  refine mero_eval (completed_nf f ψ (mem_univ _))
    ((completed_nf g ψ⁻¹ (mem_univ _)).comp_analyticAt hj) ?_
  obtain ⟨_, _, hp⟩ := h.pair
  filter_upwards [h.completed_eq_raw ψ ha s,
    ht.eventually (h.symm.completed_eq_raw ψ⁻¹ ha' (j s))] with t h₁ h₂
  rw [h₁, Function.comp_apply, h₂]
  dsimp only [j, raw, Pi.div_apply]
  rw [denom_dual, (hp.centered a).center_zeta ψ (h.right.centered _)]

end ZetaPair
end Tate
end OAI.NumberTheory.Transcendence.Arith.Thesis
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Thesis_FourierSeries
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instSecondCountableTopology _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instSecondCountableTopology _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Absolutely convergent Fourier series on compact quotients

An orthogonal separating family of unitary functions, closed under multiplication
and inverse, is enough. We also formulate the zero evaluation on a compact quotient
with fundamental domain.
-/

section
noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology Pointwise

namespace OAI.NumberTheory.Transcendence.Arith.Thesis

section Series

variable {X Γ : Type*} [TopologicalSpace X] [CompactSpace X]
  [AddCommGroup Γ]

lemma span_dense (χ : Γ → C(X, ℂ))
    (h0 : χ 0 = 1) (hadd : ∀ i j, χ (i+j) = χ i * χ j)
    (hn : ∀ i x, ‖χ i x‖ = 1) (hs : ∀ x y, (∀ i, χ i x = χ i y) → x = y) :
    Dense (Submodule.span ℂ (range χ) : Set C(X, ℂ)) := by
  let M : Submonoid C(X, ℂ) :=
    { carrier := range χ
      one_mem' := ⟨_, h0⟩
      mul_mem' := by rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩; exact ⟨_, hadd i j⟩ }
  have hstar : star (range χ) ⊆ range χ := by
    intro f hf
    obtain ⟨i, hi⟩ := show star f ∈ range χ from hf
    rw [← star_star f, ← hi]
    refine ⟨-i, ContinuousMap.ext fun x => ?_⟩
    rw [ContinuousMap.star_apply, Complex.star_def, ← Complex.inv_eq_conj (hn i x)]
    exact eq_inv_of_mul_eq_one_left (by rw [← ContinuousMap.mul_apply,
      ← hadd, neg_add_cancel, h0, ContinuousMap.one_apply])
  let A := StarAlgebra.adjoin ℂ (range χ)
  have he : A.toSubalgebra.toSubmodule = Submodule.span ℂ (range χ) := by
    rw [StarAlgebra.adjoin_toSubalgebra, union_eq_self_of_subset_right hstar, Algebra.adjoin_eq_span]
    rw [show range χ = M from rfl, Submonoid.closure_eq]
  rw [← he]
  intro f
  change f ∈ A.topologicalClosure
  rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints]
  · trivial
  intro x y hxy
  obtain ⟨i, hi⟩ := not_forall.mp (mt (hs x y) hxy)
  exact ⟨_, ⟨χ i, StarAlgebra.subset_adjoin ℂ (range χ) ⟨_, rfl⟩, rfl⟩, hi⟩

variable [MeasurableSpace X] [BorelSpace X]
open scoped InnerProductSpace

lemma series (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (χ : Γ → C(X, ℂ))
    (h0 : χ 0 = 1) (hadd : ∀ i j, χ (i+j) = χ i * χ j)
    (hn : ∀ i x, ‖χ i x‖ = 1) (hs : ∀ x y, (∀ i, χ i x = χ i y) → x = y)
    (orth : ∀ i, i ≠ 0 → ∫ x, χ i x ∂μ = 0)
    (f : C(X, ℂ)) (c : Γ → ℂ) (hc : Summable c)
    (coeff : ∀ i, ∫ x, f x * χ (-i) x ∂μ = c i) :
    HasSum (fun i => c i • χ i) ((μ.real univ : ℂ) • f) := by
  have : Summable (fun i => c i • χ i) := by
    apply hc.norm.of_norm_bounded
    intro i
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (((χ i).norm_le zero_le_one).mpr
      (fun x => (hn i x).le))
  obtain ⟨g, hg⟩ := this
  let u : C(X, ℂ) →L[ℂ] Lp ℂ 2 μ := ContinuousMap.toLp 2 μ ℂ
  let d := g - (μ.real univ : ℂ) • f
  suffices ⟪u d, u d⟫_ℂ = 0 by
    have hd : d = 0 :=
      ContinuousMap.toLp_injective μ ((inner_self_eq_zero.mp this).trans (map_zero u).symm)
    rw [← sub_eq_zero.mp hd]
    exact hg
  have key : ∀ i, ⟪u (χ i), u d⟫_ℂ = 0 := by
    intro i
    have hi x : starRingEnd ℂ (χ i x) = χ (-i) x := by
      rw [← Complex.inv_eq_conj (hn i x)]
      symm
      exact eq_inv_of_mul_eq_one_left (by
        rw [← ContinuousMap.mul_apply, ← hadd, neg_add_cancel, h0]
        rfl)
    have inner (v) : ⟪u (χ i), u v⟫_ℂ = ∫ x, v x * χ (-i) x ∂μ := by
      simpa only [hi] using ContinuousMap.inner_toLp μ (χ i) v
    have hχ (j) : ⟪u (χ i), u (χ j)⟫_ℂ = ∫ x, χ (j-i) x ∂μ := by
      rw [inner, sub_eq_add_neg, hadd]; rfl
    rw [show d = _ from rfl, map_sub, inner_sub_right, sub_eq_zero, map_smul,
      inner_smul_right, inner f, coeff]
    refine ((hg.mapL u).mapL (innerSL ℂ (u (χ i)))).unique ?_
    simp only [map_smul, innerSL_apply_apply, hχ, smul_eq_mul]
    rw [show (μ.real univ : ℂ) * c i = c i * ∫ x, χ (i-i) x ∂μ by simp [h0, mul_comm]]
    exact hasSum_single i (fun j h => by rw [orth _ (sub_ne_zero.mpr h), mul_zero])
  refine closure_minimal (t := {x | ⟪u x, u d⟫_ℂ = 0}) ?_
    (isClosed_eq (by fun_prop) continuous_const) (span_dense χ h0 hadd hn hs d)
  intro x hx
  change ⟪u x, u d⟫_ℂ = 0
  induction hx using Submodule.span_induction with
  | mem _ hx => obtain ⟨i, rfl⟩ := hx; exact key i
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add, inner_add_left, ha, hb, add_zero]
  | smul _ _ _ ha => rw [map_smul, inner_smul_left, ha, mul_zero]

end Series

section Quotient

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] {H : AddSubgroup G}

private lemma lift_periodic (f : G → ℂ) (hf : Continuous f)
    (h : ∀ (g : H) x, f (g +ᵥ x) = f x) :
    ∃ F : C(G ⧸ H, ℂ), ∀ x : G, F x = f x := by
  let F : G ⧸ H → ℂ := Quotient.lift f (by
    intro a b hab
    rw [← h ⟨-a+b, QuotientAddGroup.eq.mp (Quotient.sound hab)⟩ a]
    change f (-a+b+a) = _
    congr 1; abel)
  exact ⟨⟨F, (QuotientAddGroup.isQuotientMap_mk H).continuous_iff.mpr hf⟩, fun _ => rfl⟩

variable [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G] [Countable H]
  {μ : Measure G} [μ.IsAddHaarMeasure] {s : Set G}

private lemma quotient_pos [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]
    (hs : IsAddFundamentalDomain H s μ) :
    ((μ.restrict s).map (QuotientAddGroup.mk' H)).IsOpenPosMeasure := by
  let q := QuotientAddGroup.mk' H
  have hq : Topology.IsQuotientMap q := QuotientAddGroup.isQuotientMap_mk H
  refine ⟨fun U ho hn => ?_⟩
  have op := ho.preimage hq.continuous
  rw [Measure.map_apply hq.continuous.measurable ho.measurableSet,
    Measure.restrict_apply op.measurableSet]
  intro hz
  apply (op.measure_pos μ (hn.preimage hq.surjective)).ne'
  refine hs.measure_zero_of_invariant _ (fun g => ?_) hz
  ext x
  rw [mem_vadd_set_iff_neg_vadd_mem]
  change q (-g.val + x) ∈ U ↔ q x ∈ U
  rw [map_add, map_neg, show q g.val = 0 from (QuotientAddGroup.eq_zero_iff _).mpr g.property,
    neg_zero, zero_add]

variable [CompactSpace (G ⧸ H)] {Γ : Type*} [AddCommGroup Γ]

lemma quotient_series (hs : IsAddFundamentalDomain H s μ) (hvol : μ s ≠ ⊤)
    (χ : Γ → AddChar G ℂ) (hc : ∀ i, Continuous (χ i))
    (h0 : ∀ x, χ 0 x = 1)
    (hadd : ∀ i j x, χ (i+j) x = χ i x * χ j x)
    (hn : ∀ i x, ‖χ i x‖ = 1)
    (hper : ∀ i (g : H), χ i g = 1)
    (hsep : ∀ x, (∀ i, χ i x = 1) → x ∈ H)
    (hne : ∀ i, i ≠ 0 → ∃ x, χ i x ≠ 1)
    (f : G → ℂ) (hf : Continuous f) (hp : ∀ (g : H) x, f (g +ᵥ x) = f x)
    (c : Γ → ℂ) (hsum : Summable c)
    (coeff : ∀ i, ∫ x in s, f x * χ (-i) x ∂μ = c i) :
    ∑' i, c i = (μ.real s : ℂ) * f 0 := by
  let : MeasurableSpace (G ⧸ H) := borel _
  have : BorelSpace (G ⧸ H) := ⟨rfl⟩
  let q := QuotientAddGroup.mk' H
  have hq : Topology.IsQuotientMap q := QuotientAddGroup.isQuotientMap_mk H
  let ν := (μ.restrict s).map q
  have hv : ν univ = μ s := by
    simp [ν, Measure.map_apply hq.continuous.measurable]
  have : IsFiniteMeasure ν := ⟨hv.trans_lt (lt_top_iff_ne_top.mpr hvol)⟩
  have : ν.IsOpenPosMeasure := quotient_pos hs
  have hi {u : G ⧸ H → ℂ} (hu : Continuous u) :
      ∫ x, u x ∂ν = ∫ x in s, u (x : G ⧸ H) ∂μ :=
    integral_map hq.continuous.measurable.aemeasurable hu.aestronglyMeasurable
  obtain ⟨F, hF⟩ := lift_periodic f hf hp
  have hp' (i) (g : H) (x) : χ i (g +ᵥ x) = χ i x := by
    change χ i (g.val + x) = _
    rw [AddChar.map_add_eq_mul, hper, one_mul]
  choose P hP using fun i => lift_periodic _ (hc i) (hp' i)
  have main : HasSum (fun i => c i • P i) ((ν.real univ : ℂ) • F) := by
    refine series ν P ?_ ?_ ?_ ?_ ?_ F c hsum ?_
    · ext ⟨x⟩; exact (hP 0 x).trans (h0 x)
    · intro i j; ext ⟨x⟩
      change P (i + j) (x : G ⧸ H) = P i (x : G ⧸ H) * P j (x : G ⧸ H)
      rw [hP, hP, hP, hadd]
    · rintro i ⟨x⟩
      exact (congrArg norm (hP i x)).trans (hn i x)
    · rintro ⟨x⟩ ⟨y⟩ hxy
      refine QuotientAddGroup.eq.mpr (hsep _ fun i => ?_)
      have eq := (hP i x).symm.trans ((hxy i).trans (hP i y))
      rw [AddChar.map_add_eq_mul, ← eq, ← AddChar.map_add_eq_mul, neg_add_cancel,
        AddChar.map_zero_eq_one]
    · intro i hi0
      rw [hi (P i).continuous]
      simp_rw [hP]
      obtain ⟨x, hx⟩ := hne i hi0
      have he := (shift_add hs (χ i) (hp' i) x).2
      simp_rw [AddChar.map_add_eq_mul, integral_const_mul] at he
      by_contra h
      exact hx (mul_right_cancel₀ h (he.trans (one_mul _).symm))
    · intro i
      rw [hi (u := fun x => F x * P (-i) x) (F.continuous.mul (P _).continuous)]
      simp_rw [hF, hP]; apply coeff
  have eval := main.mapL (ContinuousMap.evalCLM ℂ ((0 : G) : G ⧸ H))
  change HasSum (fun i => c i * P i ↑(0 : G)) (↑(ν.real univ) * F ↑(0 : G)) at eval
  simpa only [hP, AddChar.map_zero_eq_one, mul_one, hF, Measure.real, hv] using eval.tsum_eq

end Quotient

end OAI.NumberTheory.Transcendence.Arith.Thesis
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Thesis_Growth
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsPretransitiveAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.SUnits.finite _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.norm_coe_component _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.norm_completionEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_ratEquiv _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.ratEquiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.resEmb_apply _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Artin.mem_above
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Adelic growth and summability
-/

section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K]

lemma Thesis.multipliable_of_bound (a : Place K → ℝ) {s : ℝ} (hs : 1 < s)
    (h : ∀ᶠ v : FinPlace K in cofinite, 1 ≤ a (.fin v) ∧
      a (.fin v) ≤ (1 - (v.asIdeal.absNorm : ℝ) ^ (-s))⁻¹) :
    Multipliable a := by
  have ha : Summable (fun v => a (.fin v) - 1) := by
    have hh := FinPlace.summable_absNorm K hs
    refine (hh.mul_left 2).of_norm_bounded_eventually ?_
    filter_upwards [h, hh.tendsto_cofinite_zero.eventually
      (ge_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with v ⟨hv,hv'⟩ hx
    let x := (v.asIdeal.absNorm : ℝ) ^ (-s)
    have hx0 : 0 ≤ x := by unfold x; positivity
    change x ≤ 1/2 at hx
    have hi : (1-x)⁻¹ ≤ 1+2*x := by
      rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
      nlinarith
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hv)]
    exact sub_le_iff_le_add.mpr (hv'.trans (hi.trans (add_comm _ _).le))
  have hm : Multipliable (fun v => a (.fin v)) := by
    simpa only [add_sub_cancel, add_sub_cancel_right] using Real.multipliable_one_add_of_summable ha
  exact (Thesis.hasProd_places a hm.hasProd).multipliable

namespace Adele

open Place

lemma decay_nonneg (x : Adele K) : 0 ≤ x.decay :=
  inv_nonneg.mpr (pow_nonneg x.height_pos.le _)

lemma tensor_invCube (x : Adele K) :
    ∏ᶠ v : Place K, v.invCube (x v) = x.decay := by
  simp_rw [invCube]
  rw [finprod_inv_distrib, ← finprod_pow x.finite_height]
  rfl

lemma integrable_decay : Integrable decay (dx K) := by
  rw [show decay = _ from funext (fun x : Adele K => (tensor_invCube x).symm)]
  refine ((projective K).integral _ integrable_invCube ?_ ?_).1
  · filter_upwards [eventually_not_isInf] with v hv x hx
    exact v.invCube_small _ ((v.mem_subring _).mp hx hv)
  have hm v x := Real.norm_of_nonneg (invCube_nonneg (K := K) v x)
  simp_rw [hm]
  refine Thesis.multipliable_of_bound _ (show (1:ℝ) < 2 by norm_num) ?_
  filter_upwards [eventually_iff_fin.mp eventually_dx_subring] with w hw
  refine ⟨?_, invCube_bound_fin w hw⟩
  let v := Place.fin w
  have hi : (∫ x in (v.subring : Set _), v.invCube x ∂v.dx) =
      ∫ _ in (v.subring : Set _), (1:ℝ) ∂v.dx :=
    setIntegral_congr_fun v.isOpen_subring.measurableSet (fun _ hx => v.invCube_small _ hx)
  rw [setIntegral_const, measureReal_def, hw, ENNReal.toReal_one, one_smul] at hi
  exact hi.ge.trans (setIntegral_le_integral v.integrable_invCube (.of_forall v.invCube_nonneg))

lemma height_neg (x : Adele K) : (-x).height = x.height := by
  simp [height, moduleCharacter_def]

variable (K) in
lemma height_add_bound : ∃ C ≥ 0, ∀ x y : Adele K,
    (x+y).height ≤ C * (x.height * y.height) := by
  let c (v : Place K) := if v.IsInf then (2:ℝ) else 1
  let d (v : Place K) := c v ^ v.deg
  have hc v : 1 ≤ c v := by unfold c; split <;> norm_num
  have hd v : 1 ≤ d v := one_le_pow₀ (hc v)
  have he : Function.HasFiniteMulSupport d := show ∀ᶠ v in cofinite, d v = 1 by
    filter_upwards [eventually_not_isInf] with v hv
    simp [d, c, hv]
  refine ⟨_, finprod_nonneg (fun v => zero_le_one.trans (hd v)), fun x y => ?_⟩
  unfold height
  rw [← finprod_mul_distrib x.finite_height y.finite_height]
  refine le_trans ?_ (finprod_mul_distrib he (x.finite_height.mul y.finite_height)).le
  refine finprod_le_finprod (x+y).finite_height (by intro; positivity)
    (he.mul (x.finite_height.mul y.finite_height)) fun v => max_le ?_ ?_
  · exact one_le_mul_of_one_le_of_one_le (hd v)
      (one_le_mul_of_one_le_of_one_le (le_max_left ..) (le_max_left ..))
  have h : ‖x v + y v‖ ≤ c v * max ‖x v‖ ‖y v‖ := by
    unfold c
    split
    · rw [two_mul]
      exact (norm_add_le ..).trans (add_le_add (le_max_left ..) (le_max_right ..))
    · rename_i hv
      rw [one_mul]
      have := v.isUltrametricDist hv
      exact IsUltrametricDist.norm_add_le_max _ _
  refine (pow_le_pow_left₀ (norm_nonneg _) h v.deg).trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans (hd v))
  rcases max_choice ‖x v‖ ‖y v‖ with h'|h' <;> rw [h']
  · exact (le_max_right ..).trans (le_mul_of_one_le_right (by positivity) (le_max_left ..))
  · exact (le_max_right ..).trans (le_mul_of_one_le_left (by positivity) (le_max_left ..))

variable (K) in
lemma decay_add_bound : ∃ C ≥ 0, ∀ x y : Adele K,
    (x+y).decay ≤ (C * y.height)^3 * x.decay := by
  obtain ⟨C, hC, h⟩ := height_add_bound K
  refine ⟨C, hC, fun x y => ?_⟩
  have hh := h (-y) (x+y)
  rw [show -y+(x+y) = x by abel, height_neg, ← mul_assoc] at hh
  rw [decay, decay, ← div_eq_mul_inv, inv_eq_one_div,
    div_le_div_iff₀ (pow_pos (x+y).height_pos _) (pow_pos x.height_pos _), one_mul,
    ← mul_pow]
  exact pow_le_pow_left₀ x.height_pos.le hh _

variable (K) in
lemma summable_decay :
    Summable (fun x : K => decay (algebraMap K (Adele K) x)) := by
  obtain ⟨s, hs, -⟩ := exists_domain K
  have : NeZero ((dx K).restrict s) := ⟨by
    rw [Ne, Measure.restrict_eq_zero]
    exact hs.measure_ne_zero (NeZero.ne _)⟩
  obtain ⟨y, hy⟩ := (Thesis.unfold_periodize_add hs (principalEquiv K) integrable_decay).2.2.2.exists
  obtain ⟨C, -, h⟩ := decay_add_bound K
  refine .of_nonneg_of_le (fun _ => decay_nonneg _) ?_
    (hy.of_norm.mul_left ((C * (-y).height)^3))
  intro x
  have hh := h (algebraMap K (Adele K) x + y) (-y)
  rw [add_neg_cancel_right] at hh
  exact hh

end Adele
namespace Thesis

variable {f : Tests K}

lemma Test.height_bound (hf : Test f) (n : ℕ) :
    ∃ C ≥ 0, ∀ x : Adele K, x.height^n * ‖tensor f x‖ ≤ C := by
  choose C hc hb using fun v => (hf.each v).decay n
  let D (v : Place K) := if f v = v.basic then 1 else C v
  have hd v : 0 ≤ D v := by unfold D; split; exact zero_le_one; exact (hc v).le
  have he : Function.HasFiniteMulSupport D :=
    show ∀ᶠ v in cofinite, D v = 1 from hf.basic.mono fun v hv => ite_eq_left hv
  refine ⟨_, finprod_nonneg hd, fun x => ?_⟩
  have hn : Function.HasFiniteMulSupport (fun v => ‖f v (x v)‖) := by
    have hh : ∀ᶠ v in cofinite, f v (x v) = 1 := hf.finite x
    exact show ∀ᶠ v in cofinite, ‖f v (x v)‖ = 1 from hh.mono fun _ h => by rw [h, norm_one]
  rw [Adele.height, finprod_pow x.finite_height,
    show ‖tensor f x‖ = _ from map_finprod normHom (hf.finite x)]
  refine (finprod_mul_distrib (x.finite_height.pow n) hn).symm.le.trans ?_
  refine finprod_le_finprod ((x.finite_height.pow n).mul hn)
    (by intro; simp only [Pi.pow_apply] <;> positivity) he (fun v => ?_)
  simp only [Pi.pow_apply, D]
  split
  · next h => rw [h]; apply Place.basic_decay
  exact hb _ _

lemma Test.decay (hf : Test f) :
    ∃ C ≥ 0, ∀ x : Adele K, ‖tensor f x‖ ≤ C * x.decay := by
  obtain ⟨C, hc, h⟩ := hf.height_bound 3
  refine ⟨C, hc, fun x => ?_⟩
  rw [Adele.decay, ← div_eq_mul_inv, le_div_iff₀' (pow_pos x.height_pos _)]
  exact h x

lemma Test.summable (hf : Test f) :
    Summable (fun x : K => tensor f (algebraMap K (Adele K) x)) := by
  obtain ⟨C, -, h⟩ := hf.decay
  exact ((Adele.summable_decay K).mul_left C).of_norm_bounded fun x => h _

lemma Test.period_continuous (hf : Test f) :
    Continuous (fun y : Adele K => ∑' x : K, tensor f (algebraMap K (Adele K) x + y)) := by
  obtain ⟨C, hc, h⟩ := hf.decay
  obtain ⟨D, hd, ha⟩ := Adele.decay_add_bound K
  refine continuous_iff_continuousAt.mpr fun y => ?_
  obtain ⟨M, hm⟩ := exists_gt y.height
  refine (continuousOn_tsum
    (fun x => (hf.continuous.comp (continuous_const.add continuous_id)).continuousOn)
    (((Adele.summable_decay K).mul_left ((D * M)^3)).mul_left C)
    ?_).continuousAt (Adele.continuous_height.continuousAt.preimage_mem_nhds (ge_mem_nhds hm))
  intro x z hz
  refine (h _).trans (mul_le_mul_of_nonneg_left ((ha _ _).trans ?_) hc)
  gcongr
  · exact Adele.decay_nonneg _
  · exact mul_nonneg hd z.height_pos.le
  · exact hz

end Thesis
end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Thesis_Poisson
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.instFactPrimeQ _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsAlgClosedRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsPretransitiveAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.SUnits.finite _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.norm_coe_component _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.norm_completionEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_ratEquiv _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.ratEquiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.resEmb_apply _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Artin.mem_above
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Adelic Poisson summation
-/

section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K]

namespace Thesis

lemma global_fourier {f : Tests K} (hf : Test f) (x : Adele K) :
    Integrable (fun y => tensor f y * Adele.psi (-(x*y))) (Adele.dx K) ∧
    (∫ y, tensor f y * Adele.psi (-(x*y)) ∂Adele.dx K) = tensor (hat f) x := by
  let g : Tests K := fun v y => f v y * v.psi (-(x v * y))
  have he : (fun y => tensor f y * Adele.psi (-(x*y))) = tensor g := by
    funext y
    exact (finprod_mul_distrib (hf.finite y) (Adele.finite_psi (-(x*y)))).symm
  have hi v : Integrable (g v) v.dx := by
    refine (hf.each v).integrable.mono ?_ ?_
    · exact ((hf.each v).continuous.mul (by fun_prop)).aestronglyMeasurable
    · simp [g]
  obtain ⟨h,h',-⟩ := (Adele.projective K).integral_basic g hi (by
    filter_upwards [Place.eventually_dx_subring, hf.basic, x.eventually_mem,
      Place.eventually_not_isInf, Adele.eventually_psi] with v hv hb hx hv' hp
    refine ⟨v.isOpen_subring.measurableSet, hv, ?_⟩
    funext y
    by_cases hy : y ∈ v.subring
    · rw [indicator_of_mem hy]
      unfold g
      rw [hb, v.basic_eq_one _ ((v.mem_subring _).mp hy hv'),
        hp _ (neg_mem (mul_mem hx hy)), one_mul]
    have : ¬ ‖y‖ ≤ 1 := fun h => hy ((v.mem_subring _).mpr fun _ => h)
    simp [g, hb, Place.basic, this, indicator_of_notMem hy])
  rw [he]
  exact ⟨h, h'⟩

lemma psi_nondegenerate (a : K) (ha : a ≠ 0) :
    ∃ x, Adele.psi (algebraMap K (Adele K) a * x) ≠ 1 := by
  by_contra! h
  let v : InfinitePlace K := Classical.ofNonempty
  let w : FinPlace K := (Classical.ofNonempty : PPlace K 2).val
  let x := Adele.single (.inf v) 1
  obtain ⟨z, hz⟩ := Adele.psi_separates x (by
    intro b
    simpa only [← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul] using
      h (algebraMap K (Adele K) a⁻¹ * x * algebraMap K (Adele K) b))
  have hv := congrArg (fun y : Adele K => y (.inf v)) hz
  have hw := congrArg (fun y : Adele K => y (.fin w)) hz
  simp [x, Adele.single_ne] at hw
  simp [x, hw] at hv

lemma traceSum_hat {s : Set (Adele K)}
    (hs : IsAddFundamentalDomain (Adele.principal K) s (Adele.dx K))
    (hvol : Adele.dx K s ≠ ⊤) {f : Tests K} (hf : Test f) :
    traceSum (hat f) = ((Adele.dx K).real s : ℂ) * traceSum f := by
  let D := algebraMap K (Adele K)
  let χ (i : K) : AddChar (Adele K) ℂ :=
    { toFun := fun x => Adele.psi (D i * x)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun x y => by rw [mul_add, AddChar.map_add_eq_mul] }
  let P (y : Adele K) := ∑' x : K, tensor f (D x + y)
  have hp : P 0 = traceSum f := by simp [P, D, traceSum]
  rw [← hp]
  have := Adele.compact_quotient K
  have hχ (i : K) (x : Adele.principal K) : χ i x = 1 := by
    obtain ⟨_, a, rfl⟩ := x
    change Adele.psi (D i * D a) = _
    rw [← map_mul]
    exact Adele.psi_diag _
  refine quotient_series hs hvol χ (fun _ => Adele.continuous_psi.comp
    (continuous_const.mul continuous_id)) ?_ ?_ (fun _ _ => Adele.norm_psi _) hχ ?_
    psi_nondegenerate P hf.period_continuous ?_ _ hf.hat.summable ?_
  · intro x
    change Adele.psi (D 0 * x) = _
    simp
  · intro i j x
    change Adele.psi (D (i+j) * x) = _
    rw [map_add, add_mul, AddChar.map_add_eq_mul]; rfl
  · exact fun x hx => Adele.psi_separates x fun a => by rw [mul_comm]; exact hx a
  · rintro ⟨_, x, rfl⟩ y
    change P (D x + y) = _
    simp_rw [P, ← add_assoc, ← map_add]
    exact (Equiv.addRight x).tsum_eq (fun t => tensor f (D t + y))
  intro i
  let g (y) := tensor f y * χ (-i) y
  have he : g = (fun y => tensor f y * Adele.psi (-(D i * y))) := by
    funext y
    change _ * Adele.psi (D (-i) * y) = _
    rw [map_neg, neg_mul]
  have hi : Integrable g (Adele.dx K) := he.symm ▸ (global_fourier hf (D i)).1
  have eq : (fun y => P y * χ (-i) y) =
      fun y => ∑' x : K, g (Adele.principalEquiv K x +ᵥ y) := by
    funext y
    unfold P
    rw [← tsum_mul_right]
    refine tsum_congr fun x => ?_
    change _ = tensor f (D x + y) * χ (-i) ((Adele.principalEquiv K x).val + y)
    rw [AddChar.map_add_eq_mul, hχ, one_mul]
  rw [eq, (unfold_periodize_add hs (Adele.principalEquiv K) hi).2.1, he]
  exact (global_fourier hf _).2

lemma traceSum_double_hat {f : Tests K} (hf : Test f) :
    traceSum (hat (hat f)) = traceSum f := by
  unfold traceSum
  simp_rw [tensor_hat_hat hf, ← map_neg]
  exact (Equiv.neg K).tsum_eq (fun x => tensor f (algebraMap _ _ x))

lemma poisson {f : Tests K} (hf : Test f) : traceSum f = traceSum (hat f) := by
  obtain ⟨s, hs, hv⟩ := Adele.exists_domain K
  have h2 := traceSum_hat hs hv hf.hat
  rw [traceSum_double_hat hf] at h2
  have r : 1 + ((Adele.dx K).real s : ℂ) ≠ 0 := by
    exact_mod_cast (show 0 < 1 + (Adele.dx K).real s by positivity).ne'
  apply mul_left_cancel₀ r
  rw [add_mul, add_mul, one_mul, one_mul, ← h2, ← traceSum_hat hs hv hf, add_comm]

lemma poisson_theta {f : Tests K} (hf : Test f) (t : Idele K) :
    theta f t = (Idele.moduleCharacter t : ℂ)⁻¹ * theta (hat f) t⁻¹ := by
  change traceSum (dilate f t) = _
  rw [poisson (hf.dilate t)]
  simp_rw [traceSum, tensor_hat_dilate hf, tsum_mul_left, theta]

end Thesis
end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Thesis_Zeta
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.SUnits.finite _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.norm_completionEquiv _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Tate zeta for pure tensors
-/

section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith.Thesis

variable {K : Type*} [Field K] [NumberField K]

open CFT Idele

lemma periodic_thetaStar (f : Tests K) : Periodic (thetaStar f) := by
  intro t x
  unfold thetaStar periodize
  simp_rw [mul_assoc, ← map_mul]
  exact (Equiv.mulLeft x).tsum_eq (fun y => tensor f (toAdele (t * diag y)))

variable {f : Tests K}

lemma Test.thetaStar_add (hf : Test f) (t : Idele K) :
    thetaStar f t + tensor f 0 = theta f t := by
  have hs : Summable (fun x : K => tensor f (toAdele t * algebraMap K (Adele K) x)) :=
    (hf.dilate t).summable
  rw [theta, hs.tsum_eq_add_tsum_ite 0, ← Units.val_injective.tsum_eq,
    map_zero, mul_zero, add_comm]
  · simp [thetaStar, periodize]
  intro x hx
  have hx' : x ≠ 0 := by
    rintro rfl
    exact hx (ite_eq_left rfl)
  exact ⟨Units.mk0 x hx', rfl⟩

lemma Test.thetaStar_pair (hf : Test f) :
    Tate.Pair (thetaStar f) (thetaStar (Thesis.hat f)) (tensor f 0) (tensor (Thesis.hat f) 0) := by
  intro t
  rw [hf.thetaStar_add, hf.hat.thetaStar_add]
  exact poisson_theta hf t

variable (ψ : Hecke K)

lemma Test.unfolded (hf : Test f) {s : ℂ} (hs : 1 < s.re) :
    Integrable (Tate.twist (thetaStar f) ψ s) (classSlice K) ∧
    HasProd (fun v => ψ.localZeta v (f v) s) (Tate.zeta (thetaStar f) ψ s) := by
  let g (v : Place K) (x : v.Completionˣ) := f v x * ψ.localTwist v s x
  have he : Tate.twist (thetaStar f) ψ s = periodize (tensorMul g) := by
    have eq (t) : tensorMul g t = tensor f (toAdele t) * ψ.zetaTwist s t := by
      rw [ψ.prod_localTwist]
      exact finprod_mul_distrib (hf.finite (toAdele t)) (ψ.finite_localTwist ..)
    funext t
    unfold Tate.twist thetaStar periodize
    simp_rw [eq, map_mul (ψ.zetaTwist s), Hecke.zetaTwist_diag, mul_one, tsum_mul_right]
  have hc : ∀ᶠ v : Place K in cofinite, ∀ x ∈ v.subgroup, g v x = 1 := by
    filter_upwards [hf.eventually_one, ψ.eventually_localTwist] with v hv hu x hx
    unfold g
    rw [hu x hx, mul_one]
    exact hv x ((v.mem_subgroup_subring x).mp hx).1
  have hs' := zero_lt_one.trans hs
  have hm : Multipliable (fun v => ∫ x, ‖g v x‖ ∂v.dmul) := by
    apply multipliable_of_bound _ hs
    filter_upwards [Place.eventually_iff_fin.mp hf.basic] with w hw
    simp only [g, hw, ψ.integral_norm_basic w hs']
    have hq : 1 < (w.asIdeal.absNorm : ℝ) := by
      exact_mod_cast HeightOneSpectrum.one_lt_absNorm w
    exact ⟨(one_le_inv_iff₀.mpr ⟨sub_pos.mpr
      (Real.rpow_lt_one_of_one_lt_of_neg hq (neg_lt_zero.mpr hs')),
      sub_le_self _ (by positivity)⟩), le_rfl⟩
  obtain ⟨hi, hp, -⟩ := (projective K).integral g
    (fun v => ψ.localZeta_integrable (hf.each v) hs') hc hm
  obtain ⟨hi', he', -⟩ := periodize_unfold (f := tensorMul g) hi
  rw [Tate.zeta, he, he']
  exact ⟨hi', hp⟩

lemma Test.regular (hf : Test f) : Tate.Regular (thetaStar f) :=
  ⟨periodic_thetaStar _, fun _ _ hs => (hf.unfolded _ hs).1⟩

lemma Test.zetaPair (hf : Test f) : Tate.ZetaPair (thetaStar f) (thetaStar (Thesis.hat f)) :=
  ⟨hf.regular, hf.hat.regular, _, _, hf.thetaStar_pair⟩

lemma Z_nf (f : Tests K) (ψ : Hecke K) : MeromorphicNFOn (Z f ψ) univ :=
  Tate.completed_nf ..

lemma Test.Z_analytic (hf : Test f) (s : ℂ) (hs : ψ = 1 → s ≠ 0 ∧ s ≠ 1) :
    AnalyticAt ℂ (Z f ψ) s :=
  hf.zetaPair.completed_analytic ψ s hs

lemma Test.Z_order (hf : Test f) {s : ℂ} (hs : s = 0 ∨ s = 1) :
    ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (Z f 1) s :=
  hf.zetaPair.completed_order hs

lemma Test.Z_hasProd (hf : Test f) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v => ψ.localZeta v (f v) s) (Z f ψ s) := by
  rw [Z, hf.zetaPair.completed_eq ψ hs]
  exact (hf.unfolded ψ hs).2

lemma Test.Z_fe (hf : Test f) (s : ℂ) :
    Z f ψ s = Z (Thesis.hat f) ψ⁻¹ (1-s) :=
  hf.zetaPair.completed_fe ψ s

end OAI.NumberTheory.Transcendence.Arith.Thesis
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Thesis_Continuation
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsCyclicAlgEquivSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCompactSpaceSubtypeGQpMemSubgroupLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteDimensionalPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteIndexGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsGaloisPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalInertia _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeHom_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Artin.mem_above
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Continuation of Hecke L-functions
-/

section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith.CFT.Hecke

variable {K : Type*} [Field K] [NumberField K]

open Thesis

variable (ψ : Hecke K)

private lemma euler_exists {s : ℂ} (hs : 1 < s.re) :
    ∃ l : ℂ, l ≠ 0 ∧ HasProd (fun w => (ψ.eulerDen w s)⁻¹) l := by
  let f (w : FinPlace K) := -((ψ.euler w : ℂ) * (w.asIdeal.absNorm : ℂ) ^ (-s))
  have hf : Summable (fun w => ‖f w‖) :=
    (FinPlace.summable_absNorm K hs).of_nonneg_of_le (fun _ => norm_nonneg _) (fun w => by
      rw [show ‖f w‖ = _ from norm_neg _]
      apply norm_euler_term_le)
  have hm := multipliable_one_add_of_summable hf
  have hn := tprod_one_add_ne_zero_of_summable (fun w => ψ.den_ne w (by linarith : s.re ≠ 0)) hf
  refine ⟨_, inv_ne_zero hn, ?_⟩
  unfold HasProd
  simp_rw [Finset.prod_inv_distrib]
  exact Tendsto.inv₀ hm.hasProd hn

lemma IsL.canonical {ψ : Hecke K} {S} {f} (hf : ψ.IsL S f) : ψ.L S = f := by
  have he : ∃ g, ψ.IsL S g := ⟨f,hf⟩
  rw [L, dite_eq_left he]
  refine meroNF_ext (x := 2) he.choose_spec.nf hf.nf ?_
  apply eventually_nhdsWithin_of_eventually_nhds
  filter_upwards [Complex.continuous_re.continuousAt.eventually_const_lt
    (show (1:ℝ) < (2:ℂ).re by norm_num)] with s hs
  exact (he.choose_spec.euler s hs).unique (hf.euler s hs)

private lemma isL_empty_and_eq :
    ψ.IsL ∅ (ψ.L ∅) ∧
    ∀ s, ψ.L ∅ =ᶠ[𝓝[≠] s] ψ.invArch * Z ψ.standard ψ := by
  let f := ψ.invArch * Z ψ.standard ψ
  let g := toMeromorphicNFOn f univ
  have hf : MeromorphicOn f univ :=
    fun s hs => (ψ.analyticAt_invArch s).meromorphicAt.mul
      ((Z_nf ..) hs).meromorphicAt
  have hg : MeromorphicNFOn g univ := meromorphicNFOn_toMeromorphicNFOn ..
  have he (s) : g =ᶠ[𝓝[≠] s] f :=
    hf.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ _)
  have hL : ψ.IsL ∅ g := by
    refine ⟨hg,fun s hs => ?_⟩
    have hs' := zero_lt_one.trans hs
    have hf' : MeromorphicNFAt f s := (meromorphicNFAt_mul_iff_right
      (ψ.analyticAt_invArch s) (ψ.invArch_ne hs')).mpr (Z_nf _ ψ (mem_univ s))
    obtain ⟨l,-,hl⟩ := ψ.euler_exists hs
    have e : f s = l := ψ.standard_product hs' hl (ψ.test_standard.Z_hasProd ψ hs)
    rw [mero_eval (hg (mem_univ s)) hf' (he s), e]
    simpa using hl
  rw [hL.canonical]
  exact ⟨hL,he⟩

lemma L_empty_order (s) :
    meromorphicOrderAt (ψ.L ∅) s =
      meromorphicOrderAt ψ.invArch s + meromorphicOrderAt (Z ψ.standard ψ) s :=
  (meromorphicOrderAt_congr (ψ.isL_empty_and_eq.2 s)).trans
    (meromorphicOrderAt_mul (ψ.analyticAt_invArch s).meromorphicAt
      (Z_nf _ ψ (mem_univ s)).meromorphicAt)

lemma L_eq_arch_mul_Z {s} (h : ψ.invArch s ≠ 0) :
    ψ.L ∅ s = ψ.invArch s * Z ψ.standard ψ s :=
  mero_eval (ψ.isL_empty_and_eq.1.nf (mem_univ s))
    ((meromorphicNFAt_mul_iff_right (ψ.analyticAt_invArch s) h).mpr
      (Z_nf _ ψ (mem_univ s))) (ψ.isL_empty_and_eq.2 s)

lemma wtInt_step {k : ℤ} {a : WithTop ℤ} (h : k < a) : ((k + 1 : ℤ) : WithTop ℤ) ≤ a := by
  induction a
  · exact le_top
  · exact WithTop.coe_le_coe.mpr (Int.add_one_le_iff.mpr (WithTop.coe_lt_coe.mp h))

private lemma L_empty_analytic (s : ℂ) (h : ψ = 1 → s ≠ 1) :
    AnalyticAt ℂ (ψ.L ∅) s := by
  apply (ψ.isL_empty_and_eq.1.nf (mem_univ s)).meromorphicOrderAt_nonneg_iff_analyticAt.mp
  rw [L_empty_order]
  have ha := ψ.analyticAt_invArch s
  by_cases he : ψ = 1 ∧ s = 0
  · obtain ⟨rfl,rfl⟩ := he
    have hn := ha.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.not.mpr
      (not_not.mpr invArch_one_zero)
    have hpos := wtInt_step (k := 0) (ha.meromorphicOrderAt_nonneg.lt_of_ne (Ne.symm hn))
    exact le_trans (by norm_num) (add_le_add hpos ((1 : Hecke K).test_standard.Z_order (.inl rfl)))
  exact add_nonneg ha.meromorphicOrderAt_nonneg (ψ.test_standard.Z_analytic ψ s
    (by grind)).meromorphicOrderAt_nonneg

variable (S : Finset (FinPlace K))

private lemma cut_analytic (s) : AnalyticAt ℂ (ψ.cut S) s :=
  Finset.analyticAt_fun_prod _ (fun v _ => ψ.analyticAt_eulerDen v s)

private lemma cut_ne {s : ℂ} (hs : s.re ≠ 0) : ψ.cut S s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun v _ => ψ.den_ne v hs

private lemma isL_cut : ψ.IsL S (ψ.L ∅ * ψ.cut S) where
  nf := by
    intro s hs
    by_cases h : s = 1
    · exact (meromorphicNFAt_mul_iff_left (ψ.cut_analytic S s)
        (ψ.cut_ne S (by simp [h]))).mpr (ψ.isL_empty_and_eq.1.nf hs)
    exact ((ψ.L_empty_analytic s (fun _ => h)).mul (ψ.cut_analytic S s)).meromorphicNFAt
  euler s hs := by
    have hc : HasProd (fun v => if v ∈ S then ψ.eulerDen v s else 1) (ψ.cut S s) := by
      have e : ψ.cut S s = ∏ v ∈ S, if v ∈ S then ψ.eulerDen v s else 1 :=
        Finset.prod_congr rfl (fun v hv => (ite_eq_left hv).symm)
      rw [e]
      exact hasProd_prod_of_ne_finset_one (fun v hv => ite_eq_right hv)
    convert! (ψ.isL_empty_and_eq.1.euler s hs).mul hc using 1
    all_goals try with_reducible_and_instances rfl
    funext v
    simp only [Finset.notMem_empty, ↓reduceIte]
    split
    · exact (inv_mul_cancel₀ (ψ.den_ne v (by linarith))).symm
    · rw [mul_one]

lemma isL_proof : ψ.IsL S (ψ.L S) :=
  (ψ.isL_cut S).canonical.symm ▸ ψ.isL_cut S

lemma L_excise_proof (s : ℂ) :
    ψ.L S s = ψ.L ∅ s * ∏ v ∈ S, ψ.eulerDen v s :=
  congrFun (ψ.isL_cut S).canonical s

lemma L_analytic_proof (s : ℂ) (h : ψ = 1 → s ≠ 1) : AnalyticAt ℂ (ψ.L S) s := by
  rw [(ψ.isL_cut S).canonical]
  exact (ψ.L_empty_analytic s h).mul (ψ.cut_analytic S s)

lemma L_ne_proof (s : ℂ) (hs : 1 < s.re) : ψ.L S s ≠ 0 := by
  obtain ⟨l,hn,hl⟩ := ψ.euler_exists hs
  have he := (ψ.isL_empty_and_eq.1.euler s hs).unique (by simpa using hl)
  rw [L_excise_proof, he]
  exact mul_ne_zero hn (ψ.cut_ne S (by linarith))

lemma L_ord_one_eq_empty :
    meromorphicOrderAt (ψ.L S) 1 = meromorphicOrderAt (ψ.L ∅) 1 := by
  have ha := ψ.cut_analytic S 1
  rw [(ψ.isL_cut S).canonical, meromorphicOrderAt_mul
    ((ψ.isL_proof ∅).nf (mem_univ 1)).meromorphicAt ha.meromorphicAt,
    ha.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (ψ.cut_ne S (by simp)), add_zero]

lemma L_ord_one_lower :
    (if ψ = 1 then ((-1 : ℤ) : WithTop ℤ) else 0) ≤ meromorphicOrderAt (ψ.L S) 1 := by
  split
  · next h =>
    rw [L_ord_one_eq_empty,L_empty_order,h]
    exact le_add_of_nonneg_of_le ((1 : Hecke K).analyticAt_invArch 1).meromorphicOrderAt_nonneg
      ((1 : Hecke K).test_standard.Z_order (.inr rfl))
  · next h => exact (ψ.L_analytic_proof S 1 (by simp [h])).meromorphicOrderAt_nonneg

end OAI.NumberTheory.Transcendence.Arith.CFT.Hecke
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Thesis_Positive
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Landau positivity via a closed exponential cone on the ray

If the restriction of an entire function to (1,∞) belongs to the pointwise closed
cone generated by nonnegative declining exponentials, then its derivatives on this
ray have alternating signs. Indeed even the cone is stable under negative forward
differences, hence under negative derivatives.

Combined with Mathlib's Taylor positivity, this gives an inequality between values at
0 and 2. Compare the variation for Dirichlet series in Mathlib.
-/

section
noncomputable section

open Set Filter
open scoped ComplexOrder Topology

namespace OAI.NumberTheory.Transcendence.Arith.Thesis.Landau

variable {f g : Ray → ℂ}

lemma cone_nonneg (hf : f ∈ cone) (x) : 0 ≤ f x := by
  refine cone_induction (fun f => 0 ≤ f x) (isClosed_le continuous_const (continuous_apply x))
    le_rfl (fun _ _ => add_nonneg) ?_ hf
  intro c q hc hq
  exact mul_nonneg hc (by positivity)

lemma limit {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → Ray → ℂ}
    (ht : ∀ x, Tendsto (fun i => F i x) l (𝓝 (f x))) (hf : ∀ᶠ i in l, F i ∈ ringCone) :
    f ∈ ringCone :=
  cone_closed.mem_of_tendsto (tendsto_pi_nhds.mpr ht) hf

lemma geometric (hf : f ∈ ringCone) (hn : ∀ x, ‖f x‖ < 1) :
    (fun x => (1 - f x)⁻¹) ∈ ringCone := by
  refine limit (F := fun S => ∑ n ∈ S, f ^ n) (l := (atTop : Filter (Finset ℕ))) ?_
    (Eventually.of_forall fun S => ringCone.sum_mem fun n _ => ringCone.pow_mem hf n)
  intro x
  simp only [Finset.sum_apply, Pi.pow_apply]
  exact hasSum_geometric_of_norm_lt_one (hn x)

lemma difference (hf : f ∈ cone) {h : ℝ} (hh : 0 ≤ h) (g : Ray → Ray)
    (hg : ∀ x, (g x:ℝ) = x + h) : (fun x => f x - f (g x)) ∈ cone := by
  refine cone_induction (fun f => (fun x => f x - f (g x)) ∈ cone) ?_ ?_ ?_ ?_ hf
  · exact cone_closed.preimage (f := fun (f : Ray → ℂ) x => f x - f (g x)) (by fun_prop)
  · simpa only [Pi.zero_apply, sub_self] using! cone.zero_mem
  · intro a b ha hb
    convert cone.add_mem ha hb using 1
    all_goals try with_reducible_and_instances rfl
    ext x; simp only [Pi.add_apply] <;> ring
  · intro c q hc hq
    have hn : 0 ≤ c * (1 - (q ^ (-h) : ℝ)) :=
      mul_nonneg hc (sub_nonneg.mpr (by
        exact_mod_cast Real.rpow_le_one_of_one_le_of_nonpos hq (neg_nonpos.mpr hh)))
    convert term_mem hn hq using 1
    all_goals try with_reducible_and_instances rfl
    ext x
    simp only [term, hg, neg_add, Real.rpow_add (by positivity : 0 < q), Complex.ofReal_mul]
    ring

variable {F : ℂ → ℂ}

lemma neg_deriv (hF : (fun x : Ray => F x) ∈ cone) (hd : Differentiable ℂ F) :
    (fun x : Ray => -deriv F x) ∈ cone := by
  refine limit (l := 𝓝[>] (0:ℝ)) (F := fun h x => h⁻¹ • (F x - F ((x:ℝ) + h : ℝ))) ?_ ?_
  · intro x
    simpa only [← smul_neg, neg_sub] using
      (hd x).hasDerivAt.comp_ofReal.tendsto_slope_zero_right.neg
  · filter_upwards [self_mem_nhdsWithin] with h hh
    have hh0 := (show 0 < h from hh).le
    simp only [Complex.real_smul]
    exact cone_mul (cone_const (by positivity))
      (difference hF hh0 (fun x => ⟨x + h, lt_add_of_lt_of_nonneg x.2 hh0⟩) (fun _ => rfl))

lemma alternating (hF : (fun x : Ray => F x) ∈ ringCone) (hd : Differentiable ℂ F) (n : ℕ) :
    (fun x : Ray => (-1)^n * iteratedDeriv n F x) ∈ cone := by
  have ha (n) : Differentiable ℂ (iteratedDeriv n F) := by
    induction n with
    | zero => simpa
    | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv
  induction n with
  | zero => simpa using! hF
  | succ n ih =>
    simpa only [iteratedDeriv_succ, pow_succ', deriv_const_mul_field, neg_mul, one_mul]
      using neg_deriv (F := fun x => (-1)^n * iteratedDeriv n F x) ih ((ha n).const_mul _)

lemma zero_ne (hF : (fun x : Ray => F x) ∈ ringCone) (hd : Differentiable ℂ F) (hn : F 2 ≠ 0) :
    F 0 ≠ 0 := by
  let two : Ray := ⟨2,show (1:ℝ) < 2 by norm_num⟩
  have ha (n) : 0 ≤ (-1)^n * iteratedDeriv n F 2 := by
    simpa [two] using cone_nonneg (alternating hF hd n) two
  have hpos : 0 < F 2 := lt_of_le_of_ne (by simpa using ha 0) (Ne.symm hn)
  exact (hpos.trans_le (hd.apply_le_of_iteratedDeriv_alternating
    (fun n _ => ha n) (show (0:ℂ) ≤ 2 by norm_num))).ne'

end OAI.NumberTheory.Transcendence.Arith.Thesis.Landau
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Thesis_Nonvanishing
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.instFactPrimeQ _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsCyclicAlgEquivSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCompactSpaceSubtypeGQpMemSubgroupLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteDimensionalPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteIndexGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsGaloisPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalInertia _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onH_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onRel_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.cycChar_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeHom_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixedField_localGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixingSubgroup_localField _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.mem_localInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.norm_completionEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.apply_archConj _root_.OAI.NumberTheory.Transcendence.Arith.archConjK_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_one _root_.OAI.NumberTheory.Transcendence.Arith.coe_archConjK _root_.OAI.NumberTheory.Transcendence.Arith.coe_conjQ _root_.OAI.NumberTheory.Transcendence.Arith.conjQ_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.dim_res _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.mem_above _root_.OAI.NumberTheory.Transcendence.Artin.res_refl _root_.OAI.NumberTheory.Transcendence.Artin.res_res _root_.OAI.NumberTheory.Transcendence.GKEquiv_apply _root_.OAI.NumberTheory.Transcendence.GK_apply_inclAlg _root_.OAI.NumberTheory.Transcendence.GKrel_self _root_.OAI.NumberTheory.Transcendence.GalLift.coe_pull _root_.OAI.NumberTheory.Transcendence.coe_inclAlg _root_.OAI.NumberTheory.Transcendence.coe_restrictRel _root_.OAI.NumberTheory.Transcendence.galRelEquiv_mk _root_.OAI.NumberTheory.Transcendence.inclAlg_restrictRel _root_.OAI.NumberTheory.Transcendence.ker_restrictRel _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith.CFT.Hecke

variable {K : Type*} [Field K] [NumberField K]

open Thesis Landau
open scoped ComplexOrder

open Polynomial in
private lemma prod_root {z : ℂ} (hz : 0 < orderOf z) (m : ℕ) (y : ℂ) :
    ∏ i ∈ Finset.range (orderOf z * m), (1 - z ^ i * y) = (1 - y ^ orderOf z) ^ m := by
  have h := congrArg (Polynomial.eval 1) (X_pow_sub_C_eq_prod (α := y) (IsPrimitiveRoot.orderOf z) hz rfl)
  simp only [eval_sub,eval_pow,eval_X,eval_C,eval_prod,one_pow] at h
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.prod_range_add, ih, pow_succ]
    simp_rw [pow_add, pow_mul, pow_orderOf_eq_one, one_pow, one_mul]
    rw [← h]

private lemma cone_prod_roots {z : ℂ} {n : ℕ} (hn : 0 < n) (hz : z ^ n = 1)
    {f : Ray → ℂ} (hf : f ∈ ringCone) (h : ∀ x, ‖f x‖ < 1) :
    (fun x => ∏ i ∈ Finset.range n, (1 - z ^ i * f x)⁻¹) ∈ ringCone := by
  obtain ⟨m,rfl⟩ := orderOf_dvd_of_pow_eq_one hz
  have hd := Nat.pos_of_mul_pos_right hn
  simp_rw [Finset.prod_inv_distrib, prod_root hd, ← inv_pow]
  exact ringCone.pow_mem (Landau.geometric (ringCone.pow_mem hf _) (fun x => by
    rw [Pi.pow_apply, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (h x) hd.ne')) m

variable (ψ : Hecke K) (S : Finset (FinPlace K))

private lemma local_cone {v} (hv : ψ.Unramified v) :
    (fun x : Ray => ∏ i ∈ Finset.range (orderOf ψ), ((ψ ^ i).eulerDen v x)⁻¹) ∈ ringCone := by
  have hz : (ψ.euler v : ℂ) ^ orderOf ψ = 1 := by
    have h := hv.euler_pow (orderOf ψ)
    rw [pow_orderOf_eq_one, euler_one] at h
    exact_mod_cast h.symm
  have hq : 1 < (v.asIdeal.absNorm : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
  simp_rw [eulerDen, hv.euler_pow, IntermediateField.coe_pow]
  refine cone_prod_roots ψ.orderOf_pos hz (f := fun x => _ ^ (-(x:ℂ))) ?_ ?_
  · change _ ∈ cone
    convert term_mem zero_le_one hq.le using 1
    all_goals try with_reducible_and_instances rfl
    funext x
    rw [term, one_mul, Complex.ofReal_cpow (by positivity), Complex.ofReal_neg,
      Complex.ofReal_natCast]
  · intro x
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
      Complex.neg_re, Complex.ofReal_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq (neg_neg_of_pos (zero_lt_one.trans x.2))

private lemma cycle_cone (hS : ∀ v ∉ S, ψ.Unramified v) :
    (fun x : Ray => ψ.cycleL S x) ∈ ringCone := by
  let f (v : FinPlace K) (x : Ray) :=
    ∏ i ∈ Finset.range (orderOf ψ), if v ∈ S then 1 else ((ψ ^ i).eulerDen v x)⁻¹
  refine Landau.limit (l := atTop) (F := fun T => ∏ v ∈ T, f v) ?_ ?_
  · intro x
    simp only [Finset.prod_apply, f, cycleL]
    simp_rw [Finset.prod_comm (t := Finset.range (orderOf ψ))]
    exact tendsto_finsetProd _ (fun i _ =>
      ((ψ ^ i).isL_proof S).euler x (by simpa using (show 1 < (x:ℝ) from x.2)))
  · refine Eventually.of_forall fun T => ringCone.prod_mem fun v _ => ?_
    unfold f
    by_cases hv : v ∈ S
    · simpa only [ite_eq_left hv, Finset.prod_const_one] using! ringCone.one_mem
    · simp only [ite_eq_right hv]
      exact ψ.local_cone (hS v hv)

private lemma cycle_order (hS : ∀ v ∉ S, ψ.Unramified v) (hne : S.Nonempty) :
    (∑ i ∈ Finset.range (orderOf ψ), meromorphicOrderAt ((ψ ^ i).L S) 1) < 0 := by
  have hm (s) : ∀ i ∈ Finset.range (orderOf ψ), MeromorphicAt ((ψ ^ i).L S) s :=
    fun i _ => (((ψ ^ i).isL_proof S).nf (mem_univ s)).meromorphicAt
  rw [← meromorphicOrderAt_prod (hm 1)]
  change meromorphicOrderAt (ψ.cycleL S) 1 < 0
  by_contra! h
  have ha {s} (hs : s ≠ 1) : AnalyticAt ℂ (ψ.cycleL S) s :=
    Finset.analyticAt_prod _ (fun _ _ => L_analytic_proof _ _ _ (fun _ => hs))
  let F := toMeromorphicNFOn (ψ.cycleL S) univ
  have hn : MeromorphicNFOn F univ := meromorphicNFOn_toMeromorphicNFOn ..
  have hg (s) : F =ᶠ[𝓝[≠] s] ψ.cycleL S :=
    MeromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE
      (fun t _ => MeromorphicAt.prod (hm t)) (mem_univ _)
  have he {s} (hs : s ≠ 1) : F s = ψ.cycleL S s :=
    mero_eval (hn (mem_univ s)) (ha hs).meromorphicNFAt (hg s)
  have hd : Differentiable ℂ F := by
    intro s
    apply AnalyticAt.differentiableAt
    apply (hn (mem_univ s)).meromorphicOrderAt_nonneg_iff_analyticAt.mp
    rw [meromorphicOrderAt_congr (hg s)]
    by_cases hs : s = 1
    · rwa [hs]
    exact (ha hs).meromorphicOrderAt_nonneg
  have hc : (fun x : Ray => F x) ∈ ringCone := by
    convert ψ.cycle_cone S hS using 1
    all_goals try with_reducible_and_instances rfl
    funext x
    exact he (by exact_mod_cast (show 1 < (x:ℝ) from x.2).ne')
  have h2 : F 2 ≠ 0 := by
    rw [he (by norm_num), cycleL, Finset.prod_apply]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => L_ne_proof _ _ _ (by norm_num)
  apply Landau.zero_ne hc hd h2
  rw [he zero_ne_one, cycleL, Finset.prod_apply]
  apply Finset.prod_eq_zero (Finset.mem_range.mpr ψ.orderOf_pos)
  rw [pow_zero, L_excise_proof]
  obtain ⟨v,hv⟩ := hne
  exact mul_eq_zero_of_right _ (Finset.prod_eq_zero hv (by simp [eulerDen_zero]))

private lemma cycle_neg :
    (∑ i ∈ Finset.range (orderOf ψ), meromorphicOrderAt ((ψ ^ i).L S) 1) < 0 := by
  obtain ⟨T,hT⟩ := outside_finset ψ.eventually_unramified
  let v := (Classical.arbitrary (PPlace K 2)).val
  have h := ψ.cycle_order (insert v T) (fun w hw => hT w
    (fun hw' => hw (Finset.mem_insert_of_mem hw'))) ⟨v,Finset.mem_insert_self ..⟩
  simp_rw [L_ord_one_eq_empty _ (insert v T)] at h
  simp_rw [L_ord_one_eq_empty _ S]
  exact h

lemma L_order_proof :
    meromorphicOrderAt (ψ.L S) 1 = if ψ = 1 then ((-1 : ℤ) : WithTop ℤ) else 0 := by
  refine (L_ord_one_lower ψ S).eq_of_not_lt' ?_
  have h := ψ.cycle_neg S
  split
  · next he =>
    subst ψ
    simp at h
    intro hn
    exact h.not_ge (by simpa using wtInt_step hn)
  · next he =>
    intro hn
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr ψ.orderOf_pos),pow_zero] at h
    have hm : 1 < orderOf ψ := lt_of_le_of_ne ψ.orderOf_pos (Ne.symm
      (orderOf_eq_one_iff.not.mpr he))
    refine h.not_ge (le_trans ?_ (add_le_add (L_ord_one_lower 1 S)
      (Finset.single_le_sum ?_ (Finset.mem_erase.mpr ⟨one_ne_zero,Finset.mem_range.mpr hm⟩))))
    · rw [ite_eq_left rfl,pow_one]
      exact le_trans (by norm_num) (add_le_add le_rfl (wtInt_step (k := 0) hn))
    · intro i hi
      obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hi
      have hpow := pow_ne_one_of_lt_orderOf hne (Finset.mem_range.mp hmem)
      simpa only [ite_eq_right hpow] using L_ord_one_lower (ψ ^ i) S

end OAI.NumberTheory.Transcendence.Arith.CFT.Hecke
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Thesis_LTheory
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsCyclicAlgEquivSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.instNumberFieldSubtypeComplexMemIntermediateFieldRatTest _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCompactSpaceSubtypeGQpMemSubgroupLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteDimensionalPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteIndexGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsGaloisPadicSubtypeQpbarMemIntermediateFieldLocalField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalInertia _root_.OAI.NumberTheory.Transcendence.Arith.SUnits.finite _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onH_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onRel_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Descent.cycChar_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.heckeHom_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloHat_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cycloMod_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.cyclo_diag _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixedField_localGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixingSubgroup_localField _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.mem_localInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.norm_completionEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.apply_archConj _root_.OAI.NumberTheory.Transcendence.Arith.archConjK_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_one _root_.OAI.NumberTheory.Transcendence.Arith.coe_archConjK _root_.OAI.NumberTheory.Transcendence.Arith.coe_conjQ _root_.OAI.NumberTheory.Transcendence.Arith.conjQ_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.dim_res _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.Artin.mem_above _root_.OAI.NumberTheory.Transcendence.Artin.res_refl _root_.OAI.NumberTheory.Transcendence.Artin.res_res _root_.OAI.NumberTheory.Transcendence.GKEquiv_apply _root_.OAI.NumberTheory.Transcendence.GK_apply_inclAlg _root_.OAI.NumberTheory.Transcendence.GKrel_self _root_.OAI.NumberTheory.Transcendence.GalLift.coe_pull _root_.OAI.NumberTheory.Transcendence.coe_inclAlg _root_.OAI.NumberTheory.Transcendence.coe_restrictRel _root_.OAI.NumberTheory.Transcendence.galRelEquiv_mk _root_.OAI.NumberTheory.Transcendence.inclAlg_restrictRel _root_.OAI.NumberTheory.Transcendence.ker_restrictRel _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Hecke L-functions at nonpositive integers; LTheory
-/

section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K]

namespace CFT.Hecke
open Thesis

variable (ψ : Hecke K) [IsTotallyReal K]

private lemma dual_eq_zero {s : ℂ} (hs : ψ = 1 → s ≠ 0 ∧ s ≠ 1)
    (hz : Z ψ.standard ψ s = 0) : Z ψ⁻¹.standard ψ⁻¹ (1-s) = 0 := by
  obtain ⟨F,ha,h⟩ := ψ.dual_product
  let f := hat ψ⁻¹.standard
  have hf := ψ⁻¹.test_standard.hat
  have hloc : Z f ψ =ᶠ[𝓝[≠] (2:ℂ)] Z ψ.standard ψ * F := by
    apply eventually_nhdsWithin_of_eventually_nhds
    filter_upwards [Complex.continuous_re.continuousAt.eventually_const_lt
      (show 1 < (2:ℂ).re by norm_num)] with z hx
    exact h z _ _ (zero_lt_one.trans hx) (ψ.test_standard.Z_hasProd ψ hx) (hf.Z_hasProd ψ hx)
  have he := mero_eq (Z_nf f ψ).meromorphicOn
    ((Z_nf _ ψ).meromorphicOn.mul (fun z _ => (ha z).meromorphicAt)) hloc s
  have he' := mero_eval (Z_nf f ψ (mem_univ s))
    (((ψ.test_standard.Z_analytic ψ s hs).mul (ha s)).meromorphicNFAt) he
  rw [ψ⁻¹.test_standard.Z_fe, inv_inv, sub_sub_cancel]
  exact he'.trans (by rw [Pi.mul_apply,hz,zero_mul])

private lemma special_ne (n : ℤ) (hn : n ≤ 0)
    (h : ∀ v, ψ.parity v = (-1)^(1-n)) : ψ.L ∅ n ≠ 0 := by
  have ha := ψ.invArch_ne_int n h
  have hs : ψ = 1 → (n:ℂ) ≠ 0 ∧ (n:ℂ) ≠ 1 := by
    rintro rfl
    exact ⟨fun he => ha (by rw [he,invArch_one_zero]),
      by exact_mod_cast (hn.trans_lt zero_lt_one).ne⟩
  rw [L_eq_arch_mul_Z _ ha]
  refine mul_ne_zero ha ?_
  intro hz
  have hd : (ψ⁻¹).L ∅ (1-n) = 0 := by
    have ha' := (ψ⁻¹).invArch_ne (s := 1-n)
      (by simpa using (show (n:ℝ) < 1 by exact_mod_cast hn.trans_lt zero_lt_one))
    rw [L_eq_arch_mul_Z _ ha', ψ.dual_eq_zero hs hz, mul_zero]
  rcases hn.lt_or_eq with hlt | rfl
  · exact L_ne_proof _ _ _ (by simp; exact_mod_cast (show 1 < 1 - n by omega)) hd
  · have he : ψ⁻¹ ≠ 1 := fun he => (hs (by simpa using he)).1 (by simp)
    have hord := L_order_proof (ψ⁻¹) ∅
    rw [ite_eq_right he] at hord
    exact ((isL_proof _ _).nf (mem_univ _)).meromorphicOrderAt_eq_zero_iff.mp hord
      (by simpa using hd)

end CFT.Hecke

theorem Thesis.assemblyStepLTheory : Thesis.LTheory where
  properties ψ := {
    isL := ψ.isL_proof
    excise := ψ.L_excise_proof
    analytic := ψ.L_analytic_proof
    ne := ψ.L_ne_proof
    order := ψ.L_order_proof
    ne_special := ψ.special_ne
    den_ne := fun v _ h => ψ.den_ne v h
  }

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_LFunction_ClassFieldTheory
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Class field theory input

We use the Hecke/Galois character correspondence for subfields of
ℂ, including compatibility at finite primes. We combine the existence
and reciprocity theorems with the bounds on norm indices.
-/

open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.CFT

/-- Reciprocity and existence for Hecke and Galois characters. -/
theorem OAI.NumberTheory.ExtendedRiemannHypothesis.classFieldTheory_q846_oai : CFT.Full := by
  have : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
  have := CycloAux.assemblyStep
  have := Descent.Counts.assemblyStep NormBound.assemblyStep UpperNorm.assemblyStep
  have := Reciprocity.assemblyStep
  have := Existence.assemblyStep WeakExistence.assemblyStep
  exact CFT.Full.assemblyStep
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.classFieldTheory_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.classFieldTheory_q846_oai
