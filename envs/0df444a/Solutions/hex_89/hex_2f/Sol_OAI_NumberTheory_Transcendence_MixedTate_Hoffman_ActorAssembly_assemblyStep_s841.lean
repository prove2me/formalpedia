-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.MixedTate.Hoffman.ActorAssembly.assemblyStep_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T12:35:16.054238+00:00
-- url     : https://prove2.me/submissions/b60b994a-042d-4756-b859-3ee870b2e1ee

import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.Module.Submodule.Invariant
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Action.ConjAct
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.MorphismProperty.Comma
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.CategoryTheory.Presentable.Directed
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.PEquiv
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Set.Finite.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.JordanChevalley
import Mathlib.LinearAlgebra.Matrix.Action
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Unique
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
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
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Descent
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Cardinality
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.TensorProduct.IsBaseChangeRightExact
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Trace.Defs
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FunProp
import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Constructible
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.Irreducible
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.SeparatedMap
import Mathlib.Topology.Separation.Lemmas
import Mathlib.Topology.Subpath
import Mathlib.Topology.UniformSpace.Pi
import Definitions.hex_8d.hex_bb.Def_HoffmanBasis
import Definitions.hex_2d.hex_4f.Def_OAIQ841OZ013

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Galois
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsProbabilityMeasureGQHaarGQ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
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

section Krull

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Criterion for convergence (or continuity) into a Galois group. -/
theorem tendsto_krull_iff {X : Type*} {l : Filter X}
    {f : X → Gal(E/F)} {g : Gal(E/F)} :
    Tendsto f l (𝓝 g) ↔
    ∀ x : E, IsAlgebraic F x → ∀ᶠ i in l, f i x = g x := by
  refine ⟨fun h _ hx => h.eventually (eventually_krull_apply_eq hx g), fun h => ?_⟩
  suffices ht : Tendsto (fun i => g⁻¹ * f i) l (𝓝 1) by
    simpa using ht.const_mul g
  intro s hs
  obtain ⟨L, hL, hs⟩ := (krullTopology_mem_nhds_one_iff F E s).mp hs
  let b := Module.finBasis F L
  have hb : ∀ᶠ i in l, ∀ j, f i (b j) = g (b j) := by
    refine eventually_all.mpr fun j => h _ ?_
    exact (Algebra.IsAlgebraic.isAlgebraic (b j)).algHom L.val
  change ∀ᶠ i in l, g⁻¹ * f i ∈ s
  filter_upwards [hb] with i hi
  apply hs
  refine (L.mem_fixingSubgroup_iff _).mpr fun x hx => ?_
  have hfg : ((f i).toAlgHom.comp L.val).toLinearMap = (g.toAlgHom.comp L.val).toLinearMap :=
    b.ext hi
  have hx' : f i x = g x := DFunLike.congr_fun hfg ⟨x, hx⟩
  change g.symm (f i x) = x
  rw [hx', g.symm_apply_apply]

theorem continuous_krull_iff {X : Type*} [TopologicalSpace X]
    {f : X → Gal(E/F)} :
    Continuous f ↔
    ∀ x : E, IsAlgebraic F x → ∀ i, ∀ᶠ j in 𝓝 i, f j x = f i x := by
  rw [continuous_iff_continuousAt]
  simp only [ContinuousAt, tendsto_krull_iff]
  exact ⟨fun h x hx i => h i x hx, fun h i x hx => h x hx i⟩

end Krull

/-! ### Global groups -/

@[fun_prop]
theorem continuous_galRes : Continuous galRes := by
  refine continuous_krull_iff.mpr fun x hx g => ?_
  filter_upwards [eventually_krull_apply_eq (show IsAlgebraic ℚ (x : ℂ) from hx.algHom qbar.val) g]
    with h hh
  apply Subtype.ext
  rwa [coe_galRes, coe_galRes]

variable (K : IntermediateField ℚ ℂ)

theorem isClosed_GK : IsClosed (GK K : Set GQ) :=
  InfiniteGalois.fixingSubgroup_isClosed (qPart K)

instance compactSpace_GK : CompactSpace (GK K) :=
  isCompact_iff_compactSpace.mp (isClosed_GK K).isCompact

/-! ### Number fields inside `ℂ` -/

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Local_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

theorem residue_eq_iff_norm {x y : integers K} :
    residue (integers K) x = residue (integers K) y ↔ ‖x - y‖ < 1 := by
  rw [← residue_eq_zero_iff_norm, map_sub, sub_eq_zero]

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

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Local_Action
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instCompleteSpaceCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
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

end

variable {p}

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

theorem isClosed_setOf_isGeoFrob (p : ℕ) [Fact p.Prime] (q : ℕ) :
    IsClosed {g : GQp p | IsGeoFrob g q} := by
  refine isClosed_iff_frequently.mpr fun g hg => isGeoFrob_iff_res.mpr fun x => ?_
  obtain ⟨h, hh, he⟩ := (hg.and_eventually (eventually_smul_res g x)).exists
  rw [← he]
  exact isGeoFrob_iff_res.mp hh x

variable (p) in
theorem isClosed_inertia : IsClosed (inertia p : Set (GQp p)) := by
  simpa using isClosed_setOf_isGeoFrob p 1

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

theorem cyclotomicCharacter_eq {K L : Type*} [Field K] [Field L]
    [∀ i, HasEnoughRootsOfUnity K (p ^ i)]
    [∀ i, HasEnoughRootsOfUnity L (p ^ i)]
    (ι : K →+* L) (g : K ≃+* K) (h : L ≃+* L) (H : ∀ x, ι (g x) = h (ι x)) :
    cyclotomicCharacter K p g = cyclotomicCharacter L p h := by
  refine Units.ext (PadicInt.ext_of_toZModPow.mp fun n => ZMod.val_injective _ ?_)
  obtain ⟨x, hx⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K (p ^ n)
  have hy := hx.map_of_injective ι.injective
  apply hy.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  rw [← cyclotomicCharacter.spec _ _ _ hy.pow_eq_one, ← map_pow,
    ← cyclotomicCharacter.spec _ _ _ hx.pow_eq_one, H]

end OAI.NumberTheory.Transcendence.Arith.Local
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Local_Adic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.OverPoint.instIsLocalHomOΩRingHomVal _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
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

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Local_Defs
attribute [-instance] _root_.IntermediateField.instIsAlgClosedSubtypeMemAcl _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsAlgClosedRes _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsProbabilityMeasureGQHaarGQ _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_P _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_T _root_.OAI.NumberTheory.Transcendence.MixedTate.TMatrix.toSys_P _root_.OAI.NumberTheory.Transcendence.Mobile.family_label _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.alpha_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.gal_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_level_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_pow _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_root _root_.OAI.NumberTheory.Transcendence.mem_logSpace _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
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

@[fun_prop]
theorem continuous_resQ : Continuous (resQ ι) := by
  refine continuous_krull_iff.mpr fun x _ g => ?_
  filter_upwards [eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic (ι x)) g] with h hh
  apply ι.injective
  rwa [resQ_apply, resQ_apply]

scoped instance instNonemptyRingHomSubtypeComplexMemIntermediateFieldRatQbarQpbar : Nonempty (qbar →+* Qpbar p) :=
  ⟨(IsAlgClosed.lift (R := ℚ)).toRingHom⟩

/-! ### Global cyclotomic character -/

variable (p)

variable {p}

@[simp]
theorem cycQ_resQ (g : GQp p) : cycQ p (resQ ι g) = cyc p g :=
  cyclotomicCharacter_eq p ι (MulSemiringAction.toRingAut _ _ (resQ ι g))
    (MulSemiringAction.toRingAut _ _ g) (resQ_apply ι g)

end

/-! ### Associated local fields and Galois groups -/

variable (K L : IntermediateField ℚ ℂ) (ι : qbar →+* Qpbar p)

@[fun_prop]
theorem continuous_resK : Continuous (resK K ι) :=
  ((continuous_resQ ι).comp continuous_subtype_val).subtype_mk _

/-! ### Residue cardinality and degree -/

/-! ### Frobenius -/

/-! ### Place relation -/

/-! ### Topological Chebotarev interface -/

end OAI.NumberTheory.Transcendence.Arith.Local
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_ModCyc
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCharPResPadic _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCharPResPadicComplex _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCharPResQpbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCharPResSubtypeMemIntermediateFieldPadic _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsProbabilityMeasureGQHaarGQ _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.cycQ_resQ _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_P _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_T _root_.OAI.NumberTheory.Transcendence.MixedTate.TMatrix.toSys_P _root_.OAI.NumberTheory.Transcendence.Mobile.family_label _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.alpha_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.gal_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_level_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_pow _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_root _root_.OAI.NumberTheory.Transcendence.mem_logSpace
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

theorem injective_tateChar (n : ℕ) [NeZero n] : Function.Injective (tateChar n) := by
  intro x y h
  apply ZMod.injective_stdAddChar
  rw [← coe_tateChar, ← coe_tateChar, h]

theorem tateRoot_pow_div {n m : ℕ} [NeZero n] (h : m ∣ n) :
    tateRoot n ^ (n / m) = tateRoot m := by
  apply Subtype.ext
  change (tateRoot n : ℂ) ^ (n / m) = _
  rw [coe_tateRoot, coe_tateRoot, ← Complex.exp_nat_mul, Nat.cast_div h]
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  congr 1
  field_simp
  exact_mod_cast (ne_zero_of_dvd_ne_zero (NeZero.ne n) h)

theorem tateChar_pow_div {n m : ℕ} [NeZero n] (h : m ∣ n) (a : ZMod n) :
    tateChar n a ^ (n / m) = tateChar m (a.cast : ZMod m) := by
  rw [← ZMod.natCast_zmod_val a, ZMod.cast_natCast h,
    tateChar_natCast, pow_right_comm, tateRoot_pow_div h, tateChar_natCast]

theorem modCyc_apply (n : ℕ) [NeZero n] (σ : GQ) :
    modCyc n σ =
      modularCyclotomicCharacter qbar (isPrimitiveRoot_tateRoot n).card_rootsOfUnity
        σ.toRingEquiv := by
  rw [modCyc, dite_eq_right (NeZero.ne n)]
  rfl

theorem modCyc_spec (σ : GQ) {n : ℕ} [NeZero n] {z : qbar} (hz : z ^ n = 1) :
    σ z = z ^ (modCyc n σ).val.val := by
  rw [modCyc_apply]
  exact modularCyclotomicCharacter.spec qbar
    (isPrimitiveRoot_tateRoot n).card_rootsOfUnity σ.toRingEquiv
    (rootsOfUnity.mkOfPowEq z hz).property

theorem gal_tateChar (σ : GQ) {n : ℕ} (a : ZMod n) :
    σ (tateChar n a) = tateChar n ((modCyc n σ).val * a) := by
  by_cases h : n = 0
  · subst n
    simp [tateChar]
  · have : NeZero n := ⟨h⟩
    rw [modCyc_spec _ (tateChar_pow _), ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
      ZMod.natCast_zmod_val]

theorem gal_tateRoot (σ : GQ) (n : ℕ) :
    σ (tateRoot n) = tateChar n (modCyc n σ).val := by
  simpa using gal_tateChar σ (1 : ZMod n)

theorem cast_modCyc {n m : ℕ} [NeZero n] (h : m ∣ n) (σ : GQ) :
    ((modCyc n σ).val.cast : ZMod m) = (modCyc m σ).val := by
  have : NeZero m := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne n) h⟩
  apply injective_tateChar
  rw [← tateChar_pow_div h, ← gal_tateRoot, ← gal_tateRoot, ← map_pow, tateRoot_pow_div h]

theorem isLocallyConstant_modCyc (n : ℕ) : IsLocallyConstant (modCyc n) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ
  by_cases h : n = 0
  · subst n
    simp [modCyc]
  have : NeZero n := ⟨h⟩
  filter_upwards [eventually_krull_apply_eq
    (Algebra.IsAlgebraic.isAlgebraic (tateRoot n)) σ] with τ hτ
  exact Units.ext (injective_tateChar _ (by rwa [← gal_tateRoot, ← gal_tateRoot]))

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Torsion_ZHat
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCharPResPadic _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCharPResPadicComplex _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCharPResQpbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCharPResSubtypeMemIntermediateFieldPadic _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Profinite integers

We use the product of the p-adic integers, with its product topology.
Here we develop its reduction maps and their inverse-limit property.
Also records our name `QZ` for rational numbers mod 1.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace ZHat
open Function Topology Filter

lemma continuous_proj (p : Nat.Primes) : Continuous (proj p) :=
  continuous_apply p

section Mod
variable (m : ℕ) [NeZero m]

lemma mod_eq_zero (x : ZHat) :
    mod m x = 0 ↔ (m : ZHat) ∣ x := by
  refine ⟨(exists_mod m (NeZero.ne _)).choose_spec _, ?_⟩
  rintro ⟨y, rfl⟩
  simp

lemma mod_eq (x y : ZHat) :
    mod m x = mod m y ↔ (m : ZHat) ∣ x - y := by
  rw [← sub_eq_zero, ← map_sub, mod_eq_zero]

lemma dvd_sub_mod_val (x : ZHat) : (m : ZHat) ∣ x - (mod m x).val := by
  rw [← mod_eq]
  simp

lemma surjective_mod : Surjective (mod m) :=
  ZMod.ringHom_surjective _

lemma eq_mod (f : ZHat →+* ZMod m) : f = mod m := by
  ext x
  simpa [sub_eq_zero] using map_dvd f (dvd_sub_mod_val m x)

@[fun_prop]
lemma continuous_mod : Continuous (mod m) := by
  refine continuous_iff_isClosed.mpr (fun s _ => ?_)
  rw [show mod m ⁻¹' s = ⋃ i ∈ s, {x | mod m x = i} by ext; simp]
  refine s.toFinite.isClosed_biUnion (fun i _ => ?_)
  obtain ⟨y, rfl⟩ := surjective_mod m i
  let f (z : ZHat) := (m : ZHat) * z + y
  rw [show {x | mod m x = mod m y} = Set.range f by
    ext x
    simp only [Set.mem_ofPred_eq, mod_eq, dvd_def, sub_eq_iff_eq_add, Set.mem_range, f]
    exact exists_congr fun _ => eq_comm]
  exact (isCompact_range (by unfold f; fun_prop)).isClosed
end Mod

end ZHat
end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Local_CycBridge
attribute [-instance] _root_.IntermediateField.instIsAlgClosedSubtypeMemAcl _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsAlgClosedRes _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsProbabilityMeasureGQHaarGQ _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compatibility of the finite, adelic and p-adic cyclotomic characters -/

section

namespace OAI.NumberTheory.Transcendence.Arith.Local

lemma cycQ_toZModPow (p : ℕ) [Fact p.Prime] (g : GQ) (n : ℕ) :
    PadicInt.toZModPow n (cycQ p g).val = (modCyc (p^n) g).val := by
  rw [modCyc_apply]
  exact cyclotomicCharacter.toZModPow ..

end OAI.NumberTheory.Transcendence.Arith.Local
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Local_CycloBasis
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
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

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Local_Frob
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instCompleteSpaceCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFiniteTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.OverPoint.instIsLocalHomOΩRingHomVal _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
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

variable (K : IntermediateField ℚ ℂ) (ι : qbar →+* Qpbar p)

/-! ### Frobenius generation -/

variable {K ι}

/-! ### Changing Frobenius at a fixed place -/

variable {ι' : qbar →+* Qpbar p}

/-! ### Base change -/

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

/-! ### Good primes -/

open NumberField

end OAI.NumberTheory.Transcendence.Arith.Local
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Local_Unramified
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.OverPoint.instIsLocalHomOΩRingHomVal _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Local_ModCyc
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsProbabilityMeasureGQHaarGQ _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpaceSubtypeMemSubmonoidPrincipalOfT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instDiscreteTopologyTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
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

@[fun_prop]
theorem continuous_modCyc (n : ℕ) : Continuous (modCyc n) :=
  (isLocallyConstant_modCyc n).continuous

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

instance inertiaCompactSpace : CompactSpace (inertia p) :=
  isCompact_iff_compactSpace.mp (isClosed_inertia p).isCompact

variable (p)

theorem cyc_inertia_surjective (u : ℤ_[p]ˣ) :
    ∃ g ∈ inertia p, cyc p g = u := by
  let i : qbar →+* Qpbar p := Classical.arbitrary _
  let s (n : ℕ) :=
    {g : inertia p | (modCyc (p ^ n) (resQ i g)).val = PadicInt.toZModPow n u.val}
  have hc (n : ℕ) : IsClosed (s n) :=
    isClosed_eq (Units.continuous_val.comp
      ((continuous_modCyc _).comp ((continuous_resQ i).comp continuous_subtype_val))) continuous_const
  have hd (n : ℕ) : s (n + 1) ⊆ s n := by
    intro g hg
    simp only [s, Set.mem_ofPred] at hg ⊢
    rw [← cast_modCyc (pow_dvd_pow p (Nat.le_succ n)), hg,
      PadicInt.cast_toZModPow _ _ (Nat.le_succ n)]
  have hne (n : ℕ) : (s n).Nonempty := by
    obtain ⟨g, hg, he⟩ := modCyc_inertia_surjective i n
      (Units.map (PadicInt.toZModPow n).toMonoidHom u)
    exact ⟨⟨g, hg⟩, congrArg Units.val he⟩
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    s hd hne (hc 0).isCompact hc
  refine ⟨g, g.prop, Units.ext (PadicInt.ext_of_toZModPow.mp fun n => ?_)⟩
  rw [← cycQ_resQ i, cycQ_toZModPow]
  exact Set.mem_iInter.mp hg n

theorem cyc_surjective : Function.Surjective (cyc p) := by
  intro u
  obtain ⟨g, _, h⟩ := cyc_inertia_surjective p u
  exact ⟨g, h⟩

theorem cycQ_surjective : Function.Surjective (cycQ p) := by
  intro u
  obtain ⟨g, rfl⟩ := cyc_surjective p u
  exact ⟨_, cycQ_resQ (Classical.arbitrary _) g⟩

/-! ### Evaluation away from p -/

/-! ### Kernels -/

end OAI.NumberTheory.Transcendence.Arith.Local
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Local_StdEmb
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A complex embedding of the p-adics

To fix matrices over a universal domain, we use a common (arbitrary) complex embedding
of the p-adics. Chosen with enough transcendence degree left over for extending.

No compatibility between different primes is assumed.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Local

open Cardinal

variable (p : ℕ) [Fact p.Prime]

section

theorem stdEmbInt_injective : Function.Injective (stdEmbInt p) :=
  (stdEmb p).injective.comp Subtype.val_injective

end

end OAI.NumberTheory.Transcendence.Arith.Local
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Algebra
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFiniteTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Regular forms on affine curves, and their classes

* Calculus of regular differentials `omegaMap` etc for maps of curves
* Pullback of classes `HdR.map` and change of field `HdR.isBaseChange`
* Stability of `SmoothCurve` under étale extensions and base change
-/

section
noncomputable section

open KaehlerDifferential TensorProduct

namespace OAI.NumberTheory.Transcendence.Curves

variable {k A B C : Type*} [Field k]
variable [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]

section Pushout

variable (k K A B : Type*) [Field k] [Field K] [CommRing A] [CommRing B]
  [Algebra k K] [Algebra k A] [Algebra k B] [Algebra K B] [Algebra A B]
  [IsScalarTower k K B] [IsScalarTower k A B]

attribute [local instance] SMulCommClass.of_commMonoid

lemma SmoothCurve.of_isPushout [Algebra.IsPushout k K A B] [SmoothCurve k A] :
    SmoothCurve K B := by
  let := Algebra.Smooth.of_equiv (Algebra.IsPushout.equiv k K A B)
  constructor
  funext x
  rw [Module.rankAtStalk_eq_of_equiv (tensorKaehlerEquiv k K A B).symm,
    Module.rankAtStalk_baseChange x, SmoothCurve.rankAtStalk]
  rfl

end Pushout

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
instance instSmoothCurveTensorProduct (K : Type*) [Field K] [Algebra k K] [SmoothCurve k A] :
    SmoothCurve K (K ⊗[k] A) :=
  SmoothCurve.of_isPushout k K A _

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Integrals_OneForm
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.instCoeFunForall _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.instIsAnalyticCurveComplex _root_.OAI.NumberTheory.Transcendence.Curves.instIsAnalyticCurveElemComplexPoleDomainOfFinite _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Holomorphic 1-forms on curves

We evaluate 1-forms on germs of holomorphic maps from ℂ. On a curve, evaluation
in a chart determines this data by the chain rule.

We also define the map from algebraic to holomorphic 1-forms.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open OneForm Analytic KaehlerDifferential

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] (ι : k →+* ℂ)

/-- Compatibility with any map of affine schemes over a map on base rings,
and in particular with base extension. -/
theorem oneForm_map {L B : Type*} [CommRing L] [CommRing B]
    [Algebra L B] [Algebra A B] [Algebra k L] [Algebra k B]
    [IsScalarTower k A B] [IsScalarTower k L B] [SMulCommClass L A B]
    (κ : L →+* ℂ)
    (f : Sol κ B → Sol ι A) (hf : ∀ x, HolAt f x)
    (hf' : ∀ x a, f x a = x (algebraMap A B a)) (ω : Ω[A⁄k]) :
    oneForm κ (KaehlerDifferential.map k L A B ω) = pull f hf (oneForm ι ω) := by
  ext p z hp
  rw [pull_eval _ _ _ hp]
  induction ω using differential_induction with
  | d a =>
    rw [map_D, oneForm_eval_D _ hp, oneForm_eval_D _ ((hf _).comp hp)]
    simp only [Function.comp_apply, hf']
  | add _ _ h₁ h₂ => simp only [map_add, add_eval, h₁, h₂]
  | smul a ω h =>
    rw [map_smul, ← IsScalarTower.algebraMap_smul B a, oneForm_eval_smul, oneForm_eval_smul, h]
    simp only [Function.comp_apply, hf']

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Integrals_PathDeriv
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Differentiating functions on path classes

Analytic continuation naturally lives on path classes (the universal cover).
Instead of topologizing a universal cover we use predicates about functions
on path classes directly.
-/

section
noncomputable section

open Set Topology Filter

namespace OAI.NumberTheory.Transcendence.Curves

open Analytic

variable {C D : Type*} [TopologicalSpace C] [TopologicalSpace D]
  {x y z : C}

variable {A B : Type*} {F : PathFn x A} {g : C → A} {γ : πpath x y}

namespace Continues

theorem comp (h : Continues F γ g) (f : A → B) :
    Continues (fun _ δ => f (F δ)) γ (fun x => f (g x)) := by
  obtain ⟨U, hU, h⟩ := h
  exact ⟨U, hU, fun _ p hp => congrArg f (h p hp)⟩

end Continues

open unitInterval

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_ComparisonSpec
attribute [-instance] _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.OAI.NumberTheory.Transcendence.Analytic.instAlgebraComplexHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instCommRingHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instHolRingHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instIsLocalRingHolOs _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.instIsAnalyticCurveElemComplexPoleDomainOfFinite _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Words of regular forms; first comparison

Defines `regularWord` for an ordered list of regular forms and a homotopy
class of paths between two complex points, first listed form integrated last.
Provides length-one, multilinearity, and functoriality APIs.

`Perfect` specifies first comparison (de Rham's theorem for affine curves):
over any subfield of the complex numbers, integration identifies complexified
differentials modulo exact with all additive characters on the fundamental group,
assuming analytically connected.
-/

section
noncomputable section

open KaehlerDifferential TensorProduct

namespace OAI.NumberTheory.Transcendence.Curves

open Analytic

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {ι : k →+* ℂ} {x y : Sol ι A}

namespace regularWord
variable [IsAnalyticCurve (Sol ι A)]

section

variable {K B : Type} [Field K] [CommRing B] [Algebra k K]
  [Algebra k B] [Algebra K B] [IsScalarTower k K B]
  {σ : K →+* ℂ} [IsAnalyticCurve (Sol σ B)] {y z : Sol σ B}

/-- Compatibility with maps, allowing also a change of base. -/
lemma mapTo (γ : πpath y z) (f : A →ₐ[k] B) (g : C(Sol σ B, Sol ι A))
    (h : ∀ p a, g p a = p (f a)) (w : List Ω[A⁄k]) :
    regularWord (γ.map g) w = regularWord γ (w.map (omegaMapTo K f)) := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq (fun a => (f.commutes a).symm)
  have : SMulCommClass K A B := .of_commMonoid ..
  have hg (p) : HolAt g p := by
    refine Sol.regAt_iff.mpr (.of_forall fun q a => ?_)
    simp_rw [h]
    exact Sol.regAt_apply ..
  rw [regularWord, regularWord, iteratedIntegral_map γ g hg,
    List.map_map, List.map_map]
  congr 2
  funext v
  exact (oneForm_map ι σ g hg h v).symm
end

end regularWord

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Integrals_Shuffle
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Word shuffles

Two words shuffle to a list of words (retaining multiplicities). A functional
respects shuffles if its value on these lists, extended by summation, is the
product of its values. Used for iterated integrals and multiple zeta values.
-/

section

namespace OAI.NumberTheory.Transcendence.Curves

variable {α β M N R : Type*}

variable {u v w : List α}

theorem length_of_mem_shuffles (h : w ∈ shuffles u v) :
    w.length = u.length + v.length := by
  rw [(perm_of_mem_shuffles h).length_eq, List.length_append]

/-! ## Shuffle sums -/

end OAI.NumberTheory.Transcendence.Curves
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Paths_TWordsCore
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpaceSubtypeMemSubmonoidPrincipalOfT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompleteSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousAdd _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousConstSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousNeg _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instDiscreteTopologyTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFiniteTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalAddGroup _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalRing _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalSemiring _root_.OAI.NumberTheory.Transcendence.Curves.Series.instT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTotallyDisconnectedSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instUniformSpace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Noncommutative series and truncated word algebras

Coordinates are indexed by words (lists) in an alphabet `α`. Multiplication uses
concatenation. There is a single type for both possibly infinite series `Words` and
series `TWords` truncated **after** length `n`; we package the cutoff as `b : Bound`.
No finiteness hypothesis on the alphabet here.

Scalar actions on coefficients lift to series. As with Pi types, avoid creating a
diamond on self-smul; e.g., don't install a scalar action of series on coefficients.

Function coercion takes coefficients, extended by zero on overly long words.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

variable {α R S T : Type*} {b c : Bound} {m n : ℕ}

namespace Series

variable {l : List α}

/-! ## Additive structure -/

/-! ## Splittings of words -/

/-! ## Multiplication -/

/-! ## Mapping coefficients -/

section
variable [Semiring R] [Semiring S] [Semiring T]

theorem map_injective {φ : R →+* S} (h : Function.Injective φ) :
    Function.Injective (map φ : Series R α b → _) := by
  intro f g he
  ext l
  apply h
  rw [← map_apply, ← map_apply, he]

end

/-! ## Truncation -/

end Series

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Paths_TWordsBasis
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpaceSubtypeMemSubmonoidPrincipalOfT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompleteSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousAdd _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousConstSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousNeg _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instDiscreteTopologyTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalAddGroup _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalRing _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalSemiring _root_.OAI.NumberTheory.Transcendence.Curves.Series.instT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTotallyDisconnectedSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instUniformSpace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_empty _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_letter _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_changeBasis _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_lift _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_liftLoop _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proPush _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_push _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiSeries_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_refPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_changeBasis _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_self _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_proLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.comparison_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_X _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_transportGL _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPull_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_id _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.pull_app _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_X _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_mul _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_pow _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_magnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_magnusImage_inv _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_mapImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.eval_expPoly _root_.OAI.NumberTheory.Transcendence.Curves.Series.exp_apply_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.exp_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.inverse_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_cons_cons _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_nil _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_pi_single _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.magnus_mem _root_.OAI.NumberTheory.Transcendence.Curves.Series.magnus_of _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_labelGL _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.pos_of_aug_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.pos_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_id _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.aug_hol _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.hol_ordinary _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_coeff _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_residue _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_scaled _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.gauge_center _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.holonomySeries_app _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_refl _root_.OAI.NumberTheory.Transcendence.Curves.pathMatrix_deg _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.High.zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.aug_Δ _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_bracket _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_delta _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.scale_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_c _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.aug_send _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_replicate _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_twice _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.circ_zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_id _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.send_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.x_letter _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.merged_word
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Word basis, universal property, filtration and substitution

For finite alphabets, `Series.eval` is the universal property of the finite
truncations. In the infinite length case, homomorphisms taking letters
to the augmentation ideal are automatically filtration-continuous
(since we only have finitely many letters). We deduce an extensionality
lemma and construct substitution.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

variable {α β γ R S T : Type*} {b c d : Bound} {l : List α} {m n : ℕ}

namespace Series

theorem apply_of_length_gt [Zero R] (f : TWords R α n) (hl : n < l.length) :
    f l = 0 := apply_long _ (by simpa using hl)

/-! ## Filtration by word length -/

namespace OrderGE

variable {f g : Series R α b}

theorem sum [AddCommMonoid R] {ι : Type*} {s : Finset ι} {f : ι → Series R α b}
    (h : ∀ i ∈ s, (f i).OrderGE n) : (∑ i ∈ s, f i).OrderGE n := by
  intro l hl
  rw [sum_apply]
  exact Finset.sum_eq_zero fun i hi => h i hi _ hl

variable [Semiring R]

theorem mul_left (hg : g.OrderGE n) (f : Series R α b) :
    (f*g).OrderGE n := by simpa using (orderGE_zero f).mul hg

end OrderGE

/-! ## Splitting off a first letter -/

section
variable [CommSemiring R]

theorem OrderGE.tail {f : Series R α b} (hf : f.OrderGE (n+1)) (a : α) :
    (tail a f).OrderGE n := fun l hl => by rw [tail_apply, hf _ (by simpa)]

end

/-! ## Automatic continuity and extensionality -/

section
variable [CommSemiring R] [CommSemiring S] [Finite α]

theorem OrderGE.hom (φ : Series R α b →+* Series S β c)
    (hx : ∀ i, aug (φ (X i)) = 0)
    {f : Series R α b} (hf : f.OrderGE n) : (φ f).OrderGE n := by
  let := Fintype.ofFinite α
  induction n generalizing f with
  | zero => exact orderGE_zero _
  | succ n ih =>
    have hz : aug f = 0 := hf [] (by simp)
    rw [← split_tail f, hz, const_zero, zero_add, map_sum]
    refine OrderGE.sum fun i _ => ?_
    rw [map_mul, Nat.add_comm]
    exact (orderGE_one.mpr (hx i)).mul (ih (hf.tail i))

variable [Algebra R S]

theorem OrderGE.alg (φ : Series R α b →ₐ[R] Series S β c)
    (hx : ∀ i, aug (φ (X i)) = 0)
    {f : Series R α b} (hf : f.OrderGE n) : (φ f).OrderGE n := hf.hom φ.toRingHom hx

end

/-! ## Substitution -/

section
variable [CommSemiring R] [Finite α]
variable (x : α → Series R β b) (hx : ∀ i, aug (x i) = 0)
include hx

theorem OrderGE.subst {f : Series R α b} (hf : f.OrderGE n) :
    (subst x hx f).OrderGE n := hf.alg _ (by simp [hx])

theorem map_subst [CommSemiring S] (φ : R →+* S) (f : Series R α b) :
    map φ (subst x hx f) =
      subst (fun i => map φ (x i)) (by simp [hx]) (map φ f) := by
  let y := fun i => map φ (x i)
  have hy : ∀ i, aug (y i) = 0 := by simp [y, hx]
  suffices h : (map φ).comp (subst x hx).toRingHom =
      (subst y hy).toRingHom.comp (map φ) from DFunLike.congr_fun h f
  apply ring_ext_aug
  · simp
  · simp [y]
  · simp [hx]

end

/-! ## Units -/

end Series

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Paths_PathBasis
attribute [-instance] _root_.AlgebraicGeometry.Scheme.instCategoryEtChart _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpaceSubtypeMemSubmonoidPrincipalOfT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompleteSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousAdd _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousConstSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousNeg _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instDiscreteTopologyTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalAddGroup _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalRing _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalSemiring _root_.OAI.NumberTheory.Transcendence.Curves.Series.instT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTotallyDisconnectedSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instUniformSpace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Covering.act _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_empty _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_letter _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.Carrier.rebase_loop _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.mem_words_zero _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.rebase_refl _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.add_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.eval_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.mk_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.pull_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.refl _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.smul_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.sub_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.trans _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_ofSheaf _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.ofLoops_loop _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.proAct_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proPush _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_proLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.comparison_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_symm_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_wordPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_transportGL _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPull_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.wordPath_nil _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.Extendable.extension_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.loop_of_loop _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.map_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_cast _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_symm _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_trans _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.route_self _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_X _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_mul _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_pow _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_magnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_magnusImage_inv _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_mapImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.eval_expPoly _root_.OAI.NumberTheory.Transcendence.Curves.Series.exp_apply_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.exp_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.inverse_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_cons_cons _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_nil _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_pi_single _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.magnus_mem _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_labelGL _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.pos_of_aug_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.pos_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_id _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.aug_hol _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.hol_ordinary _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_coeff _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_residue _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_scaled _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.gauge_center _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.holonomySeries_app _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_refl _root_.OAI.NumberTheory.Transcendence.Curves.iteratedIntegral_cast _root_.OAI.NumberTheory.Transcendence.Curves.iteratedIntegral_nil _root_.OAI.NumberTheory.Transcendence.Curves.pathMatrix_deg _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.High.zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.aug_Δ _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_bracket _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_delta _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.scale_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_c _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.aug_send _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_replicate _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_twice _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.circ_zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_id _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.send_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.x_letter _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.merged_word
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Free bases for path torsors; Betti paths

`PathBasis C α` gives a concrete multiplicative trivialization of all
path homotopy classes on `C` by a free group. It amounts to picking free
generators at one basepoint, plus paths to all other points (the space
is typically nonempty).

Given a basis we model all truncated Betti path torsors (linearized
path classes modulo the (n+1)-st power of the augmentation ideal) by
a **single** module `TWords R α n`, with path classes mapping in via
the Magnus expansion. We give some universal properties in this file.
Always multiply in **reverse chronological** order.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves

open Path.Homotopic.Quotient Series

variable {C D α β R S : Type*} [TopologicalSpace C] [TopologicalSpace D]
variable {a x y z : C} {n : ℕ}

namespace PathBasis

variable (b : PathBasis C α)

theorem loops_apply (p : FundamentalGroup C x) :
    b.loops x p = b.equiv p := rfl

section
variable (path : ∀ x : C, πpath a x) (e : FundamentalGroup C a ≃* FreeGroup α)

theorem ofFundamentalGroup_equiv (p : πpath x y) :
    (ofFundamentalGroup path e).equiv p =
      e ((path x).trans (p.trans (path y).symm)) := rfl

theorem ofFundamentalGroup_refPath (x y : C) :
    (ofFundamentalGroup path e).refPath x y = (path x).symm.trans (path y) := by
  apply (ofFundamentalGroup path e).equiv.injective
  rw [equiv_refPath, ofFundamentalGroup_equiv]
  simp
  exact (map_one e).symm

theorem ofFundamentalGroup_loops (h : path a = refl a) :
    (ofFundamentalGroup path e).loops a = e := by
  ext p
  rw [loops_apply, ofFundamentalGroup_equiv, h]
  simp

theorem ofFundamentalGroup_gen (h : path a = refl a) (i : α) :
    (ofFundamentalGroup path e).gen a i = e.symm (FreeGroup.of i) :=
  congrArg (fun f => MulEquiv.symm f (FreeGroup.of i)) (ofFundamentalGroup_loops path e h)

end

end PathBasis

/-! ## Multiplicative series indexed by paths -/

/-! ## Magnus expansion and Betti paths -/

namespace PathBasis

variable (b : PathBasis C α)

variable [CommRing R]

variable [Finite α]

/-! ## Universal property for representations in series -/

section
variable (s : PathSeries C R β n)

theorem lift_self (x : C) :
    b.lift s x x = (b.liftLoop s x).toLinearMap :=
  LinearMap.ext fun _ => by simp [lift_apply]

theorem orderGE_lift (x y : C) {f : TWords R α n} {m : ℕ}
    (hf : f.OrderGE m) : (b.lift s x y f).OrderGE m := by
  rw [lift_apply, liftLoop]
  exact (hf.subst _ _).mul_left _

end

/-! ## Functoriality -/

section
variable (b' : PathBasis D β) (f : C(C,D))

theorem map_push [CommRing S] (φ : R →+* S) (x y : C) (v : TWords R α n) :
    Series.map φ (b.push R n b' f x y v) = b.push S n b' f x y (Series.map φ v) := by
  apply map_lift
  simp

end

/-! ## Change of coordinates -/

variable [Finite β]

section
variable (b' : PathBasis C β)
variable {γ : Type*} [Finite γ]

@[simp] theorem orderGE_changeBasis (x y : C) (v : TWords R α n) (m : ℕ) :
    (b.changeBasis R n b' x y v).OrderGE m ↔ v.OrderGE m := by
  refine ⟨fun h => ?_, b.orderGE_lift _ x y⟩
  rw [← (b.changeBasis R n b' x y).symm_apply_apply v, changeBasis_symm]
  exact b'.orderGE_lift _ x y h

end

/-! ## Transport -/

end PathBasis

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Paths_BasisSpec
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Path basis existence specification for smooth affine curves

Also coordinates on additive characters.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves

section
variable {C : Type*} [TopologicalSpace C]

namespace PathBasis
variable {α : Type*} (b : PathBasis C α)

include b in
theorem finrank_loopChar [Finite α] (x : C) :
    Module.finrank ℂ (LoopChar x) = Nat.card α := by
  let := Fintype.ofFinite α
  rw [(b.equivLoopChar x).finrank_eq, Module.finrank_pi, Nat.card_eq_fintype_card]

end PathBasis
end

namespace PathBasis

variable {k A : Type} [Field k] [CommRing A] [Algebra k A] [SmoothCurve k A]
    {ι : k →+* ℂ} [ConnectedSpace (Sol ι A)] {α β : Type*}
    (b : PathBasis (Sol ι A) α)

variable [Perfect]

include b in
theorem finrank_hdR [Finite α] :
    Module.finrank k (HdR k A) = Nat.card α := by
  let := ι.toAlgebra
  obtain ⟨x⟩ := (inferInstance : Nonempty (Sol ι A))
  obtain ⟨e,_⟩ := Perfect.equiv_exists x
  calc
    _ = Module.finrank ℂ (LoopChar x) :=
      (Module.finrank_baseChange (R := ℂ)).symm.trans e.finrank_eq
    _ = _ := b.finrank_loopChar x

include b in
theorem indices_equiv [Finite α] (c : Module.Basis β k (HdR k A)) : Nonempty (α ≃ β) := by
  let := ι.toAlgebra
  obtain ⟨x⟩ := (inferInstance : Nonempty (Sol ι A))
  obtain ⟨e,_⟩ := Perfect.equiv_exists x
  exact ⟨(Module.Basis.ofEquivFun (b.equivLoopChar x)).indexEquiv ((c.baseChange ℂ).map e)⟩

end PathBasis

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Paths_Matrices
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpaceSubtypeMemSubmonoidPrincipalOfT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompleteSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousAdd _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousConstSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousNeg _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instDiscreteTopologyTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalAddGroup _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalRing _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalSemiring _root_.OAI.NumberTheory.Transcendence.Curves.Series.instT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTotallyDisconnectedSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instUniformSpace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Matrices in word bases, and triangularity

Matrices act on columns. The associated graded map of a lift of
a path series consists of tensor powers of the map on single
letters. In particular, lift is bijective when the map on single
letters is.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves

open Function Matrix

variable {R S α β γ : Type*} {b : Bound} {m n k : ℕ}

namespace Series
variable [CommRing R]

section
variable [Finite α] [Finite β] [Finite γ] [DecidableEq α]

variable (f : TWords R α n →ₗ[R] TWords R β m)

theorem toMatrix_id :
    toMatrix (LinearMap.id : TWords R α n →ₗ[R] TWords R α n) = 1 := LinearMap.toMatrix_id _

variable (e d : TWords R α n ≃ₗ[R] TWords R α n)

theorem toMatrix_triangular_iff :
    (∀ v w, v.val.length < w.val.length → toMatrix f v w = 0) ↔
      (∀ x i, x.OrderGE i → (f x).OrderGE i) := by
  constructor
  · intro h x i hx v hv
    rw [← sum_W x, map_sum, sum_apply]
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [map_smul, smul_apply]
    by_cases hw : w.val.length < i
    · rw [hx _ hw, zero_smul]
    by_cases hm : v.length ≤ m
    · rw [← toMatrix_apply f ⟨v, hm⟩ w, h _ _ (hv.trans_le (not_lt.mp hw)), smul_zero]
    · rw [apply_of_length_gt _ (not_le.mp hm), smul_zero]
  · intro h v w hvw
    rw [toMatrix_apply]
    exact h _ _ (orderGE_W _) _ hvw

end

/-! ## Leading terms -/

section
variable [Finite α] (x : α → Series R β b) (hx : ∀ i, aug (x i) = 0)

theorem subst_leading {l : List α} {q : List β} (he : q.length = l.length)
    (hq : b.Allows q.length) :
    subst x hx (W l) q = (List.zipWith (fun j i => x i [j]) q l).prod := by
  rw [subst_W, prod_leading hx he hq]

end

/-! ## Invertibility by linear terms -/



/-! ## Left regular representation -/

end Series

open Series

variable {C : Type*} [TopologicalSpace C] [CommRing R]

namespace PathBasis

section
variable (b : PathBasis C α) (s : PathSeries C R β n)

theorem lift_leading [Finite α] (x y : C)
    {l : List α} {q : List β} (he : q.length = l.length) (hq : q.length ≤ n) :
    b.lift s x y (W l) q = (List.zipWith (b.firstMatrix s x) q l).prod := by
  rw [lift_apply, liftLoop, ((orderGE_W l).subst _ _ |>.mono he.le).leading_mul_left,
      s.aug_app, one_mul, subst_leading _ _ he (Bound.fin_allows.mpr hq)]
  simp only [single_gen_sub]

variable [Finite α] [Finite β] [DecidableEq α]

theorem toMatrix_lift_leading (x y : C) (v : Word β n) (w : Word α n)
    (he : v.val.length = w.val.length) :
    toMatrix (b.lift s x y) v w = (List.zipWith (b.firstMatrix s x) v.val w.val).prod := by
  rw [toMatrix_apply, lift_leading _ _ _ _ he v.isLe]

theorem toMatrix_lift_triangular (x y : C) (v : Word β n) (w : Word α n)
    (h : v.val.length < w.val.length) :
    toMatrix (b.lift s x y) v w = 0 :=
  (toMatrix_triangular_iff _).mpr (fun _ _ => b.orderGE_lift s x y) v w h

end

/-! ## A basis of actual paths

When assigning word coordinates, `W l` represents an integral linear combination
of paths (expand each letter as class of generator minus 1). It can also be
useful to have a basis of *single* paths.
-/

end PathBasis

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Integrals_Comparison
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpaceSubtypeMemSubmonoidPrincipalOfT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompleteSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousAdd _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousConstSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousNeg _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instDiscreteTopologyTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalAddGroup _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalRing _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalSemiring _root_.OAI.NumberTheory.Transcendence.Curves.Series.instT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTotallyDisconnectedSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instUniformSpace _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_refl _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_symm _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_trans _root_.OAI.NumberTheory.Transcendence.Curves.GM.base_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.expPath_val _root_.OAI.NumberTheory.Transcendence.Curves.GM.pt_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_empty _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_letter _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_ne_zero _root_.OAI.NumberTheory.Transcendence.Curves.GM.wordEquiv_one _root_.OAI.NumberTheory.Transcendence.Curves.GM.wordEquiv_symm_empty _root_.OAI.NumberTheory.Transcendence.Curves.GM.wordEquiv_symm_letter _root_.OAI.NumberTheory.Transcendence.Curves.GM.wordEquiv_zero _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proPush _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_proLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPull_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_X _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_mul _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_pow _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_magnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_magnusImage_inv _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_mapImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.eval_expPoly _root_.OAI.NumberTheory.Transcendence.Curves.Series.exp_apply_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.exp_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.inverse_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_cons_cons _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_nil _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_pi_single _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.magnus_mem _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_labelGL _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.pos_of_aug_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.pos_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_id _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.aug_hol _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.hol_ordinary _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_coeff _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_residue _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_scaled _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.gauge_center _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.iteratedIntegral_cast _root_.OAI.NumberTheory.Transcendence.Curves.pathMatrix_deg _root_.OAI.NumberTheory.Transcendence.Curves.poleEquiv_symm_t _root_.OAI.NumberTheory.Transcendence.Curves.polePt_t _root_.OAI.NumberTheory.Transcendence.Curves.reflectSol_apply _root_.OAI.NumberTheory.Transcendence.EtRoot.lift_root _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.IsChange.sol_apply _root_.OAI.NumberTheory.Transcendence.IsChange.sol_symm_apply _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.High.zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.aug_Δ _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_bracket _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_delta _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.scale_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_c _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.aug_send _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_replicate _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_twice _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.circ_zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_id _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.send_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.x_letter _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.merged_word _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_trans _root_.OAI.NumberTheory.Transcendence.Sol.Conj.conj _root_.OAI.NumberTheory.Transcendence.Sol.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.evalMap_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPi_symm_eval _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_pt _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_apply_val _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.pt_map _root_.OAI.NumberTheory.Transcendence.Sol.pt_ptHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_left _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_right _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.Sol.toRingHom_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Iterated path comparison

The comparison is by actual iterated integrals of regular forms, reverse timeline
convention, from Magnus coordinates (Word) given by a free path basis. Intrinsic
identification of source with truncated path module: see `Paths.Quotient`.

Whenever the forms give a de Rham basis, this comparison is bijective. In fact it
is triangular with leading blocks the tensor powers of first comparison.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open KaehlerDifferential Analytic Matrix Module Series

section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {α : Type*}

namespace IsFormBasis

variable {ω : α → Ω[A⁄k]}

theorem exists_of_basis (b : Basis α k (HdR k A)) :
    ∃ ω : α → Ω[A⁄k], IsFormBasis ω := by
  choose ω h using fun i => classOf_surjective k A (b i)
  exact ⟨ω, of_basis b (fun i => (h i).symm)⟩

end IsFormBasis

namespace PathBasis

theorem exists_isFormBasis [Perfect] [SmoothCurve k A] {ι : k →+* ℂ}
    [Finite α] [Nonempty (Sol ι A)] (b : PathBasis (Sol ι A) α) :
    ∃ ω : α → Ω[A⁄k], IsFormBasis ω := by
  have := b.pathConnected
  let c := Free.chooseBasis k (HdR k A)
  obtain ⟨e⟩ := b.indices_equiv c
  exact IsFormBasis.exists_of_basis (c.reindex e.symm)

end PathBasis
end

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {ι : k →+* ℂ} {α β : Type*} {x y : Sol ι A}

theorem regularHolonomy_coeff (ω : α → Ω[A⁄k]) (n : ℕ)
    (γ : πpath x y) (w : Word α n) :
    (regularHolonomy ω (.fin n) γ).coeff w = regularWord γ (w.val.map ω) := by
  rw [Series.coeff_eq, regularHolonomy_apply _ _ w.2]

namespace PathBasis

variable [Finite α] [DecidableEq α]

variable [SmoothCurve k A] [Perfect] (b : PathBasis (Sol ι A) α) {ω : α → Ω[A⁄k]}

attribute [local instance] analyticCurve

variable [CurveTopo]

theorem compGL_betti (h : IsFormBasis ω) (n : ℕ) (γ : πpath x y) :
    (b.compGL ω n x y).val *ᵥ (b.betti ℂ n γ).coeff =
      (regularHolonomy ω (.fin n) γ).coeff := by
  rw [b.compGL_val h, Series.toMatrix_mulVec, comparison_betti]

theorem compGL_triangular (h : IsFormBasis ω) (n : ℕ) (x y : Sol ι A)
    (v w : Word α n) (hlt : v.val.length < w.val.length) :
    b.compGL ω n x y v w = 0 := by
  rw [b.compGL_val h]
  exact b.toMatrix_lift_triangular _ _ _ _ _ hlt

theorem compGL_leading (h : IsFormBasis ω) (n : ℕ) (x y : Sol ι A)
    (v w : Word α n) (he : v.val.length = w.val.length) :
    b.compGL ω n x y v w = (List.zipWith (b.firstPeriod ω x) v.val w.val).prod := by
  rw [b.compGL_val h, comparison, b.toMatrix_lift_leading _ _ _ _ _ he]
  cases n with
  | zero =>
    have : v.val = [] := by
      have : v.val.length ≤ 0 := v.2
      simpa
    rw [this]
    rfl
  | succ n => rw [firstMatrix_eq _ _ _ (by omega)]

end PathBasis

namespace PathBasis

attribute [local instance] analyticCurve

section

open Path.Homotopic.Quotient

variable {C D : Type*} [TopologicalSpace C] [TopologicalSpace D]
  (b : PathBasis D α) (e : C ≃ₜ D)

variable {x y : C}

theorem comapHomeo_equiv (γ : πpath x y) :
    (b.comapHomeo e).equiv γ = b.equiv (γ.map e) := rfl

theorem map_comapHomeo_gen (x : C) (i) :
    ((b.comapHomeo e).gen x i).map (e : C(C, D)) = b.gen (e x) i := by
  apply b.equiv.injective
  rw [← comapHomeo_equiv, equiv_gen]
  exact (b.equiv_gen _ _).symm

variable (R : Type*) [CommRing R]

theorem comapHomeo_push [Finite α] (n : ℕ) (x y : C) :
    (b.comapHomeo e).push R n b e x y = LinearMap.id :=
  (b.comapHomeo e).betti_ext x y (fun _ => push_betti ..)

end

theorem compGL_comapHomeo
    {K B : Type} [Field K] [CommRing B] [Algebra k K]
    [Algebra k B] [Algebra K B] [IsScalarTower k K B]
    [SmoothCurve k A] [SmoothCurve K B] {σ : K →+* ℂ}
    [Finite α] [DecidableEq α] [CurveTopo] [Perfect]
    (b : PathBasis (Sol ι A) α) {ω : α → Ω[A⁄k]} (h : IsFormBasis ω)
    (f : A →ₐ[k] B) (e : Sol σ B ≃ₜ Sol ι A)
    (he : ∀ p a, e p a = p (f a)) (n : ℕ) (x y : Sol σ B) :
    (b.comapHomeo e).compGL (fun i => omegaMapTo K f (ω i)) n x y =
      b.compGL ω n (e x) (e y) := by
  refine compGL_of_spec _ _ _ _ _ _ (fun γ => ?_)
  refine (b.compGL_betti h n (γ.map e)).trans ?_
  funext v
  rw [regularHolonomy_coeff, regularHolonomy_coeff,
    regularWord.mapTo _ f _ he, List.map_map]
  rfl

end PathBasis

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_TMatrix_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tate triangular comparison matrices

Degree convention: Tate ℚ(1) has degree 1. Weight = −2 degree.
No geometric or rationality hypothesis on a `TMatrix`; the *shape* of its matrix encodes
compatibility with the weight filtration and frames on gradeds. The de Rham basis
is understood Hodge-split. This gives an `HSys` (developed separately).
-/

section
noncomputable section

open Matrix
open scoped ComplexConjugate

namespace OAI.NumberTheory.Transcendence.MixedTate

namespace TMatrix

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

variable (p : TMatrix n)

lemma step_P (d : ℕ) (z : ℂ) :
    (step d z).P.val = !![tatePeriod ^ (d+1), z; 0, 1] := rfl

end TMatrix
end OAI.NumberTheory.Transcendence.MixedTate
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Integrals_Pole
attribute [-instance] _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.OAI.NumberTheory.Transcendence.Analytic.instAlgebraComplexHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instCommRingHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instHolRingHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instIsLocalRingHolOs _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_target _root_.AlgebraicGeometry.Scheme.Hom.coe_anOpenChart _root_.AlgebraicGeometry.Scheme.Hom.coe_ptOpenChart _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_target _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Analytic.HolOs.holGerm_rep _root_.OAI.NumberTheory.Transcendence.Analytic.HolOs.rep_self _root_.OAI.NumberTheory.Transcendence.Analytic.holGerm_const _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Covering.act _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.Carrier.rebase_loop _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.mem_words_zero _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.rebase_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_ofSheaf _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.ofLoops_loop _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.proAct_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPull_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.Extendable.extension_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.loop_of_loop _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.map_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_cast _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_symm _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_trans _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.route_self _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.hol_ordinary _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.poleEquiv_symm_t _root_.OAI.NumberTheory.Transcendence.MixedTate.TMatrix.tate_P_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Punctured line matrices

We compute the integrals of dlog and deduce existence of path matrices in
the Tate triangular shape.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open Analytic Topology Filter unitInterval

variable {C : Type*} [TopologicalSpace C] [Plots C] {x y : C}

namespace HasPathDerivAt

variable {F : PathFn x ℂ} {ω : (ℂ → C) → ℂ → ℂ}

theorem chain {γ : πpath x y} (h : HasPathDerivAt F γ ω)
    {f : ℂ → ℂ} {d} (hf : HasDerivAt f d (F γ)) :
    HasPathDerivAt (fun _ δ => f (F δ)) γ (fun p z => d * ω p z) := by
  obtain ⟨g, hg, h⟩ := h
  refine ⟨_, hg.comp f, ?_⟩
  rintro p t rfl hp
  exact (hg.self.symm ▸ hf : HasDerivAt f d (g (p t))).comp t (h rfl hp)

theorem branch_continuousAt [IsAnalyticCurve C] {T : Type*} [TopologicalSpace T]
    {p : T → C} {q : ∀ t, πpath x (p t)} {t : T}
    (h : HasPathDerivAt F (q t) ω) (hp : ContinuousAt p t) (hq : BranchAt p q t) :
    ContinuousAt (fun u => F (q u)) t := by
  obtain ⟨g, hg, h⟩ := h
  obtain ⟨e, he⟩ := IsAnalyticCurve.charts (p t)
  have : ContinuousAt g (p t) := by
    refine ((h (e.left_inv he) (e.symm_regAt (e.map_source he))).continuousAt.comp
      (e.continuousAt he)).congr ?_
    filter_upwards [e.eventually_left_inv he] with _ h
    exact congrArg g h
  exact (this.comp hp).congr (EventuallyEq.symm (hg.branch hq))

end HasPathDerivAt

namespace OneForm

variable (f : C → ℂ) (hf : ∀ z, HolAt f z) (hne : ∀ z, f z ≠ 0)

theorem dlog_eval {p : ℂ → C} {t} (hp : HolAt p t) :
    (dlog f hf hne).eval p t = deriv (f ∘ p) t / f (p t) := by
  rw [dlog, mul_eval, d_eval _ _ hp, div_eq_inv_mul]

variable [IsAnalyticCurve C]

theorem exp_dlog (γ : πpath x y) :
    Complex.exp (iteratedIntegral γ [dlog f hf hne]) = f y / f x := by
  have : Complex.exp (-iteratedIntegral γ [dlog f hf hne]) * f y = f x := by
    revert y
    apply PathFn.unique_all
    · simp
    intro y γ
    refine ⟨_, ?_, .const ..⟩
    refine (((single_deriv ..).chain ((hasDerivAt_id' _).neg.cexp)).mul
      (pathDeriv_of_hol f hf _)).congr ?_
    rintro p t rfl hp
    rw [dlog, mul_eval]
    field_simp [hne]
    simp
  rw [eq_div_iff (hne x), ← this, Complex.exp_neg]
  simp

theorem integral_dlog (p : Path x y) (l : I → ℂ) (hl : Continuous l)
    (he : ∀ t, Complex.exp (l t - l 0) = f (p t) / f (p 0)) :
    iteratedIntegral (.mk p) [dlog f hf hne] = l 1 - l 0 := by
  let g (t) := iteratedIntegral (.mk (p.subpath 0 t)) [dlog f hf hne] - (l t - l 0)
  have hg : Continuous g :=
    Continuous.sub (continuous_iff_continuousAt.mpr (fun t => (single_deriv ..).branch_continuousAt
      (p.continuous.continuousAt) (branchAt_subpath p 0 t))) (hl.sub continuous_const)
  have h : Set.range g ⊆ Set.range (fun n : ℤ => n * tatePeriod) := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (show Complex.exp (g t) = 1 from
      Complex.exp_eq_exp_iff_exp_sub_eq_one.mp (by rw [exp_dlog, he]))
    exact ⟨n, hn.symm⟩
  have eq : g 1 = g 0 :=
    Set.Countable.isTotallyDisconnected (Set.countable_range _) _ h (isPreconnected_range hg)
      (Set.mem_range_self _) (Set.mem_range_self _)
  simpa [g, sub_eq_zero] using eq

end OneForm

theorem single_conjugate [IsAnalyticCurve C] (γ : πpath x y) (δ : πpath y y) (ω) :
    iteratedIntegral ((γ.trans δ).trans γ.symm) [ω] = iteratedIntegral δ [ω] := by
  rw [single_trans, single_trans, add_comm (iteratedIntegral γ _),
    add_assoc, ← single_trans]
  simp

section

variable {α : Type} (p : α ↪ ℂ)

theorem poleForm_eq_dlog (i : α) :
    poleForm p i =
      OneForm.dlog (fun z : poleDomain p => (z : ℂ) - p i)
        (fun _ => regAt_subtype_val.sub regAt_const)
        (fun z => sub_ne_zero.mpr (ne_pole p z i)) := by
  ext f t hf
  rw [OneForm.dlog_eval _ _ _ hf, poleForm_eval _ _ hf]
  simp only [Function.comp_def, deriv_sub_const]

variable [Finite α] {x y : poleDomain p}

theorem single_pole_log (i) (γ : Path x y) (l : I → ℂ) (hl : Continuous l)
    (he : ∀ t, Complex.exp (l t - l 0) =
      ((γ t : ℂ) - p i) / ((γ 0 : ℂ) - p i)) :
    iteratedIntegral (.mk γ) [poleForm p i] = l 1 - l 0 := by
  rw [poleForm_eq_dlog]
  exact OneForm.integral_dlog _ _ _ _ _ hl he

/-- Dlog vanishes around a loop whose image lies in an open disk disjoint from the pole. -/
theorem single_pole_small (i) (γ : Path x x) (a : ℂ)
    (h : ∀ t, ‖(γ t : ℂ) - a‖ < ‖a - p i‖) :
    iteratedIntegral (.mk γ) [poleForm p i] = 0 := by
  have ha : 0 < ‖a - p i‖ := lt_of_le_of_lt (norm_nonneg _) (h 0)
  have h' := norm_pos_iff.mp ha
  let f (z : poleDomain p) := ((z : ℂ) - p i)/(a - p i)
  have hf (z) : f z ≠ 0 := div_ne_zero (sub_ne_zero.mpr (ne_pole p z i)) h'
  rw [single_pole_log p i γ (fun t => Complex.log (f (γ t)))]
  · simp
  · refine (show Continuous (f ∘ γ) by unfold f; fun_prop).clog (fun t => ?_)
    have : ‖f (γ t) - 1‖ < 1 := by
      rw [show f (γ t) - 1 = ((γ t : ℂ) - a)/(a - p i) by unfold f; field_simp; ring]
      rw [norm_div]
      exact (div_lt_one ha).mpr (h t)
    exact Complex.ball_one_subset_slitPlane (by rw [Metric.mem_ball, dist_eq_norm]; exact this)
  · intro t
    rw [Complex.exp_sub, Complex.exp_log (hf _), Complex.exp_log (hf _)]
    exact div_div_div_cancel_right₀ h' _ _

variable [DecidableEq α]

theorem PositiveAround.single_pole (i j : α) (γ : πpath x x)
    (h : PositiveAround (p j) γ) :
    iteratedIntegral γ [poleForm p i] = if i = j then tatePeriod else 0 := by
  split
  · subst j
    obtain ⟨u, y, a, q, hu, -, hq, rfl⟩ := h 1 one_pos
    rw [single_conjugate, single_pole_log p _ _ (fun t => tatePeriod * (t : ℝ)) (by fun_prop)]
    · simp
    intro t
    rw [hq, hq]
    simp [tatePeriod, mul_div_cancel_left₀ _ hu]
  · rename_i ne
    obtain ⟨u, y, a, q, -, hu, hq, rfl⟩ :=
      h ‖p j - p i‖ (norm_pos_iff.mpr (sub_ne_zero.mpr (p.injective.ne (Ne.symm ne))))
    rw [single_conjugate]
    apply single_pole_small _ _ _ (p j)
    intro t
    simpa [hq, Complex.norm_exp] using hu

theorem exists_normal_pole_basis [FreeLine] :
    ∃ b : PathBasis (poleDomain p) α, ∀ (x) (i j : α),
      iteratedIntegral (b.gen x j) [poleForm p i] = if i = j then tatePeriod else 0 := by
  obtain ⟨b, h⟩ := FreeLine.positive (poleDomain p) p rfl
  exact ⟨b, fun x i j => PositiveAround.single_pole p _ _ _ (h x j)⟩

open MixedTate Matrix Series

end

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Integrals_Line
attribute [-instance] _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.OAI.NumberTheory.Transcendence.Analytic.instAlgebraComplexHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instCommRingHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instHolRingHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instIsLocalRingHolOs _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpaceSubtypeMemSubmonoidPrincipalOfT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompleteSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousAdd _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousConstSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousNeg _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instDiscreteTopologyTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalAddGroup _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalRing _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalSemiring _root_.OAI.NumberTheory.Transcendence.Curves.Series.instT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTotallyDisconnectedSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instUniformSpace _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_target _root_.AlgebraicGeometry.Scheme.Hom.coe_anOpenChart _root_.AlgebraicGeometry.Scheme.Hom.coe_ptOpenChart _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_target _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.hom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.lift_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_L _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofEquiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.coe_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.repr_self _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.natDegree_charpoly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_refl _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_symm _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_trans _root_.OAI.NumberTheory.Transcendence.Curves.GM.base_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.expPath_val _root_.OAI.NumberTheory.Transcendence.Curves.GM.pt_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_ne_zero _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_base _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_poly _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.algebraMap_mem_Bdd _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Line.poly_algebraMap _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.hol_ordinary _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.reflectSol_apply _root_.OAI.NumberTheory.Transcendence.EtRoot.lift_root _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.IsChange.sol_apply _root_.OAI.NumberTheory.Transcendence.IsChange.sol_symm_apply _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_trans _root_.OAI.NumberTheory.Transcendence.Sol.Conj.conj _root_.OAI.NumberTheory.Transcendence.Sol.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.evalMap_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPi_symm_eval _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_pt _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_apply_val _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.pt_map _root_.OAI.NumberTheory.Transcendence.Sol.pt_ptHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_left _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_right _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.Sol.toRingHom_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Comparison for punctured lines

We bridge dlog holonomy on the punctured plane with algebraic path comparisons
on the corresponding affine curve. The dlog forms around the punctures give a
basis of de Rham cohomology.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open Analytic KaehlerDifferential Polynomial

variable {α k : Type} [Field k] (p : α ↪ k)

variable [Finite α]

theorem poleUnit_val (i : α) :
    (poleUnit p i : (poleLine p).R) = (poleLine p).t - algebraMap _ _ (p i) := rfl

variable (ι : k →+* ℂ)

theorem pathConnected_poleLine : PathConnectedSpace (Sol ι (poleLine p).R) :=
  (poleEquiv p ι).symm.surjective.pathConnectedSpace (poleEquiv p ι).symm.continuous

variable {ι}

theorem oneForm_poleDlog (i) :
    oneForm ι (poleDlog p i) =
      OneForm.pull _ (hol_poleEquiv p ι) (poleForm (poleMap p ι) i) := by
  ext f z hf
  have := (hol_poleEquiv p ι _).comp hf
  have hi : f z ((poleUnit p i)⁻¹).val = (f z (poleLine p).t - ι (p i))⁻¹ := by
    rw [← show f z (poleUnit p i).val = f z (poleLine p).t - ι (p i) from by simp [poleUnit_val]]
    exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])
  rw [OneForm.pull_eval _ _ _ hf, poleForm_eval _ _ this, div_eq_inv_mul, poleDlog,
    oneForm_eval_smul, oneForm_eval_D _ hf, hi]
  rfl

section

variable [CurveTopo]

attribute [local instance] analyticCurve

theorem poleHolonomy_map {x y : Sol ι (poleLine p).R} (γ : πpath x y) (b : Bound) :
    poleHolonomy (poleMap p ι) b (γ.map (poleEquiv p ι)) =
      regularHolonomy (poleDlog p) b γ := by
  rw [poleHolonomy, holonomy_map _ _ _ _ (hol_poleEquiv p ι)]
  unfold regularHolonomy
  congr 1
  exact funext fun _ => (oneForm_poleDlog p _).symm

variable [DecidableEq α] [FreeLine] (ι)

theorem poleLine_normal :
    ∃ b : PathBasis (Sol ι (poleLine p).R) α, ∀ x i j,
      b.firstPeriod (poleDlog p) x i j = if i = j then tatePeriod else 0 := by
  obtain ⟨b, h⟩ := exists_normal_pole_basis (poleMap p ι)
  refine ⟨b.comapHomeo (poleEquiv p ι), fun x i j => ?_⟩
  have := poleHolonomy_map p ((b.comapHomeo (poleEquiv p ι)).gen x j) .top
  rw [b.map_comapHomeo_gen] at this
  rw [← h (poleEquiv p ι x)]
  replace this := congrArg (fun s => s [i]) this.symm
  have t : Bound.top.Allows [i].length := trivial
  rw [regularHolonomy_apply _ _ t, poleHolonomy, holonomy_apply _ _ t] at this
  exact this

omit [DecidableEq α] in
include ι in
theorem poleDlog_basis [Perfect] : IsFormBasis (poleDlog p) := by
  classical
  let := Fintype.ofFinite α
  obtain ⟨b, h⟩ := poleLine_normal p ι
  have := pathConnected_poleLine p ι
  obtain ⟨_, hh⟩ := b.exists_isFormBasis
  have := Module.Finite.of_basis hh.basis
  let x : Sol ι (poleLine p).R := Classical.ofNonempty
  have hi : LinearIndependent k (fun i => classOf k _ (poleDlog p i)) := by
    rw [Fintype.linearIndependent_iff]
    intro f hf j
    let g := (LoopChar.eval (b.gen x j)).comp (HdR.integral x)
    have hg (i) : g (classOf k _ (poleDlog p i)) = if i = j then tatePeriod else 0 :=
      h x i j
    replace hf := congrArg g hf
    simp only [map_sum, map_smulₛₗ, hg, map_zero, smul_eq_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, if_true] at hf
    exact (map_eq_zero _).mp ((mul_eq_zero.mp hf).resolve_right tatePeriod_ne_zero)
  exact ⟨hi, hi.span_eq_top_of_card_eq_finrank' (by rw [b.finrank_hdR, Nat.card_eq_fintype_card])⟩

end

theorem exists_polePt {z : poleDomain (poleMap p ι)} (hz : (z : ℂ) ∈ Set.range ι) :
    ∃ x : Sol (RingHom.id k) (poleLine p).R, poleEquiv p ι (x.map ι) = z := by
  obtain ⟨a, ha⟩ := hz
  have h (i) : IsUnit (a - p i) := by
    refine (sub_ne_zero.mpr ?_).isUnit
    rintro rfl
    exact ne_pole _ z i ha.symm
  refine ⟨polePt p (RingHom.id k) a h, Subtype.ext ?_⟩
  exact (congrArg ι (polePt_t ..)).trans ha

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_GM_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_target _root_.AlgebraicGeometry.Scheme.Hom.coe_anOpenChart _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.hom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.lift_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_L _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofEquiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.coe_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.repr_self _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.natDegree_charpoly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_refl _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_symm _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_trans _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_base _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_poly _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.algebraMap_mem_Bdd _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Line.poly_algebraMap _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.hol_ordinary _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.reflectSol_apply _root_.OAI.NumberTheory.Transcendence.EtRoot.lift_root _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.IsChange.sol_apply _root_.OAI.NumberTheory.Transcendence.IsChange.sol_symm_apply _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_trans _root_.OAI.NumberTheory.Transcendence.Sol.Conj.conj _root_.OAI.NumberTheory.Transcendence.Sol.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.evalMap_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPi_symm_eval _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_pt _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_apply_val _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.pt_map _root_.OAI.NumberTheory.Transcendence.Sol.pt_ptHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_left _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_right _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.Sol.toRingHom_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gm as a punctured line

Puncture at zero, with singleton index type. We consistently work with
the coordinate algebra of that punctured line; we also provide an
isomorphism with Laurent polynomials.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.GM

open Polynomial

variable (k : Type) [Field k]

@[simp] theorem coe_poleUnit (i) : (poleUnit (puncture k) i).val = t k := by
  simp [poleUnit_val]

local instance instIsLocalizationPolynomialPowersXR_r5ba030_1 : IsLocalization (Submonoid.powers (X : k[X])) (R k) := by
  rw [← d_eq]
  infer_instance
local instance instIsScalarTowerPolynomialLaurentPolynomial_solutions_r5ba030_1 : IsScalarTower k k[X] (LaurentPolynomial k) :=
  .of_algebraMap_eq fun x => by
    rw [Polynomial.algebraMap_eq, LaurentPolynomial.algebraMap_eq_toLaurent,
      Polynomial.toLaurent_C, LaurentPolynomial.C_eq_algebraMap]
variable {k}

variable {ι : k →+* ℂ} {x y : Sol ι (R k)}

open Complex

theorem single_expPath (ℓ : ℂ) (h : exp ℓ = y (t k) / x (t k)) :
    iteratedIntegral ((Path.Homotopic.Quotient.mk (expPath ℓ h)).map (poleEquiv (puncture k) ι))
      [poleForm (poleMap (puncture k) ι) ()] = ℓ := by
  have H := single_pole_log (poleMap (puncture k) ι) ()
    ((expPath ℓ h).map (poleEquiv (puncture k) ι).continuous)
    (fun s => ℓ * (s : ℝ)) (by fun_prop) (by simp [poleEquiv_apply])
  simpa using! H

section
local instance instIsLocalizationPolynomialPowersXR_r5ba030_2 : IsLocalization (Submonoid.powers (X : k[X])) (R k) := by
  rw [← d_eq]
  infer_instance
local instance instIsScalarTowerPolynomialLaurentPolynomial_solutions_r5ba030_2 : IsScalarTower k k[X] (LaurentPolynomial k) :=
  .of_algebraMap_eq fun x => by
    rw [Polynomial.algebraMap_eq, LaurentPolynomial.algebraMap_eq_toLaurent,
      Polynomial.toLaurent_C, LaurentPolynomial.C_eq_algebraMap]
variable [CurveTopo]

attribute [local instance] analyticCurve

theorem regularWord_ω (γ : πpath x y) :
    regularWord γ [ω k] =
      iteratedIntegral (γ.map (poleEquiv (puncture k) ι))
        [poleForm (poleMap (puncture k) ι) ()] := by
  rw [iteratedIntegral_map _ _ (hol_poleEquiv (puncture k) ι)]
  simp only [regularWord, ω, List.map_cons, List.map_nil, oneForm_poleDlog]
  rfl

theorem regularWord_expPath (ℓ : ℂ) (h : exp ℓ = y (t k) / x (t k)) :
    regularWord (.mk (expPath ℓ h)) [ω k] = ℓ := by
  rw [regularWord_ω, single_expPath]

end

end OAI.NumberTheory.Transcendence.Curves.GM
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Groups_RSys_Matrix
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Matrix tensor operations and tensor expressions

Low-level API over arbitrary commutative rings. Column vectors.
* `FI` bundles finite index types.
* `glSum`, `glTens`, `glDual`: blocks, Kronecker product, contragredient,
  bundled as group morphisms.
* `TensorExpr`: formal +,⊗,dual expressions in a generator and the tensor unit.
  `TensorExpr.eval` on invertible matrices.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix
open scoped Kronecker TensorProduct

section linear

variable {m n R S : Type*} [CommRing R] [CommRing S]
variable [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]

lemma map_glSum (σ : R →+* S) (x : GL m R) (y : GL n R) :
    GeneralLinearGroup.map σ (glSum (x, y)) =
      glSum (GeneralLinearGroup.map σ x, GeneralLinearGroup.map σ y) := by
  ext i j
  cases i <;> cases j <;> first | rfl | exact map_zero σ

end linear

/-! ## Column vectors and the usual direct sum, tensor product and dual

We give the correspondence also on general rectangular matrices (not just GL).
-/

end OAI.NumberTheory.Transcendence.Groups
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_TMatrix_Reindex
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Reindexing a Tate triangular matrix. -/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.TMatrix

open Matrix Groups

variable {n m k : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    [DecidableEq k] [Fintype k]

variable (p : TMatrix n) (e : n ≃ m)

theorem reindex_apply (i j) :
    (p.reindex e).P i j = p.P (e.symm i) (e.symm j) := rfl

end OAI.NumberTheory.Transcendence.MixedTate.TMatrix
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_GM_Matrix
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpaceSubtypeMemSubmonoidPrincipalOfT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompleteSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousAdd _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousConstSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousNeg _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instDiscreteTopologyTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalAddGroup _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalRing _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalSemiring _root_.OAI.NumberTheory.Transcendence.Curves.Series.instT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTotallyDisconnectedSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instUniformSpace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proPush _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_proLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_X _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_mul _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_pow _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_magnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_magnusImage_inv _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_mapImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.eval_expPoly _root_.OAI.NumberTheory.Transcendence.Curves.Series.exp_apply_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.exp_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.inverse_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_cons_cons _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_nil _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_pi_single _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.magnus_mem _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_labelGL _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.pos_of_aug_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.pos_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_id _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.aug_hol _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.hol_ordinary _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_coeff _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_residue _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_scaled _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.gauge_center _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.pathMatrix_deg _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.High.zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.aug_Δ _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_bracket _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_delta _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.scale_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_c _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.aug_send _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_replicate _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_twice _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.circ_zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_id _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.send_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.x_letter _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.merged_word
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The Kummer matrix is a path matrix

In length one on Gm with dlog and a path giving the desired logarithm.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.GM

open Complex Matrix MixedTate

variable (ℓ : ℂ)

theorem matrix_apply (i j) :
    (matrix ℓ).P i j =
      !![tatePeriod, ℓ; 0, 1] (wordEquiv.symm i) (wordEquiv.symm j) := by
  simp [matrix, TMatrix.reindex_apply, TMatrix.step_P]

end OAI.NumberTheory.Transcendence.Curves.GM
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_GM_Basis
attribute [-instance] _root_.AlgebraicGeometry.Scheme.instCategoryEtChart _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpaceSubtypeMemSubmonoidPrincipalOfT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompleteSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousAdd _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousConstSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousNeg _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instDiscreteTopologyTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalAddGroup _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalRing _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalSemiring _root_.OAI.NumberTheory.Transcendence.Curves.Series.instT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTotallyDisconnectedSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instUniformSpace _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.hom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.lift_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_L _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofEquiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.coe_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.repr_self _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.natDegree_charpoly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.Covering.act _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_refl _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_symm _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_trans _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.Carrier.rebase_loop _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.mem_words_zero _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.rebase_refl _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_base _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_poly _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.algebraMap_mem_Bdd _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Line.poly_algebraMap _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_ofSheaf _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.ofLoops_loop _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.proAct_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proPush _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_proLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPull_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.Extendable.extension_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.loop_of_loop _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.map_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_cast _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_symm _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_trans _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.route_self _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_X _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_mul _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_pow _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_magnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_magnusImage_inv _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_mapImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.eval_expPoly _root_.OAI.NumberTheory.Transcendence.Curves.Series.exp_apply_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.exp_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.inverse_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_cons_cons _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_nil _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_pi_single _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.magnus_mem _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_labelGL _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.pos_of_aug_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.pos_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_id _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.aug_hol _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.hol_ordinary _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_coeff _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_residue _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_scaled _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.gauge_center _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.pathMatrix_deg _root_.OAI.NumberTheory.Transcendence.Curves.reflectSol_apply _root_.OAI.NumberTheory.Transcendence.EtRoot.lift_root _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.IsChange.sol_apply _root_.OAI.NumberTheory.Transcendence.IsChange.sol_symm_apply _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.High.zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.aug_Δ _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_bracket _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_delta _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.scale_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_c _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.aug_send _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_replicate _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_twice _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.circ_zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_id _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.send_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.x_letter _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.merged_word _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_trans _root_.OAI.NumberTheory.Transcendence.Sol.Conj.conj _root_.OAI.NumberTheory.Transcendence.Sol.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.evalMap_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPi_symm_eval _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_pt _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_apply_val _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.pt_map _root_.OAI.NumberTheory.Transcendence.Sol.pt_ptHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_left _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_right _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.Sol.toRingHom_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Path basis on Gm with prescribed comparison

We normalize the loop generator to have period 2πi, and the chosen
path to correspond to a given logarithm. This needs distinct endpoints
(unless the log is zero) since PathBasis fixes the reference path between
a point and itself.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

namespace PathBasis

theorem exists_adjusted {C α : Type*} [TopologicalSpace C] (b : PathBasis C α)
    {x y : C} (hne : x ≠ y) (γ : πpath x y) :
    ∃ c : PathBasis C α, (∀ i, c.gen x i = b.gen x i) ∧ c.refPath x y = γ := by
  classical
  let f := Function.update (b.refPath x) y γ
  have h : f x = .refl x := by simp [f, hne]
  refine ⟨.ofFundamentalGroup f (b.loops x), ?_, ?_⟩
  · intro i
    rw [ofFundamentalGroup_gen _ _ h]
    rfl
  · rw [ofFundamentalGroup_refPath, h]
    simp [f]

end PathBasis

namespace GM

open Matrix Complex

theorem sumWord {M : Type*} [AddCommMonoid M] (f : Word Unit 1 → M) :
    ∑ i, f i = f letter + f empty := by
  rw [← wordEquiv.sum_comp, Fin.sum_univ_two, wordEquiv_zero, wordEquiv_one]

variable {k : Type} [Field k] {ι : k →+* ℂ} {x y : Sol ι (R k)}

variable [CurveTopo] [Perfect] [FreeLine] {b : PathBasis (Sol ι (R k)) Unit} {ℓ : ℂ}

theorem aligned_of
    (h : regularWord (b.gen x ()) [ω k] = tatePeriod)
    (g : regularWord (b.refPath x y) [ω k] = ℓ) :
    Aligned b x y ℓ := by
  have B := poleDlog_basis (puncture k) ι
  apply Units.ext
  ext i j
  rw [matrix_apply]
  cases i using casesWord <;> cases j using casesWord
  · rw [b.compGL_leading B _ _ _ _ _ rfl, wordEquiv_symm_letter]
    change (b.firstPeriod (poleDlog (puncture k)) x () ()) * 1 = tatePeriod
    rw [mul_one]
    exact h
  · have H := congrFun (b.compGL_betti B _ (b.refPath x y)) letter
    rw [regularHolonomy_coeff, b.betti_refPath, Matrix.mulVec, dotProduct, sumWord] at H
    simp [Series.coeff_eq] at H
    simp
    exact H.trans g
  · rw [b.compGL_triangular B _ _ _ _ _ (by decide)]
    simp
  · rw [b.compGL_leading B _ _ _ _ _ rfl]
    rfl

theorem exists_aligned (h : exp ℓ = y (t k) / x (t k)) (he : x = y → ℓ = 0) :
    ∃ b, Aligned b x y ℓ := by
  obtain ⟨b, hb⟩ := poleLine_normal (puncture k) ι
  have hg : regularWord (b.gen x ()) [ω k] = tatePeriod :=
    (hb x () ()).trans (ite_eq_left rfl)
  by_cases hne : x = y
  · subst y
    have : IsAnalyticCurve (Sol ι (R k)) := analyticCurve
    exact ⟨b, aligned_of hg (by simp [regularWord, he rfl])⟩
  · obtain ⟨c, hc, hr⟩ := b.exists_adjusted hne (.mk (expPath ℓ h))
    exact ⟨c, aligned_of (by rw [hc, hg]) (by rw [hr, regularWord_expPath])⟩

theorem Aligned.log_eq (h : Aligned b x y ℓ) (γ : πpath x y) :
    regularWord γ [ω k] = tatePeriod * (b.betti ℤ 1 γ [()] : ℂ) + ℓ := by
  have H := congrFun (b.compGL_betti (poleDlog_basis (puncture k) ι) _ γ) letter
  rw [h, regularHolonomy_coeff, Matrix.mulVec, dotProduct, sumWord, Series.coeff_eq,
    Series.coeff_eq] at H
  simp [matrix_apply] at H
  rw [← b.map_betti (Int.castRingHom ℂ)] at H
  simpa [-PathBasis.map_betti] using H.symm

end GM
end OAI.NumberTheory.Transcendence.Curves
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Deep_Lisse_EtGalois
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Étale Galois theory

Combining the abstract Galois theory of finite local systems with
their representability by finite étale covers on an affine scheme.
We also show a criterion for a finite étale algebra over the generic
fiber to extend to the base. As an application treated here, transport of
roots of units. Others (§§F,B,T): realizing packets with idempotent
markers on the measurement curve.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory AlgebraicGeometry TensorProduct
open OverPoint

variable {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]

namespace EtRoot

open Polynomial EtSite

theorem etale_adjoinRoot (f : R[X]) (hf : f.Monic) (h : f.Separable) :
    Algebra.Etale R (AdjoinRoot f) := by
  obtain ⟨a, b, e⟩ := h
  let P : StandardEtalePair R := ⟨f, hf, 1, b, a, 0, by rw [pow_zero, mul_comm, mul_comm f,
    add_comm, e]⟩
  have : IsLocalization.Away (1 : AdjoinRoot P.f)
      (Localization.Away (AdjoinRoot.mk P.f P.g)) := by
    rw [show P.g = 1 from rfl, map_one]
    infer_instance
  exact .of_equiv <| P.equivAwayAdjoinRoot.trans
    ((IsLocalization.atOne _ _).restrictScalars R).symm

variable (P : EtRoot R)

theorem monic : P.poly.Monic := monic_X_pow_sub_C _ P.ne

theorem separable : P.poly.Separable := separable_X_pow_sub_C_unit P.t_unit.unit P.n_unit

instance instEtaleAlg : Algebra.Etale R P.Alg := etale_adjoinRoot _ P.monic P.separable

instance instFiniteAlg : Module.Finite R P.Alg := Module.Finite.of_basis (AdjoinRoot.powerBasis' P.monic).basis

theorem root_pow : P.root ^ P.n = algebraMap R P.Alg P.t := by
  have h : eval₂ (algebraMap R P.Alg) P.root (X ^ P.n - C P.t) = 0 := AdjoinRoot.eval₂_root P.poly
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at h
  exact sub_eq_zero.mp h

end EtRoot

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_GM_Cover
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instFunLikeCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instRingHomClassCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_target _root_.AlgebraicGeometry.Scheme.Hom.coe_anOpenChart _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.coe_toRingHom _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.comp_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.fiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.fiber_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.hom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.id_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.lift_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_L _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_base _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_poly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofEquiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_pt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_pt_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.coe_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.repr_self _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.chi_zero_index _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.deg_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.hasse_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.natDegree_charpoly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.δ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_symm_D _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_δ _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_refl _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_symm _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_trans _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_base _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_poly _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.algebraMap_mem_Bdd _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Line.poly_algebraMap _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.hol_ordinary _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.reflectSol_apply _root_.OAI.NumberTheory.Transcendence.IsChange.sol_apply _root_.OAI.NumberTheory.Transcendence.IsChange.sol_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.Conj.conj _root_.OAI.NumberTheory.Transcendence.Sol.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.evalMap_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_pt _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_apply_val _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.pt_map _root_.OAI.NumberTheory.Transcendence.Sol.pt_ptHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_left _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_right _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.Sol.toRingHom_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# nth roots on Gm

Using the Kummer cover from `EtRoot`, and analytic transport of roots.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.GM

variable {k : Type} [Field k]

variable (k) in
theorem exists_root_cover [CharZero k] (n : ℕ) [NeZero n] :
    ∃ (A : Cover (line k)) (r : A), r ^ n = A.t ∧
      ∃ q : Sol (RingHom.id k) A, q r = 1 := by
  have hn : IsUnit (n : R k) := by
    rw [← map_natCast (algebraMap k (R k))]
    exact (NeZero.ne (n : k)).isUnit.map _
  let p : EtRoot (R k) := ⟨n, NeZero.ne _, t k, isUnit_t k, hn⟩
  let A := Cover.ofRing (line k) p.Alg
  refine ⟨A, p.root, p.root_pow, ?_⟩
  have hu : (1 : k) ^ p.n = (base k).toRingHom p.t := by simp [p]
  let q := p.lift (base k).toRingHom 1 hu
  refine ⟨⟨q.toRingHom, ?_⟩, p.lift_root _ _ hu⟩
  intro a
  rw [IsScalarTower.algebraMap_apply k (R k) A]
  exact (q.commutes _).trans ((base k).commutes a)

open Complex

/-- Analytic transport of roots is multiplication by exponentials
of dlog integrals divided by n. -/
theorem root_transport [CurveTopo] {ι : k →+* ℂ} {x y : Sol ι (R k)}
    (γ : Path x y) (n : ℕ) [NeZero n] (f : unitInterval → ℂ)
    (hc : Continuous f) (hf : ∀ s, f s ^ n = γ s (t k)) :
    f 1 = f 0 * exp (regularWord (.mk γ) [ω k] / n) := by
  have h (s) : f s ≠ 0 := by
    intro e
    exact val_ne_zero _ ((hf s).symm.trans (by rw [e, zero_pow (NeZero.ne n)]))
  obtain ⟨g,hg,-⟩ := isCoveringMap_exp.exists_path_lifts
    ⟨_, hc.subtype_mk h⟩ (log (f 0)) (Subtype.ext (exp_log (h 0)).symm)
  have e (s) : exp (g s) = f s := congrArg Subtype.val (congrFun hg s)
  have L := single_pole_log _ () (γ.map (poleEquiv (puncture k) ι).continuous)
    (fun s => n * g s) (by fun_prop) (by
      intro s
      rw [exp_sub, exp_nat_mul, exp_nat_mul, e, e, hf, hf]
      simp [poleEquiv_apply])
  have w : regularWord (.mk γ) [ω k] = n * g 1 - n * g 0 := by
    rw [regularWord_ω]
    exact L
  rw [w, ← mul_sub, mul_div_cancel_left₀ _ (NeZero.ne _), exp_sub, e, e,
    mul_div_cancel₀ _ (h _)]

end OAI.NumberTheory.Transcendence.Curves.GM
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Paths_GalRel
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsProbabilityMeasureGQHaarGQ _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFiniteTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveAway _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurvePolynomial _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveTensorProduct _root_.OAI.NumberTheory.Transcendence.EtRoot.instEtaleAlg _root_.OAI.NumberTheory.Transcendence.EtRoot.instFiniteAlg _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.cycQ_resQ _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.base_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.expPath_val _root_.OAI.NumberTheory.Transcendence.Curves.GM.pt_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_ne_zero _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_proLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.ProPathMap.comp_map _root_.OAI.NumberTheory.Transcendence.Curves.ProPathMap.map_cast _root_.OAI.NumberTheory.Transcendence.Curves.ProPathMap.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.ProPathMap.map_symm _root_.OAI.NumberTheory.Transcendence.Curves.ProPathMap.ofContinuousMap_map _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.poleEquiv_symm_t _root_.OAI.NumberTheory.Transcendence.Curves.polePt_t _root_.OAI.NumberTheory.Transcendence.Curves.reflectSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.EtRoot.lift_root _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_P _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_T _root_.OAI.NumberTheory.Transcendence.MixedTate.TMatrix.toSys_P _root_.OAI.NumberTheory.Transcendence.Mobile.family_label _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.alpha_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.gal_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_level_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_pow _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_root _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_trans _root_.OAI.NumberTheory.Transcendence.Sol.ofPi_symm_eval _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_left _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_right _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.mem_logSpace _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Galois action on paths

We work with complex automorphisms and allow the embedding to move;
this avoids choices of paths for comparisons across embeddings.
The relation `ProPath.GalRel σ p p'` tests, for all finite étale
covers over the source ring, that the profinite paths match by conjugation
on their fibers. We develop its naturality and basic properties.

`ProGalois` is our (to-be-proved) main existence and uniqueness
interface for smooth affine curves.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Set Function Filter Topology

namespace Sol

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {ι ι' ι'' : R →+* ℂ} {x : Sol ι A} {x' : Sol ι' A} {x'' : Sol ι'' A}
  {σ τ : Gal(ℂ/ℚ)}

theorem Conj.conj_eq (h : Conj σ x x') :
    Sol.conj σ h.base x = x' := ext h

end Sol
namespace Curves

/-! ## Finite étale algebras -/

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {ι ι' : k →+* ℂ} {σ : Gal(ℂ/ℚ)}
  {x y z : Sol ι A} {x' y' z' : Sol ι' A}

namespace FinEt

variable (B : FinEt k A)

open TensorProduct in
theorem baseChange (k₂ : Type) {A₂ : Type} [Field k₂] [CommRing A₂] [Algebra k₂ A₂]
    (φ : A →+* A₂) :
    ∃ (D : FinEt k₂ A₂) (ψ : B →+* D), IsChange φ ψ := by
  let := φ.toAlgebra
  exact ⟨of k₂ A₂ (A₂ ⊗[A] B), _, IsChange.tensor A A₂ B⟩

end FinEt

/-! ## Conjugate profinite paths -/

namespace ProPath

namespace GalRel

variable {p : ProPath x y} {p' : ProPath x' y'}

theorem mul {ι'' : k →+* ℂ} {x'' y'' : Sol ι'' A} {p'' : ProPath x'' y''}
    {τ : Gal(ℂ/ℚ)} (h : GalRel σ p p') (h' : GalRel τ p' p'') :
    GalRel (τ * σ) p p'' :=
  ⟨h.source.trans h'.source, h.target.trans h'.target,
    fun B u _ e => (h.tr B (Sol.Conj.conj σ h.source u)).trans (h'.tr B (fun b => e b))⟩

theorem map (h : GalRel σ p p')
    {l R : Type} [Field l] [CommRing R] [Algebra l R] {j j' : l →+* ℂ}
    (φ : R →+* A)
    {f : C(Sol ι A, Sol j R)} {f' : C(Sol ι' A, Sol j' R)}
    (hf : ∀ x a, f x a = x (φ a)) (hf' : ∀ x a, f' x a = x (φ a)) :
    GalRel σ (p.map f) (p'.map f') := by
  refine ⟨fun a => by rw [hf,hf']; exact h.source _,
    fun a => by rw [hf,hf']; exact h.target _, fun D u u' e d => ?_⟩
  obtain ⟨B,ψ,hψ⟩ := D.baseChange k φ
  let v : B.Fiber x :=
    (hψ.sol x.toRingHom).symm (u.ofEq (RingHom.ext (hf x)))
  have hv (b) : u b = v (ψ b) :=
    (hψ.sol_symm_apply x.toRingHom (u.ofEq (RingHom.ext (hf x))) b).symm
  have hv' (b) : u' b = Sol.conj σ h.source v (ψ b) := by rw [← e b, hv]; rfl
  rw [B.tr_natural D f φ hf ψ hψ.commutes p v u hv d,
    B.tr_natural D f' φ hf' ψ hψ.commutes p' _ u' hv' d, h.tr_conj]
  rfl

end GalRel

end ProPath

namespace ProPath
variable [ProGalois] [SmoothCurve k A]

variable (σ)

variable {σ} in
theorem GalRel.gal_eq {p : ProPath x y} {q : ProPath x' y'}
    (h : GalRel σ p q) : gal σ h.source h.target p = q :=
  (galRel ..).unique h

end ProPath

end Curves

/-! ## Algebraic endpoints -/

namespace Sol

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {ι ι' : R →+* ℂ} {x : Sol ι A} {σ : Gal(ℂ/ℚ)}

theorem Conj.of_galRes_eq (hx : x.Algebraic)
    {x' : Sol ι' A} (h : Conj σ x x') {τ : Gal(ℂ/ℚ)} (e : galRes τ = galRes σ) :
    Conj τ x x' :=
  fun a => (coe_galRes τ ⟨x a,hx a⟩).symm.trans (by rw [e, coe_galRes]; exact h a)

theorem algebraic_extend {k : Type*} [Field k] [NumberField k] [Algebra k A]
    (x : Sol (RingHom.id k) A) (ι : k →+* ℂ) : (x.extend ι).Algebraic :=
  fun a => mem_algebraicClosure_iff.mpr
    ((Algebra.IsAlgebraic.isAlgebraic (x a)).algHom ⟨ι, fun r => by simp⟩)

end Sol
namespace Curves

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {ι ι' : k →+* ℂ} {σ τ : Gal(ℂ/ℚ)}
  {x y : Sol ι A} {x' y' : Sol ι' A}

namespace ProPath

theorem GalRel.of_galRes_eq {p : ProPath x y} {p' : ProPath x' y'}
    (h : GalRel σ p p') (hx : x.Algebraic) (hy : y.Algebraic)
    (e : galRes τ = galRes σ) : GalRel τ p p' :=
  ⟨h.source.of_galRes_eq hx e, h.target.of_galRes_eq hy e,
    fun B _ _ g => (h.tr B (g.of_galRes_eq (B.algebraic hx _) e.symm)).of_galRes_eq
      (B.algebraic hy _) e⟩

variable [ProGalois] [SmoothCurve k A]

theorem continuous_gal {X : Type*} [TopologicalSpace X]
    {g : X → Gal(ℂ/ℚ)} {p : X → ProPath x y}
    (hx : x.Algebraic) (hy : y.Algebraic)
    (hx' : ∀ t, Sol.Conj (g t) x x') (hy' : ∀ t, Sol.Conj (g t) y y')
    (hc : Continuous (galRes ∘ g)) (hp : Continuous p) :
    Continuous (fun t => gal (g t) (hx' t) (hy' t) (p t)) :=
  GalRel.continuous (fun _ => galRel ..) hp
    (fun B u => (B.algebraic hx u).continuous_conj g hc hx')
    (fun B u => (B.algebraic hy u).continuous_conj g hc hy')

end ProPath

theorem liftGQ_apply (g : GQ) (x : qbar) : liftGQ g (x : ℂ) = (g x : ℂ) := by
  rw [← coe_galRes, galRes_liftGQ]
namespace ProPath

section
variable {K : IntermediateField ℚ ℂ} [NumberField K]
    {R : Type} [CommRing R] [Algebra K R]
    [ProGalois] [SmoothCurve K R]

local notation "ι₀" => algebraMap K ℂ

variable (x y z : Sol (RingHom.id K) R)

theorem galK_rel (g : GK K) (p : ProPath (x.extend ι₀) (y.extend ι₀))
    (h : galRes σ = g) :
    GalRel σ p (galK x y g p) := by
  unfold galK
  exact (galRel ..).of_galRes_eq (x.algebraic_extend _) (y.algebraic_extend _)
    (by rw [galRes_liftGQ,h])

theorem galK_mul (g h : GK K) (p) :
    galK x y (h*g) p = galK x y h (galK x y g p) :=
  (galK_rel x y _ p (σ := liftGQ h * liftGQ g) (by simp)).unique
    ((galK_rel _ _ g p (galRes_liftGQ _)).mul (galK_rel _ _ h _ (galRes_liftGQ _)))

@[simp] theorem galK_one (p) : galK x y 1 p = p :=
  (galK_rel x y 1 p (σ := 1) (by simp)).unique (.one p)

theorem galK_trans (g : GK K) (p q) :
    galK x z g (p.trans q) = (galK x y g p).trans (galK y z g q) :=
  gal_trans _ _ _ _ _ _

theorem continuous_galK {X : Type*} [TopologicalSpace X] {g : X → GK K}
    {p : X → ProPath (x.extend ι₀) (y.extend ι₀)}
    (hc : Continuous g) (hp : Continuous p) :
    Continuous (fun t => galK x y (g t) (p t)) := by
  exact continuous_gal (x.algebraic_extend _) (y.algebraic_extend _)
    (g := fun t => liftGQ (g t))
    (fun t => x.conj_extend_fixed (by rw [galRes_liftGQ]; exact (g t).property))
    (fun t => y.conj_extend_fixed (by rw [galRes_liftGQ]; exact (g t).property))
    (by simpa [Function.comp_def] using continuous_subtype_val.comp hc)
    hp

end

end ProPath

end Curves
end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Paths_TWordsTopology
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Coefficientwise topology on series
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Series

variable {α β R S : Type*} {b c : Bound} {n : ℕ}
variable {Y : Type*} [TopologicalSpace Y]

section
variable [TopologicalSpace R]

theorem continuous_eval_family [CommSemiring R] [Finite α]
    [Semiring S] [Algebra R S] [TopologicalSpace S] [IsTopologicalSemiring S]
    [ContinuousSMul R S]
    {f : Y → TWords R α n} (hf : Continuous f)
    {x : Y → α → S} (hx : Continuous x)
    (hz : ∀ y (l : List α), n < l.length → (l.map (x y)).prod = 0) :
    Continuous (fun y => eval (x y) (hz y) (f y)) := by
  refine continuous_linear_family hf (fun y => (eval (x y) (hz y)).toLinearMap) ?_
  intro l _
  simp only [AlgHom.toLinearMap_apply, eval_W]
  fun_prop

theorem continuous_subst [CommSemiring R] [IsTopologicalSemiring R] [Finite α]
    {f : Y → Series R α b} (hf : Continuous f)
    {x : Y → α → Series R β b} (hx : Continuous x)
    (hz : ∀ y i, aug (x y i) = 0) :
    Continuous (fun y => subst (x y) (hz y) (f y)) := by
  refine continuous_iff_trunc.mpr fun n h => ?_
  simp only [trunc_subst, subst_fin]
  exact continuous_eval_family ((continuous_trunc _).comp hf)
    (continuous_pi fun i => (continuous_trunc _).comp ((continuous_apply i).comp hx)) _

end

end OAI.NumberTheory.Transcendence.Curves.Series
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Paths_ProBetti
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Covering.act _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_symm _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_trans _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_empty _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_letter _root_.OAI.NumberTheory.Transcendence.Curves.GM.wordEquiv_one _root_.OAI.NumberTheory.Transcendence.Curves.GM.wordEquiv_symm_empty _root_.OAI.NumberTheory.Transcendence.Curves.GM.wordEquiv_symm_letter _root_.OAI.NumberTheory.Transcendence.Curves.GM.wordEquiv_zero _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.Carrier.rebase_loop _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.mem_words_zero _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.rebase_refl _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.add_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.eval_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.mk_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.pull_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.refl _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.smul_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.sub_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.trans _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_ofSheaf _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.comparison_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_symm_gen _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.galK_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_X _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_mul _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_pow _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.eval_expPoly _root_.OAI.NumberTheory.Transcendence.Curves.Series.exp_apply_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.exp_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.inverse_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_cons_cons _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_nil _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_pi_single _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.pos_of_aug_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.pos_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_id _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.aug_hol _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.hol_ordinary _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_coeff _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_residue _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_scaled _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.gauge_center _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.holonomySeries_app _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_refl _root_.OAI.NumberTheory.Transcendence.Curves.iteratedIntegral_cast _root_.OAI.NumberTheory.Transcendence.Curves.iteratedIntegral_nil _root_.OAI.NumberTheory.Transcendence.Curves.pathMatrix_deg _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.High.zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.aug_Δ _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_bracket _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_delta _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.scale_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_c _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.aug_send _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_replicate _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_twice _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.circ_zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_id _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.send_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.x_letter _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.merged_word
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Truncated Betti coordinates of profinite paths

For coefficients in **any profinite commutative ring**, the class
of an ordinary path extends to profinite paths, continuously.
Any continuous map of profinite path groupoids (continuity on homs)
therefore induces linear maps on the truncated Betti modules.
This is the linear algebra we need to use Galois actions on paths.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves

open Series Function Matrix

universe u
variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {w x y z : X}
section
variable {R S α β γ : Type u} {n : ℕ}
  [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [CompactSpace R] [TotallyDisconnectedSpace R]
  [CommRing S] [TopologicalSpace S] [IsTopologicalRing S]
  [CompactSpace S] [TotallyDisconnectedSpace S]

namespace PathBasis

variable (b : PathBasis X α)

theorem map_proBetti {φ : R →+* S} (h : Continuous φ) (p : ProPath x y) :
    Series.map φ (b.proBetti R n p) = b.proBetti S n p := by
  induction p using ProPath.induction
  · exact isClosed_eq ((Series.continuous_map h).comp b.continuous_proBetti)
      b.continuous_proBetti
  · simp

variable [Finite α]

theorem matrix_ext_pro (x y : X) {ι : Type*} {A B : Matrix ι (Word α n) R}
    (h : ∀ p : ProPath x y,
      A *ᵥ (b.proBetti R n p).coeff = B *ᵥ (b.proBetti R n p).coeff) : A = B :=
  b.matrix_ext x y (fun p => by simpa using h (.of p))

variable [DecidableEq α]

theorem gl_ext_pro (x y : X) {A B : GL (Word α n) R}
    (h : ∀ p : ProPath x y,
      A.val *ᵥ (b.proBetti R n p).coeff = B.val *ᵥ (b.proBetti R n p).coeff) : A = B :=
  Units.ext (b.matrix_ext_pro x y h)

end PathBasis

/-! ## Maps between profinite path groupoids -/

variable {f : X → Y} {g : Y → Z}

namespace PathBasis

variable (b : PathBasis X α)

variable [Finite α]

variable [DecidableEq α]

section
variable (b' : PathBasis Y α) (F : ProPathMap f)
  (hs : Surjective (F.map (x := x) (y := y)))

theorem proPushGL_mulVec (u : TWords R α n) :
    (b.proPushGL R n b' F hs).val *ᵥ u.coeff = (b.proPush R n b' F x y u).coeff :=
  toMatrix_mulVec _ _

theorem proPushGL_proBetti (p : ProPath x y) :
    (b.proPushGL R n b' F hs).val *ᵥ (b.proBetti R n p).coeff =
      (b'.proBetti R n (F.map p)).coeff := by
  rw [proPushGL_mulVec, proPush_proBetti]

end

/-! ## Continuity of matrix families -/

theorem embedding_units {M : Type*} [Monoid M] [TopologicalSpace M] [T2Space M]
    [ContinuousMul M] [CompactSpace M] :
    Topology.IsEmbedding (Units.val : Mˣ → _) :=
  (Units.continuous_val.isClosedEmbedding Units.val_injective).isEmbedding

variable {D : Type*} [TopologicalSpace D]

theorem continuous_gl_iff (x y : X) {A : D → GL (Word α n) R} :
    Continuous A ↔ ∀ p : ProPath x y,
      Continuous (fun d => (A d).val *ᵥ (b.proBetti R n p).coeff) := by
  have : CompactSpace (Matrix (Word α n) (Word α n) R) :=
    inferInstanceAs (CompactSpace (Word α n → Word α n → R))
  constructor
  · exact fun h _ => (Units.continuous_val.comp h).matrix_mulVec continuous_const
  intro h
  rw [embedding_units.continuous_iff]
  have hc (v : TWords R α n) : Continuous (fun d => (A d).val *ᵥ v.coeff) := by
    induction v using b.betti_induction x y with
    | add v w i j =>
      change Continuous (fun d => (A d).val *ᵥ (v.coeff + w.coeff))
      simp only [mulVec_add]
      exact i.add j
    | smul r v i =>
      change Continuous (fun d => (A d).val *ᵥ (r • v.coeff))
      simp only [mulVec_smul]
      exact (continuous_const (y := r)).smul i
    | path p => simpa using h (.of p)
  apply continuous_matrix
  intro i j
  simpa [Function.comp_def] using
    (continuous_apply i).comp (hc (.ofFn (Pi.single j 1)))

end PathBasis
end

/-! ## The image of paths -/

variable {R S α β : Type u} [CommRing R] [CommRing S] {n : ℕ}

namespace PathBasis

variable (b : PathBasis X α)

variable [Finite α] [Finite R] [TopologicalSpace R] [DiscreteTopology R]

@[simp] theorem mapImage_proLabel [Finite S] [TopologicalSpace S] [DiscreteTopology S]
    (φ : R →+* S) (p : ProPath x y) :
    mapImage φ (b.proLabel R n p) = b.proLabel S n p :=
  Subtype.ext (b.map_proBetti continuous_of_discreteTopology p)

end PathBasis

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Paths_GalMatrix
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsProbabilityMeasureGQHaarGQ _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveAway _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurvePolynomial _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveTensorProduct _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.cycQ_resQ _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.GM.base_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.expPath_val _root_.OAI.NumberTheory.Transcendence.Curves.GM.pt_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_empty _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_letter _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_ne_zero _root_.OAI.NumberTheory.Transcendence.Curves.GM.wordEquiv_one _root_.OAI.NumberTheory.Transcendence.Curves.GM.wordEquiv_symm_empty _root_.OAI.NumberTheory.Transcendence.Curves.GM.wordEquiv_symm_letter _root_.OAI.NumberTheory.Transcendence.Curves.GM.wordEquiv_zero _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.comparison_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_symm_gen _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_X _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_mul _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_pow _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.eval_expPoly _root_.OAI.NumberTheory.Transcendence.Curves.Series.exp_apply_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.exp_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.inverse_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_cons_cons _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_nil _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_pi_single _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.pos_of_aug_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.pos_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_id _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.aug_hol _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.hol_ordinary _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_coeff _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_residue _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_scaled _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.gauge_center _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.holonomySeries_app _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_refl _root_.OAI.NumberTheory.Transcendence.Curves.pathMatrix_deg _root_.OAI.NumberTheory.Transcendence.Curves.poleEquiv_symm_t _root_.OAI.NumberTheory.Transcendence.Curves.polePt_t _root_.OAI.NumberTheory.Transcendence.Curves.reflectSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.EtRoot.lift_root _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_P _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_T _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.High.zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.aug_Δ _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_bracket _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_delta _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.scale_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_c _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.aug_send _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_replicate _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_twice _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.circ_zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_id _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.send_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.x_letter _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.merged_word _root_.OAI.NumberTheory.Transcendence.MixedTate.TMatrix.toSys_P _root_.OAI.NumberTheory.Transcendence.Mobile.family_label _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.alpha_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.gal_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_level_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_pow _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_root _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_trans _root_.OAI.NumberTheory.Transcendence.Sol.ofPi_symm_eval _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_left _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_right _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.mem_logSpace _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Galois matrices in path bases

Betti coordinates send conjugate paths into one another via matrices over
the profinite integers. We define them by this characterization, using
dummy values in the bad case so the definitions have no dependency on proofs.
All the results are genuine under `ProGalois` (an assembly node).
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves

open Set Function Filter Topology
open Series Matrix

section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {ι ι' ι'' : k →+* ℂ} {σ τ : Gal(ℂ/ℚ)}
  {α β : Type} [Finite α] [DecidableEq α]

namespace PathBasis

variable (b : PathBasis (Sol ι A) α) (n : ℕ) (b' : PathBasis (Sol ι' A) α)
  (x y : Sol ι A) (x' y' : Sol ι' A)

variable {x y x' y'} [ProGalois] [SmoothCurve k A]

variable {b b' n} in
theorem IsGalMatrix.unique {M N}
    (h : b.IsGalMatrix n b' x y x' y' σ M)
    (k : b.IsGalMatrix n b' x y x' y' σ N) : M = N :=
  b.gl_ext_pro x y fun p =>
    let r := ProPath.galRel σ h.1 h.2.1 p
    (h.2.2 _ _ r).trans (k.2.2 _ _ r).symm

variable {b b' n} in
theorem IsGalMatrix.eq {M}
    (h : b.IsGalMatrix n b' x y x' y' σ M) :
    b.galMatrix n b' x y x' y' σ = M := by
  have e : ∃! N, b.IsGalMatrix n b' x y x' y' σ N := ⟨_,h,fun _ k => k.unique h⟩
  rw [galMatrix,dite_eq_left e]
  exact e.exists.choose_spec.unique h

theorem isGalMatrix_proPush (σ : Gal(ℂ/ℚ)) (hx : Sol.Conj σ x x')
    (hy : Sol.Conj σ y y') :
    b.IsGalMatrix n b' x y x' y' σ
      (b.proPushGL ZHat n b' (ProPathMap.gal σ hx.base)
        (gal_map_surjective σ hx.base x y)) := by
  have e := hx.base
  have ex : x' = Sol.conj σ e x := hx.conj_eq.symm
  have ey : y' = Sol.conj σ e y := hy.conj_eq.symm
  subst x' y'
  refine ⟨hx,hy,fun p p' h => ?_⟩
  rw [proPushGL_proBetti, ← h.gal_eq]
  rfl

theorem isGalMatrix (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y') :
    b.IsGalMatrix n b' x y x' y' σ (b.galMatrix n b' x y x' y' σ) := by
  rw [(b.isGalMatrix_proPush n b' σ hx hy).eq]
  exact b.isGalMatrix_proPush n b' σ hx hy

theorem galMatrix_proBetti {p : ProPath x y} {p' : ProPath x' y'}
    (h : ProPath.GalRel σ p p') :
    (b.galMatrix n b' x y x' y' σ).val *ᵥ (b.proBetti ZHat n p).coeff =
      (b'.proBetti ZHat n p').coeff :=
  (b.isGalMatrix n b' h.source h.target).2.2 p p' h

variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [CompactSpace R] [TotallyDisconnectedSpace R]

theorem map_galMatrix_proBetti {φ : ZHat →+* R} (hc : Continuous φ)
    {p : ProPath x y} {p' : ProPath x' y'}
    (h : ProPath.GalRel σ p p') :
    (GeneralLinearGroup.map φ (b.galMatrix n b' x y x' y' σ)).val *ᵥ
        (b.proBetti R n p).coeff =
      (b'.proBetti R n p').coeff := by
  rw [← b.map_proBetti hc, ← b'.map_proBetti hc]
  have e (u : TWords ZHat α n) : (Series.map φ u).coeff = φ ∘ u.coeff := by
    funext i; simp
  rw [e,e]
  funext i
  exact (φ.map_mulVec _ (b.proBetti ZHat n p).coeff i).symm.trans
    (congrArg φ (congrFun (b.galMatrix_proBetti n b' h) i))

@[simp] theorem galMatrix_one (x y : Sol ι A) :
    b.galMatrix n b x y x y 1 = 1 :=
  b.gl_ext_pro x y (fun p => (b.galMatrix_proBetti n b (.one p)).trans (by simp))

theorem galMatrix_mul (b'' : PathBasis (Sol ι'' A) α)
    {x'' y'' : Sol ι'' A} (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y')
    (hx' : Sol.Conj τ x' x'') (hy' : Sol.Conj τ y' y'') :
    b.galMatrix n b'' x y x'' y'' (τ * σ) =
      b'.galMatrix n b'' x' y' x'' y'' τ * b.galMatrix n b' x y x' y' σ := by
  apply b.gl_ext_pro x y
  intro p
  have h := ProPath.galRel σ hx hy p
  rw [Units.val_mul, ← mulVec_mulVec, b.galMatrix_proBetti n b' h,
    b'.galMatrix_proBetti n b'' (ProPath.galRel τ hx' hy' _)]
  exact b.galMatrix_proBetti n b'' (h.mul (ProPath.galRel ..))

theorem galMatrix_ext (hx : x.Algebraic) (hy : y.Algebraic)
    (hx' : Sol.Conj σ x x') (hy' : Sol.Conj σ y y')
    (e : galRes σ = galRes τ) :
    b.galMatrix n b' x y x' y' σ = b.galMatrix n b' x y x' y' τ := by
  apply b.gl_ext_pro x y
  intro p
  have h := ProPath.galRel σ hx' hy' p
  rw [b.galMatrix_proBetti n b' h, b.galMatrix_proBetti n b' (h.of_galRes_eq hx hy e.symm)]

theorem galMatrix_natural {l D : Type} [Field l] [CommRing D] [Algebra l D]
    [SmoothCurve l D] {j j' : l →+* ℂ} [Finite β] [DecidableEq β]
    (d : PathBasis (Sol j D) β) (d' : PathBasis (Sol j' D) β)
    (φ : D →+* A)
    {f : C(Sol ι A, Sol j D)} {f' : C(Sol ι' A, Sol j' D)}
    (hf : ∀ x a, f x a = x (φ a)) (hf' : ∀ x a, f' x a = x (φ a))
    (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y') :
    (d.galMatrix n d' (f x) (f y) (f' x') (f' y') σ).val * toMatrix (b.push ZHat n d f x y)
      = toMatrix (b'.push ZHat n d' f' x' y') * (b.galMatrix n b' x y x' y' σ).val := by
  apply b.matrix_ext_pro x y
  intro p
  have h := ProPath.galRel σ hx hy p
  simp only [← mulVec_mulVec, toMatrix_mulVec, push_proBetti,
    d.galMatrix_proBetti n d' (h.map φ hf hf'), b.galMatrix_proBetti n b' h]

end PathBasis
end

/-! ## Absolute Galois action for rational endpoints -/

namespace PathBasis

variable {K : IntermediateField ℚ ℂ}
    {A : Type} [CommRing A] [Algebra K A]
    {α : Type} [Finite α] [DecidableEq α]

local notation "ι₀" => algebraMap K ℂ

variable (b : PathBasis (Sol (algebraMap K ℂ) A) α) (n : ℕ) (x y : Sol (RingHom.id K) A)

variable [ProGalois] [NumberField K] [SmoothCurve K A]

theorem gal_apply (τ : GK K) {σ : Gal(ℂ/ℚ)} (h : galRes σ = τ) :
    b.gal n x y τ =
      b.galMatrix n b (x.extend ι₀) (y.extend ι₀) (x.extend ι₀) (y.extend ι₀) σ := by
  unfold gal
  split
  · rename_i hh; exact hh.choose_spec τ σ h
  · rename_i hh; exfalso; apply hh
    let M := b.galMatrix n b (x.extend ι₀) (y.extend ι₀) (x.extend ι₀) (y.extend ι₀)
    have hr (g : GK K) : galRes (liftGQ g) ∈ GK K := by rw [galRes_liftGQ]; exact g.property
    have e (g : GK K) (σ : Gal(ℂ/ℚ)) (h : galRes σ = g) : M (liftGQ g) = M σ :=
      b.galMatrix_ext n b (x.algebraic_extend _) (y.algebraic_extend _)
        (x.conj_extend_fixed (hr g)) (y.conj_extend_fixed (hr g))
        (by rw [galRes_liftGQ,h])
    refine ⟨MonoidHom.mk' (fun g => M (liftGQ g)) (fun g f => ?_), e⟩
    exact (e (g*f) (liftGQ g * liftGQ f) (by simp)).trans
      (b.galMatrix_mul n b b
        (x.conj_extend_fixed (hr f)) (y.conj_extend_fixed (hr f))
        (x.conj_extend_fixed (hr g)) (y.conj_extend_fixed (hr g)))

theorem gal_proBetti (τ : GK K) (p : ProPath (x.extend ι₀) (y.extend ι₀)) :
    (b.gal n x y τ).val *ᵥ (b.proBetti ZHat n p).coeff =
      (b.proBetti ZHat n (ProPath.galK x y τ p)).coeff := by
  rw [b.gal_apply n x y τ (galRes_liftGQ _)]
  exact b.galMatrix_proBetti n b (ProPath.galK_rel x y τ p (galRes_liftGQ _))

theorem map_gal_proBetti {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [CompactSpace R] [TotallyDisconnectedSpace R] {φ : ZHat →+* R} (hc : Continuous φ)
    (τ : GK K) (p : ProPath (x.extend ι₀) (y.extend ι₀)) :
    (GeneralLinearGroup.map φ (b.gal n x y τ)).val *ᵥ (b.proBetti R n p).coeff =
      (b.proBetti R n (ProPath.galK x y τ p)).coeff := by
  rw [b.gal_apply n x y τ (galRes_liftGQ _)]
  exact b.map_galMatrix_proBetti n b hc (ProPath.galK_rel x y τ p (galRes_liftGQ _))

theorem continuous_gal : Continuous (b.gal n x y) := by
  rw [b.continuous_gl_iff (x.extend ι₀) (y.extend ι₀)]
  intro p
  simp_rw [gal_proBetti]
  exact Series.continuous_coeff.comp (b.continuous_proBetti.comp
    (ProPath.continuous_galK x y continuous_id' continuous_const))

/-- Naturality, including field extension. -/
theorem gal_natural {L : IntermediateField ℚ ℂ} [NumberField L]
    {D : Type} [CommRing D] [Algebra L D] [SmoothCurve L D]
    {β : Type} [Finite β] [DecidableEq β]
    (d : PathBasis (Sol (algebraMap L ℂ) D) β) (u v : Sol (RingHom.id L) D)
    (φ : D →+* A)
    {f : C(Sol ι₀ A, Sol (algebraMap L ℂ) D)}
    (hf : ∀ x a, f x a = x (φ a))
    (hx : f (x.extend ι₀) = u.extend (algebraMap L ℂ))
    (hy : f (y.extend ι₀) = v.extend (algebraMap L ℂ))
    (τ : GK K) (τ' : GK L) (hτ : (τ : GQ) = τ') :
    (d.gal n u v τ').val * toMatrix (b.push ZHat n d f (x.extend ι₀) (y.extend ι₀)) =
      toMatrix (b.push ZHat n d f (x.extend ι₀) (y.extend ι₀)) * (b.gal n x y τ).val := by
  rw [b.gal_apply n x y τ (galRes_liftGQ _),
    d.gal_apply n u v τ' ((galRes_liftGQ τ).trans hτ), ← hx, ← hy]
  have e : galRes (liftGQ τ) ∈ GK K := by rw [galRes_liftGQ]; exact τ.property
  exact b.galMatrix_natural n b d d φ hf hf (x.conj_extend_fixed e) (y.conj_extend_fixed e)

end PathBasis

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Groups_RSys_Block
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite direct sums, and continuity of matrix tensor operations
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix

variable {ι : Type*} {d : ι → Type*}
variable [DecidableEq ι] [Fintype ι] [∀ i, DecidableEq (d i)] [∀ i, Fintype (d i)]
variable {R S : Type*} [CommRing R] [CommRing S]

section Continuous

variable {m n : Type*} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
variable [TopologicalSpace R]

lemma continuous_glSum :
    Continuous (glSum (m := m) (n := n) (R := R)) :=
  Units.continuous_iff.mpr
    ⟨(Units.continuous_val.comp continuous_fst).matrix_fromBlocks
      continuous_const continuous_const (Units.continuous_val.comp continuous_snd),
     (Units.continuous_coe_inv.comp continuous_fst).matrix_fromBlocks
      continuous_const continuous_const (Units.continuous_coe_inv.comp continuous_snd)⟩

end Continuous

end OAI.NumberTheory.Transcendence.Groups
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Drive_Operations
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsProbabilityMeasureGQHaarGQ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.cycQ_resQ _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.galMatrix_one _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.galK_one _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_P _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_T _root_.OAI.NumberTheory.Transcendence.MixedTate.TMatrix.toSys_P _root_.OAI.NumberTheory.Transcendence.Mobile.family_label _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.alpha_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.gal_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_level_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_pow _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_root _root_.OAI.NumberTheory.Transcendence.mem_logSpace _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Vertex operations: scalar base change and finite sums

Ready closure API. `Closure` is an assembly point, so that other modules can
use Gate constructors without waiting for the construction proof.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Drive

open Matrix Groups

variable {Q : Prop} {K L : IntermediateField ℚ ℂ} {ι J : Type}
variable [DecidableEq ι] [Fintype ι] [DecidableEq J] [Fintype J]
variable {δ : ι → Type} [∀ i, DecidableEq (δ i)] [∀ i, Fintype (δ i)]

lemma Vertex.continuous_gal_baseChange {V : Vertex K ι} (hv : Continuous V.gal) (h : K ≤ L) :
    Continuous (V.baseChange h).gal :=
  hv.comp (continuous_subtype_val.subtype_mk _)

namespace Vertex

section
variable (V : Vertex K ι) (W : Vertex K J)

@[simp] lemma sum_galMod (n : ℕ) [NeZero n] (σ : GK K) :
    (V.sum W).galMod n σ = glSum (V.galMod n σ, W.galMod n σ) :=
  map_glSum _ _ _

end

lemma continuous_gal_sum {V : Vertex K ι} {W : Vertex K J}
    (hv : Continuous V.gal) (hw : Continuous W.gal) :
    Continuous (V.sum W).gal :=
  continuous_glSum.comp (hv.prodMk hw)

end Vertex

namespace Vertex.Ready

variable [Closure]

lemma sum {V : Vertex K ι} {W : Vertex K J} (hv : V.Ready Q) (hw : W.Ready Q) :
    (V.sum W).Ready Q := Closure.sum hv hw

end Vertex.Ready
end OAI.NumberTheory.Transcendence.Drive
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Drive_RSys
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsProbabilityMeasureGQHaarGQ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.cycQ_resQ _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.galMatrix_one _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.galK_one _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_P _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_T _root_.OAI.NumberTheory.Transcendence.MixedTate.TMatrix.toSys_P _root_.OAI.NumberTheory.Transcendence.Mobile.family_label _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.alpha_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.gal_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_level_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_pow _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_root _root_.OAI.NumberTheory.Transcendence.mem_logSpace _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Comparison systems from vertices

`Vertex.sys` retains the comparison and uses the family of local Galois
actions at primes in a specified set. Uses the chosen p-adic embeddings
into the complex numbers throughout.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Drive.Vertex
open Groups Matrix Arith.Local

variable {K L : IntermediateField ℚ ℂ} {ι J : Type}
variable [DecidableEq ι] [Fintype ι] [DecidableEq J] [Fintype J]

variable (V : Vertex K ι)

lemma galC_apply (p : Nat.Primes) (σ : GK K) :
    V.galC p σ =
      GeneralLinearGroup.map ((stdEmbInt p).comp (ZHat.proj p)) (V.gal σ) := rfl

@[simp]
lemma unit_galC (p : Nat.Primes) (σ : GK K) : (unit K ι).galC p σ = 1 :=
  by rw [galC_apply, unit_gal, map_one]

@[simp]
lemma sum_galC (W : Vertex K J) (p : Nat.Primes) (σ : GK K) :
    (V.sum W).galC p σ = glSum (V.galC p σ, W.galC p σ) :=
  map_glSum _ _ _

end OAI.NumberTheory.Transcendence.Drive.Vertex
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Integrals_Frame
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsProbabilityMeasureGQHaarGQ _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open KaehlerDifferential Groups Matrix Drive

variable {K L : IntermediateField ℚ ℂ} {S T : Set Nat.Primes}
  {A : Type} [CommRing A] [Algebra K A] {α : Type}

namespace PathFrame

variable (F : PathFrame K A α)

variable [Finite α] [DecidableEq α]

theorem vertex_P (j : ℕ) :
    (F.vertex j).P = F.b.compGL F.ω j F.xc F.yc := rfl

theorem vertex_gal (j : ℕ) :
    (F.vertex j).gal = F.b.gal j F.x F.y := rfl

end PathFrame

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_PadicLogarithms_LogData
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCharPResPadic _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCharPResPadicComplex _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCharPResQpbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCharPResSubtypeMemIntermediateFieldPadic _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsProbabilityMeasureGQHaarGQ _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.cycQ_resQ _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.galK_one _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_galC _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_P _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_T _root_.OAI.NumberTheory.Transcendence.MixedTate.TMatrix.toSys_P _root_.OAI.NumberTheory.Transcendence.Mobile.family_label
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Kummer cocycles of logarithms

We bundle logarithms of tuples of algebraic numbers; attach Kummer cocycles at each
finite level, with compatibility across levels; deduce joint openness in the independent,
finite, number field case (`LogData.exists_gal`).
-/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.PadicLogarithms


namespace LogData

variable {K : IntermediateField ℚ ℂ} {I : Type*} (L : LogData K I)

theorem gal_root (n : ℕ) (σ : GK K) (i : I) :
    (σ : GQ) (L.root n i) = L.root n i * tateChar n (L.kum n σ i) := by
  by_cases h : n = 0
  · subst n
    have h : L.root 0 i = 1 := Subtype.ext (by simp [coe_root])
    simp [h]
  have : NeZero n := ⟨h⟩
  rw [kum, dite_eq_right h]
  exact (L.exists_kum n σ i).choose_spec

end LogData
end OAI.NumberTheory.Transcendence.PadicLogarithms
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_GM_Galois
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsProbabilityMeasureGQHaarGQ _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.cycQ_resQ _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.coe_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.repr_self _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.chi_zero_index _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.hasse_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.δ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_symm_D _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_δ _root_.OAI.NumberTheory.Transcendence.Curves.Line.algebraMap_mem_Bdd _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.poly_algebraMap _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_X _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_mul _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_pow _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.eval_expPoly _root_.OAI.NumberTheory.Transcendence.Curves.Series.exp_apply_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.exp_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.inverse_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_cons_cons _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_nil _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_pi_single _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.pos_of_aug_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.pos_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_id _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.aug_hol _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.hol_ordinary _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_coeff _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_residue _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_scaled _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.gauge_center _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.pathMatrix_deg _root_.OAI.NumberTheory.Transcendence.Curves.reflectSol_apply _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.High.zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.aug_Δ _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_bracket _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_delta _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.scale_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_c _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.aug_send _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_replicate _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_twice _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.circ_zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_id _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.send_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.x_letter _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.merged_word _root_.OAI.NumberTheory.Transcendence.Mobile.family_label _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_left _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_right _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The Galois action on Gm-paths

In aligned bases for the path module of words of length ≤ 1 (thus
comparison matrix the Kummer matrix), Galois acts at every finite
level n by the affine-linear substitution `z ↦ χ*z + c` given
by the cyclotomic character and Kummer cocycle.

We compare the letter coefficient of Betti paths with transport on the
nth-root cover. The computation does not require a presentation
of the entire profinite π₁ or any spanning theorem by loops.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.GM

open Matrix Complex PadicLogarithms

variable [CurveTopo] [Perfect] [FreeLine]

section

variable {k : Type} [Field k] {ι : k →+* ℂ}
  {b : PathBasis (Sol ι (R k)) Unit} {ℓ : ℂ}

/-- Transport on a cover with nth root, evaluated on pro-paths upstairs. -/
theorem transport_map
    (B : FinEt k (R k)) (n : ℕ) [NeZero n] (r : B)
    (hr : r ^ n = algebraMap (R k) B (t k))
    {x y : Sol ι B} (h : Aligned b (B.proj ι x) (B.proj ι y) ℓ)
    (p : ProPath x y) :
    y r = x r * (exp (ℓ / n) *
      (tateChar n (b.proBetti (ZMod n) 1 (p.map (B.proj ι)) [()]) : ℂ)) := by
  induction p using ProPath.induction with
  | closed =>
    refine isClosed_eq continuous_const <| continuous_const.mul (continuous_const.mul ?_)
    exact (continuous_of_discreteTopology
      (f := fun a => (tateChar n a : ℂ))).comp (by fun_prop)
  | of p =>
    induction p using Path.Homotopic.Quotient.ind with
    | mk γ =>
      have H := root_transport (γ.map (B.proj ι).continuous) n
        (fun s => γ s r) ((Sol.continuous_apply _).comp γ.continuous) (fun s => by
          rw [← map_pow, hr]; rfl)
      rw [γ.target, γ.source, h.log_eq] at H
      rw [H, ProPath.map_of, b.proBetti_of,
        ← b.map_betti (Int.castRingHom (ZMod n)), Series.map_apply,
        Int.coe_castRingHom, coe_tateChar_intCast, ← exp_add]
      rw [add_div, add_comm]
      rfl

/-- Transport on a cover with nth root. -/
theorem Aligned.transport {x y : Sol ι (R k)} (h : Aligned b x y ℓ)
    (B : FinEt k (R k)) (n : ℕ) [NeZero n] (r : B)
    (hr : r ^ n = algebraMap (R k) B (t k))
    (p : ProPath x y) (u : B.Fiber x) :
    B.tr p u r = u r * (exp (ℓ / n) *
      (tateChar n (b.proBetti (ZMod n) 1 p [()]) : ℂ)) := by
  obtain ⟨q, hq⟩ := (B.tr_eq_iff p u _).mp rfl
  have hu : Aligned b (B.proj ι (B.point u)) (B.proj ι (B.point (B.tr p u))) ℓ := by
    simpa [B.proj_point]
  have e := transport_map B n r hr hu q
  rw [hq, b.proBetti_cast] at e
  exact e

omit [CurveTopo] [Perfect] [FreeLine] in
theorem exists_finEt [CharZero k] (ι : k →+* ℂ) (n : ℕ) [NeZero n] :
    ∃ (B : FinEt k (R k)) (r : B), r ^ n = algebraMap (R k) B (t k) ∧
      ∃ u : B.Fiber ((base k).extend ι), u r = 1 := by
  obtain ⟨A, r, hr, q, hq⟩ := exists_root_cover k n
  let B : FinEt k (R k) := {carrier := A}
  refine ⟨B, r, hr, B.fiberEquiv _ ⟨q.extend ι, ?_⟩, ?_⟩
  · apply ext ι
    change ι (q A.t) = _
    simp [← hr, hq]
  · change ι (q r) = 1
    simp [hq]

theorem Aligned.conj_transport [CharZero k] {y : Sol ι (R k)}
    (h : Aligned b ((base k).extend ι) y ℓ)
    {p p' : ProPath ((base k).extend ι) y} {σ : Gal(ℂ/ℚ)} (hp : ProPath.GalRel σ p p')
    (n : ℕ) [NeZero n] :
    σ (exp (ℓ / n) * (tateChar n (b.proBetti (ZMod n) 1 p [()]) : ℂ)) =
      exp (ℓ / n) * (tateChar n (b.proBetti (ZMod n) 1 p' [()]) : ℂ) := by
  obtain ⟨B, r, hr, u, hu⟩ := exists_finEt ι n
  have e := hp.tr B (Sol.Conj.conj σ hp.source u) r
  erw [h.transport B n r hr, h.transport B n r hr, Sol.conj_apply, hu, map_one,
    one_mul, one_mul] at e
  exact e

end

variable [ProGalois] {K : IntermediateField ℚ ℂ} [NumberField K] {ι : Type*}
    (L : LogData K ι) (i : ι)

variable {y : Sol (RingHom.id K) (R K)}
    {b : PathBasis (Sol (algebraMap K ℂ) (R K)) Unit}
    (h : Aligned b ((base K).extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ)) (L.ell i))

include h in
theorem proBetti_gal (n : ℕ) [NeZero n] (σ : GK K)
    (p : ProPath ((base K).extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ))) :
    b.proBetti (ZMod n) 1 (ProPath.galK (base K) y σ p) [()] =
      (modCyc n σ).val * b.proBetti (ZMod n) 1 p [()] + L.kum n σ i := by
  have e := h.conj_transport (ProPath.galK_rel (base K) y σ p (galRes_liftGQ _)) n
  rw [← L.coe_root, map_mul, liftGQ_apply, liftGQ_apply, L.gal_root,
    gal_tateChar] at e
  apply injective_tateChar
  refine mul_left_cancel₀ (L.root_ne_zero n i) ?_
  rw [add_comm, AddChar.map_add_eq_mul, ← mul_assoc]
  exact Subtype.ext e.symm

include h in
theorem gal_matrix (n : ℕ) [NeZero n] (σ : GK K) :
    (GeneralLinearGroup.map (ZHat.mod n) (b.gal 1 (base K) y σ)).val =
      Matrix.reindex wordEquiv wordEquiv !![(modCyc n σ).val, L.kum n σ i; 0, 1] := by
  apply b.matrix_ext_pro ((base K).extend _) (y.extend _)
  intro p
  rw [b.map_gal_proBetti _ _ _ (ZHat.continuous_mod _)]
  funext w
  rw [mulVec, dotProduct, sumWord]
  have H (q : ProPath ((base K).extend _) (y.extend _)) : b.proBetti (ZMod n) 1 q [] = 1 :=
    b.aug_proBetti (R := ZMod n) (n := 1) q
  cases w using casesWord <;> simp [Series.coeff_eq, proBetti_gal L i h, H]

/-- Frame with prescribed comparison and all finite-level Galois matrices. -/
theorem exists_frame (h : L.alpha i = 1 → L.ell i = 0) :
    ∃ F : PathFrame K (R K) Unit,
      F.x = base K ∧ F.yc (t K) = L.alpha i ∧ F.ω = forms K ∧
      (F.vertex 1).P = (matrix (L.ell i)).P ∧
      ∀ (n : ℕ) [NeZero n] (σ : GK K),
        (GeneralLinearGroup.map (ZHat.mod n) ((F.vertex 1).gal σ)).val =
          Matrix.reindex wordEquiv wordEquiv !![(modCyc n σ).val, L.kum n σ i; 0, 1] := by
  let j := algebraMap K ℂ
  let x := base K
  let z : K := ⟨_, L.mem i⟩
  have hz : z ≠ 0 :=
    fun e => L.alpha_ne_zero i (Subtype.ext (congrArg j e))
  let y := pt (RingHom.id K) z hz.isUnit
  have hx : x.extend j (t K) = 1 := by simp [x]
  have hy : y.extend j (t K) = L.alpha i := by simp [y, j, z]
  obtain ⟨b, hb⟩ := exists_aligned (x := x.extend j) (y := y.extend j)
    (ℓ := L.ell i) (by rw [L.exp_ell, hx, hy, div_one])
    (fun e => h (Subtype.ext (by rw [← hy, ← e, hx]; rfl)))
  exact ⟨⟨x, y, b, forms K, poleDlog_basis (puncture K) j⟩, rfl, hy, rfl, hb, gal_matrix L i hb⟩

end OAI.NumberTheory.Transcendence.Curves.GM
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Integrals_Intertwine
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpaceSubtypeMemSubmonoidPrincipalOfT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompleteSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousAdd _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousConstSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousNeg _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instDiscreteTopologyTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFiniteTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalAddGroup _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalRing _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalSemiring _root_.OAI.NumberTheory.Transcendence.Curves.Series.instT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTotallyDisconnectedSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instUniformSpace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_empty _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_letter _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_changeBasis _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_lift _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_liftLoop _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proPush _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_push _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_refPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_changeBasis _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_self _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_proLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.comparison_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.galMatrix_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_X _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_proLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_transportGL _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.orderGE_changeBasis _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_id _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_symm _root_.OAI.NumberTheory.Transcendence.Curves.Series.OrderGE.zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_X _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_mul _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_pow _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_inverse _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_magnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_principal _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_subst _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.basis_equivFun _root_.OAI.NumberTheory.Transcendence.Curves.Series.basis_repr _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_magnusImage_inv _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_mapImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_principal_inv _root_.OAI.NumberTheory.Transcendence.Curves.Series.coeffEquivₗ_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.coeffEquivₗ_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.coeffₗ_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.constr_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.eval_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.eval_X _root_.OAI.NumberTheory.Transcendence.Curves.Series.eval_expPoly _root_.OAI.NumberTheory.Transcendence.Curves.Series.exp_apply_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.exp_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.inverse_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_cons_cons _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_nil _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_pi_single _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.magnus_mem _root_.OAI.NumberTheory.Transcendence.Curves.Series.magnus_of _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_labelGL _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.mem_principal _root_.OAI.NumberTheory.Transcendence.Curves.Series.orderGE_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.orderGE_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.orderGE_succ_iff _root_.OAI.NumberTheory.Transcendence.Curves.Series.orderGE_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.pos_of_aug_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.pos_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_id _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_X _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_id _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_inverse _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.tail_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_inverse _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.aug_hol _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.hol_ordinary _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_coeff _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_residue _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_scaled _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.gauge_center _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.holonomySeries_app _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_refl _root_.OAI.NumberTheory.Transcendence.Curves.pathMatrix_deg _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.High.zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.aug_Δ _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_bracket _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_delta _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.scale_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_c _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.aug_send _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_replicate _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_twice _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.circ_zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_id _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.send_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.x_letter _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.merged_word
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Recovering coefficients of a conjugator

`B * R = L * B`, where `R` has a unit linear coefficient at a letter `i`.
The pure coefficients of `B` at that letter determine all the others; more
precisely there is a reconstruction through degree `n` from the equation
through degree `n+1`. This works over rings and preserves integrality.

We phrase reconstruction in terms of membership in any additive group of
coefficients stable under multiplication by each coefficient of `R` or `L`,
and saturated at the leading unit.
-/

section

namespace OAI.NumberTheory.Transcendence.Curves.Series

variable {α K : Type*} [CommRing K] {b : Bound}
variable {B L R : Series K α b} {i : α}

private theorem recover_step {S : Type*} [SetLike S K] [AddSubgroupClass S K] (M : S)
    (he : B * R = L * B) (ha : aug L = aug R)
    (hl : ∀ w, ∀ z ∈ M, L w * z ∈ M)
    (hr : ∀ w, ∀ z ∈ M, z * R w ∈ M)
    (hi : ∀ z, z * R [i] ∈ M → z ∈ M)
    (a : α) (l : List α) (hb : b.Allows (l.length+2))
    (short : ∀ w : List α, w.length ≤ l.length → B w ∈ M)
    (rot : B (l ++ [i]) ∈ M) : B (a::l) ∈ M := by
  let w := (a::l) ++ [i]
  -- Drop the terminal and initial scalar terms.
  classical
  have hw : w.length = l.length+2 := by simp [w]
  have hb' : b.Allows w.length := hw.symm ▸ hb
  have hm : (B * R) w - B w * R [] ∈ M := by
    rw [he, mul_apply _ _ hb', ← aug_apply, ← ha, mul_comm (B w)]
    change (∑ p ∈ splits (a::(l++[i])), L p.1 * B p.2)
      - L [] * B (a::(l++[i])) ∈ M
    rw [sum_splits_cons, add_sub_cancel_left]
    refine sum_mem ?_
    rintro ⟨u, v⟩ hv
    apply hl
    cases u with
    | nil => simp at hv; subst v; exact rot
    | cons =>
      have h := split_lengths hv
      simp at h
      exact short v (by omega)
  rw [mul_apply _ _ hb', sum_splits, Finset.sum_range_succ,
    List.take_length, List.drop_length, add_sub_cancel_right, hw,
    Finset.sum_range_succ] at hm
  have hs : ∑ x ∈ Finset.range (l.length+1), B (w.take x) * R (w.drop x) ∈ M :=
    sum_mem (fun x hx => hr _ _ (short _ (by
      simp only [List.length_take]; have := Finset.mem_range.mp hx; omega)))
  apply hi
  have h := sub_mem hm hs
  simpa [w] using h

theorem recover {S : Type*} [SetLike S K] [AddSubgroupClass S K] (M : S)
    (he : B * R = L * B) (ha : aug L = aug R)
    (hl : ∀ w, ∀ z ∈ M, L w * z ∈ M)
    (hr : ∀ w, ∀ z ∈ M, z * R w ∈ M)
    (hi : ∀ z, z * R [i] ∈ M → z ∈ M)
    (l : List α) (hb : b.Allows (l.length+1))
    (hp : ∀ n ≤ l.length, B (List.replicate n i) ∈ M) : B l ∈ M := by
  induction l using WellFounded.induction (measure List.length).wf with
  | h l ih =>
    have short (w : List α) (hw : w.length < l.length) : B w ∈ M :=
      ih w hw (hb.mono (by omega)) (fun n hn => hp n (by omega))
    have main (u : List α) (n : ℕ) (e : u.length + n = l.length) :
        B (u ++ List.replicate n i) ∈ M := by
      induction u generalizing n with
      | nil => exact hp _ (by simp [← e])
      | cons a u rec =>
        simp only [List.length_cons] at e
        rw [List.cons_append]
        refine recover_step M he ha hl hr hi a _ (hb.mono (by
          simp only [List.length_append, List.length_replicate]; omega))
          (fun w hw => short w (by simp at hw; omega)) ?_
        simpa [List.replicate_succ', List.append_assoc] using rec (n+1) (by omega)
    simpa using main l 0 (by simp)

theorem recover_ring {S : Type*} [SetLike S K] [SubringClass S K] (M : S)
    (he : B * R = L * B) (ha : aug L = aug R)
    (hl : ∀ w, L w ∈ M)
    (hr : ∀ w, R w ∈ M)
    (hi : ∃ t ∈ M, R [i] * t = 1)
    (l : List α) (hb : b.Allows (l.length+1))
    (hp : ∀ n ≤ l.length, B (List.replicate n i) ∈ M) : B l ∈ M := by
  obtain ⟨t, ht, e⟩ := hi
  exact recover (i := i) M he ha
    (fun w _ hz => mul_mem (hl w) hz)
    (fun w _ hz => mul_mem hz (hr w))
    (fun z hz => show z ∈ M by
      simpa [mul_assoc, e] using mul_mem (show z * R [i] ∈ M from hz) ht) l hb hp

theorem intertwine_unique {B' : Series K α b}
    (he : B * R = L * B) (he' : B' * R = L * B') (ha : aug L = aug R)
    (hi : IsUnit (R [i]))
    (l : List α) (hb : b.Allows (l.length+1))
    (hp : ∀ n ≤ l.length, B (List.replicate n i) = B' (List.replicate n i)) :
    B l = B' l := by
  rw [← sub_eq_zero, ← sub_apply]
  change (B-B') l ∈ (⊥ : AddSubgroup K)
  refine recover (i := i) ⊥ (by rw [sub_mul, mul_sub, he, he']) ha ?_ ?_ ?_ l hb ?_ <;>
    simp [hi.mul_left_eq_zero, sub_eq_zero]
  exact hp

end OAI.NumberTheory.Transcendence.Curves.Series

namespace OAI.NumberTheory.Transcendence.Curves.Series

variable {R S α : Type*} [Semiring R] [Semiring S] {b : Bound}

theorem exists_map_iff (φ : R →+* S) (g : Series S α b) :
    (∃ f, map φ f = g) ↔ ∀ l, g l ∈ Set.range φ := by
  constructor
  · rintro ⟨f, rfl⟩ l
    rw [map_apply]
    exact Set.mem_range_self _
  · intro h
    choose u hu using h
    exact ⟨of u, ext fun l hl => by rw [map_apply, of_apply _ hl, hu]⟩

theorem mul_mem_coeff {T : Type*} [SetLike T R] [SubsemiringClass T R] (M : T)
    {f g : Series R α b} (hf : ∀ l, f l ∈ M) (hg : ∀ l, g l ∈ M) (l : List α) :
    (f * g) l ∈ M := by
  by_cases hl : b.Allows l.length
  · rw [mul_apply _ _ hl]
    exact sum_mem (fun _ _ => mul_mem (hf _) (hg _))
  · rw [apply_long _ hl]; exact zero_mem _

end OAI.NumberTheory.Transcendence.Curves.Series
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Integrals_PoleGauge
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_empty _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_letter _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proPush _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_proLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.galMatrix_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_proLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_magnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_magnusImage_inv _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_mapImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.magnus_mem _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_labelGL _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.pathMatrix_deg _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.High.zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Z_c _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Z_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.aug_Δ _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.ia_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_bracket _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_delta _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.scale_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_c _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.aug_send _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_replicate _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_twice _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.circ_zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_id _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.send_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.x_letter _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.merged_word
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tangential holonomy on a punctured line, I: gauge solution at a finite endpoint

Alphabet: the finite poles `p i`; forms `dlog(z-p i)`. For `x` an arbitrary
center, take the star domain obtained by cutting the plane from every finite
pole (other than `x`) out along the ray away from `x`. On it take the holomorphic
gauge `G`, normalized to `1` at `x`, reducing the KZ system to `R dlog(z-x)`
with `R = X i` if `x = p i` and zero if `x` is ordinary. The resulting frame
`F(z, w) = G(z) * exp(w • R)` will describe transport from the endpoint
`(x, d)`, for `w` a logarithm of `(z-x)/d`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Tangent

open Set Series Topology Filter

variable {α : Type} (p : α ↪ ℂ)

variable (x : ℂ)

variable [Finite α]

theorem frame_add (z w u) :
    frame p x z (w+u) = frame p x z w * exp (u • residue p x) := by
  simp [frame, exp_add_smul, mul_assoc]

end OAI.NumberTheory.Transcendence.Curves.Tangent

namespace OAI.NumberTheory.Transcendence.Curves

namespace Tangent

open Set Series

variable {α : Type} (p : α ↪ ℂ) (x : Endpoint ℂ)

variable [Finite α]

namespace Anchor

variable {p x}

theorem unit (a : Anchor p x) : IsUnit a.hol :=
  Series.isUnit_iff.mpr (by simp)

end Anchor

end Tangent
end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Integrals_Systems
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.algebraIntegers _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsScalarTowerSubtypeMemValuationSubringIntegers _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsScalarTowerSubtypeMemValuationSubringIntegers_1 _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsProbabilityMeasureGQHaarGQ _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Path systems

Path comparisons commute with restriction and algebraic pushforward;
they assemble into systems generated by the special case of covers.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open Matrix Groups Drive

variable {K L : IntermediateField ℚ ℂ} {S T : Set Nat.Primes}
  {ι : Type} [DecidableEq ι] [Fintype ι] {A : Type} [CommRing A] [Algebra K A] {α : Type}

namespace PathFrame

open scoped TensorProduct
open KaehlerDifferential

private theorem point_eq (h : K ≤ L) (x : Sol (RingHom.id K) A) :
    letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
    let y : Sol (RingHom.id L) (L ⊗[K] A) :=
      Sol.extendTensor (σ := .id L) (x.extend (algebraMap K L))
    Sol.tensorHomeomorph (y.extend (algebraMap L ℂ)) =
      x.extend ((algebraMap L ℂ).comp (algebraMap K L)) := by
  let := (IntermediateField.inclusion h).toRingHom.toAlgebra
  dsimp only
  ext a
  change algebraMap L ℂ (Sol.extendTensor (R := K) (A := A) (σ := .id L)
    (x.extend (algebraMap K L)) (1 ⊗ₜ[K] a)) = _
  rw [Sol.extendTensor_tmul, map_one, one_mul]
  rfl

variable [Finite α] [DecidableEq α] (F : PathFrame K A α)
variable [NumberField K] [SmoothCurve K A]

theorem continuous_gal [ProGalois] (j : ℕ) : Continuous (F.vertex j).gal :=
  F.b.continuous_gal ..

open Series

private theorem vertex_eq [Perfect] [CurveTopo] [ProGalois]
    [NumberField L] [Algebra K L] {B : Type} [CommRing B]
    [Algebra K B] [Algebra L B] [IsScalarTower K L B] [SmoothCurve L B]
    (h : K ≤ L) (G : PathFrame L B α)
    (f : A →ₐ[K] B) (e : Sol (algebraMap L ℂ) B ≃ₜ Sol (algebraMap K ℂ) A)
    (he : ∀ x a, e x a = x (f a))
    (hb : G.b = F.b.comapHomeo e) (hw : G.ω = fun i => omegaMapTo L f (F.ω i))
    (hx : e G.xc = F.xc) (hy : e G.yc = F.yc)
    (j : ℕ) :
    G.vertex j = (F.vertex j).baseChange h := by
  apply Vertex.ext
  · rw [vertex_P, hb, hw, F.b.compGL_comapHomeo F.basis f e he, hx, hy]
    rfl
  · apply MonoidHom.ext; intro τ
    let τ' := Subgroup.inclusion (GK_antitone h) τ
    have hp : G.b.push ZHat j F.b e G.xc G.yc = LinearMap.id := by
      rw [hb, F.b.comapHomeo_push]
    have := G.b.gal_natural j G.x G.y F.b F.x F.y f.toRingHom
      (f := (e : C(_, _))) he hx hy τ τ' rfl
    rw [hp, toMatrix_id, one_mul, mul_one] at this
    exact Units.ext this.symm

theorem vertex_baseChange [Perfect] [CurveTopo] [ProGalois]
    [NumberField L] (h : K ≤ L) (j : ℕ) :
    letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
    (F.baseChange h).vertex j = (F.vertex j).baseChange h := by
  let := (IntermediateField.inclusion h).toRingHom.toAlgebra
  let G : PathFrame L (L ⊗[K] A) α := F.baseChange h
  let e : Sol (algebraMap L ℂ) (L ⊗[K] A) ≃ₜ Sol (algebraMap K ℂ) A :=
    Sol.tensorHomeomorph
  let f : A →ₐ[K] (L ⊗[K] A) := Algebra.TensorProduct.includeRight
  refine F.vertex_eq h G f e (fun _ _ => rfl) rfl ?_
    (point_eq h F.x) (point_eq h F.y) j
  dsimp only [G, baseChange, f]

end PathFrame

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Actor_Series
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.inertiaCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCompactSpaceSubtypeMemValuationSubringIntegersOfProperSpace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.compactSpace_GK _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_empty _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_letter _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proPush _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_proLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.comparison_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.galMatrix_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_proLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPull_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_X _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_mul _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_pow _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_magnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_magnusImage_inv _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_mapImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.eval_expPoly _root_.OAI.NumberTheory.Transcendence.Curves.Series.exp_apply_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.exp_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.inverse_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_cons_cons _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_nil _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_pi_single _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.magnus_mem _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_labelGL _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.pos_of_aug_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.pos_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_id _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.aug_hol _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.hol_ordinary _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_coeff _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_residue _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_scaled _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.gauge_center _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.holonomySeries_app _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_refl _root_.OAI.NumberTheory.Transcendence.Curves.pathMatrix_deg _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.High.zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Z_c _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Z_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.aug_Δ _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.ia_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_bracket _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_delta _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.scale_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_c _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.circ_zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.merged_word
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Magnus-coordinate operations for the arithmetic Hoffman argument

We work mostly in principal units of the noncommutative series ring on
two letters. This file collects some substitution calculus, and proves
uniqueness and recovery of normalized conjugators.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic

open Curves Series Function

variable {R S : Type} [CommRing R] [CommRing S]

theorem runU_runU (a b : Bool → U R) (f : U R) :
    runU a (runU b f) = runU (fun i => runU a (b i)) f := by
  apply Subtype.ext
  rw [val_runU, val_runU, val_runU, ← AlgHom.comp_apply]
  apply DFunLike.congr_fun
  exact alg_ext_aug (by simp [val_runU]) (by simp)

theorem val_carry (φ : R →+* S) (f : U R) :
    (carry φ f).val = map φ f.val := rfl

theorem carry_inj {φ : R →+* S} (hφ : Injective φ) : Injective (carry φ) :=
  fun _ _ h => Subtype.ext (map_injective hφ (congrArg Subtype.val h))

theorem exists_carry (φ : R →+* S) (hφ : Injective φ) (f : U S)
    (h : ∀ w, f.val w ∈ Set.range φ) :
    ∃ g, carry φ g = f := by
  obtain ⟨g, hg⟩ := (exists_map_iff φ f.val).mpr h
  refine ⟨⟨g, show aug g = 1 from hφ ?_⟩, Subtype.ext hg⟩
  rw [← aug_map, hg, map_one]
  exact f.property

theorem carry_runU (φ : R →+* S) (a : Bool → U R) (f : U R) :
    carry φ (runU a f) = runU (fun i => carry φ (a i)) (carry φ f) := by
  apply Subtype.ext
  simp [val_carry, val_runU, send, map_subst]

@[simp] theorem carry_x (φ : R →+* S) (i : Bool) : carry φ (x i) = x i :=
  Subtype.ext (by simp [val_carry, x_val])

/-- Leading coefficient criterion also at infinite level. -/
theorem bijective_subst_words {R α β : Type*} [CommRing R] [Fintype α] [Finite β]
    (g : α → Words R β) (hg : ∀ i, aug (g i) = 0)
    (h : Bijective (Matrix.of fun j i => g i [j]).mulVec) :
    Bijective (subst g hg) := by
  have hb (n : ℕ) : Bijective (subst (fun i => cut n (g i)) (by simp [cut, hg])) := by
    apply bijective_subst
    intro hn
    have ht (j i) : cut n (g i) [j] = g i [j] := trunc_apply _ _ hn
    simpa only [ht]
  constructor
  · intro f f' he
    refine trunc_ext fun n hn => (hb n).1 ?_
    simpa only [cut, trunc_subst] using congrArg (trunc hn) he
  · intro f
    choose k hk using fun n => (hb n).2 (cut n f)
    have hc (m n : ℕ) (h : Bound.fin m ≤ Bound.fin n) (_ : Bound.fin n ≤ .top) :
        trunc h (k n) = k m := by
      apply (hb m).1
      rw [hk]
      simpa only [cut, trunc_subst, trunc_trunc] using congrArg (trunc h) (hk n)
    refine ⟨ofTrunc (fun n _ => k n), trunc_ext fun n hn => ?_⟩
    rw [trunc_subst, trunc_ofTrunc _ hc]
    exact hk n

namespace Leading

variable {a : Bool → U R} {t : R} (h : Leading a t)
include h

theorem run (f : U R) (j : Bool) :
    (runU a f).val [j] = t * f.val [j] := by
  rw [val_runU, send, subst_single]
  simp [h _, one_apply]

theorem bijective (ht : IsUnit t) : Bijective (runU a) := by
  have hb : Bijective (send a) := by
    apply bijective_subst_words
    convert (ht.smul_bijective (β := Bool → R)) using 1
    all_goals try with_reducible_and_instances rfl
    ext v j
    simp [Matrix.mulVec, dotProduct, h _, one_apply]
  constructor
  · intro f g he
    exact Subtype.ext (hb.1 (congrArg Subtype.val he))
  · intro f
    obtain ⟨g, hg⟩ := hb.2 f.val
    refine ⟨⟨g, show aug g = 1 from ?_⟩, Subtype.ext hg⟩
    rw [←aug_send a, hg]
    exact f.property

end Leading

/-! ## Coordinate projections -/

theorem carry_axis (φ : R →+* S) (i : Bool) (f : U R) :
    carry φ (axis i f) = axis i (carry φ f) := by
  simp [axis, carry_runU, mask, apply_ite]
  rfl

theorem axis_other {i j : Bool} (h : i ≠ j) (f : U R) :
    axis i (axis j f) = 1 := by
  rw [← map_one (axis i)]
  refine axis_eq _ _ _ ?_
  rintro (_|n)
  · exact (aug_principal (axis j f)).trans (aug_principal (1 : U R)).symm
  · rw [axis_val, ite_eq_right (fun e => h (e i (by simp)))]
    simp [List.replicate_succ, one_apply]

theorem ad_apply (d : U R) (a : PowS R) :
    ad d a = d.val * a * (d⁻¹).val :=
  rfl

@[simp] theorem aug_ad (d : U R) (a : PowS R) :
    aug (ad d a) = aug a := by
  rw [ad_apply, map_mul, map_mul, aug_principal, aug_principal]
  simp

theorem runU_conj (d : U R) (a : Bool → U R) (f : U R) :
    runU (fun i => d * a i * d⁻¹) f = d * runU a f * d⁻¹ := by
  apply Subtype.ext
  rw [val_runU]
  change send _ _ = ((ad d).comp (send a)) f.val
  apply DFunLike.congr_fun
  apply alg_ext_aug
  · intro i
    rw [send_X, AlgHom.comp_apply, send_X, map_sub, map_one, ad_apply]
    rfl
  · simp

/-- An intertwiner of two substitutions on `x i` works on the whole axis. -/
theorem intertwine_axis (a b : Bool → U R) (i : Bool) (d : U R)
    (h : d * a i = b i * d)
    (f : U R) (hf : axis i f = f) :
    d * runU a f = runU b f * d := by
  rw [← mul_inv_eq_iff_eq_mul, ← runU_conj, ←hf, axis, runU_runU, runU_runU]
  congr 2
  funext j
  unfold mask
  split
  · subst j; simp [h]
  · simp

theorem commute_axis (i : Bool) (f g : U R)
    (hf : axis i f = f) (hg : axis i g = g) : f * g = g * f := by
  have e : x i * f = f * x i := by
    simpa using intertwine_axis x x i (x i) rfl f hf
  simpa using intertwine_axis x x i f e.symm g hg

theorem Leading.dia {a : Bool → U R} {t : R} (h : Leading a t) : Leading (dia a) t := by
  intro i j
  rw [Arithmetic.dia, axis_val, h]
  by_cases e : i = j <;> simp [e]

namespace Solution

variable {b a : Bool → U R}

theorem of_inter (e : Bool → U R)
    (hint : ∀ i, b i * e i = a i * b i)
    (he : ∀ i, axis i (e i) = e i) (i : Bool) :
    dia a i = e i := by
  have h := congrArg (axis i) (hint i)
  rw [map_mul, map_mul, he,
    commute_axis i _ _ (axis_twice ..) (he i)] at h
  exact (mul_right_cancel h).symm

variable (h : Solution b a)
include h

theorem proj_other {i j : Bool} (hne : i ≠ j) : axis i (a j) = 1 := by
  have e := congrArg (axis i) (h.inter j)
  rw [map_mul, map_mul, dia, axis_other hne, mul_one] at e
  exact (mul_eq_right.mp e.symm)

theorem axis_run (i : Bool) (f : U R) :
    axis i (runU a f) = runU (dia a) (axis i f) := by
  rw [axis, runU_runU, runU_runU]
  congr 2
  funext j
  change axis i (a j) = runU _ (mask i j)
  by_cases e : i = j
  · simp [mask, e, dia]
  · simp [h.proj_other e, mask, Ne.symm e]

theorem axis_inter (i : Bool) (f : U R) (hf : axis i f = f) :
    b i * runU (dia a) f = runU a f * b i :=
  intertwine_axis _ _ _ _ (h.inter i) _ hf

theorem dia_comp (z : Bool → U R) (i : Bool) :
    dia (fun j => runU a (z j)) i = runU (dia a) (dia z i) :=
  h.axis_run i _

theorem comp {b' a' : Bool → U R} (h' : Solution b' a') :
    Solution (fun i => runU a (b' i) * b i) (fun i => runU a (a' i)) where
  norm i j k := by
    rw [map_mul, map_mul, h.norm i j k, h.axis_run, h.axis_run, h'.norm i j k]
  inter i := by
    rw [mul_assoc, h.dia_comp, h.axis_inter i (dia a' i) (axis_twice ..),
      ← mul_assoc, ← map_mul, h'.inter, map_mul, mul_assoc]

theorem of_carry {φ : S →+* R} (hφ : Injective φ)
    {b' a' : Bool → U S}
    (hb : ∀ i, carry φ (b' i) = b i)
    (ha : ∀ i, carry φ (a' i) = a i) :
    Solution b' a' where
  norm i j k := carry_inj hφ (by rw [carry_axis, carry_axis, hb, hb, h.norm i j k])
  inter i := carry_inj hφ (by rw [map_mul, map_mul, dia, carry_axis, hb, ha]; exact h.inter i)

omit h in
theorem one : Solution (fun _ => 1) (x (R := R)) where
  norm _ _ _ := rfl
  inter i := by simp [dia]

omit h in
private theorem reduced_rep (i : Bool) (n : ℕ) :
    (reduced b i).val (List.replicate n i) = (1 : PowS R) (List.replicate n i) := by
  rw [←axis_replicate, reduced, map_mul, map_inv, axis_twice, mul_inv_cancel]
  rfl

private theorem reduced_inter (i : Bool) :
    (reduced b i).val * (dia a i).val = (a i).val * (reduced b i).val := by
  have hcomm := commute_axis i (axis i (b i))⁻¹ (dia a i) (by simp) (axis_twice ..)
  exact congrArg Subtype.val (show reduced b i * dia a i = _ by
    rw [reduced, mul_assoc, hcomm, ←mul_assoc, h.inter, mul_assoc])

private theorem restore (i : Bool) :
    reduced b i * axis i (reduced b (!i)) = b i := by
  simp [reduced, axis_other (show i ≠ (!i) by simp), h.norm i (!i) i]

theorem unique {b' : Bool → U R} (h' : Solution b' a)
    (hu : ∀ i, IsUnit ((dia a i).val [i])) : b = b' := by
  have e (i : Bool) : reduced b i = reduced b' i :=
    Subtype.ext (Series.ext fun w _ =>
      intertwine_unique (h.reduced_inter i) (h'.reduced_inter i)
        (by simp) (hu i) w (by simp) (by intros; rw [reduced_rep, reduced_rep]))
  funext i
  rw [← h.restore i, ← h'.restore i, e, e]

theorem recover {T : Type*} [SetLike T R] [SubringClass T R] (M : T)
    (ha : ∀ i w, (a i).val w ∈ M)
    (hu : ∀ i, ∃ z ∈ M, (dia a i).val [i] * z = 1)
    (i : Bool) (w) : (b i).val w ∈ M := by
  have ax (j : Bool) (f : U R) (hf : ∀ l, f.val l ∈ M) (l) : (axis j f).val l ∈ M := by
    rw [axis_val]
    split
    · exact hf _
    · exact zero_mem _
  have hred (j l) : (reduced b j).val l ∈ M :=
    recover_ring M (h.reduced_inter j) (by simp) (ha j) (ax j _ (ha j)) (hu j)
      l (by simp) (by
        intros; rw [reduced_rep, one_apply]; split
        · exact one_mem _
        · exact zero_mem _)
  rw [←h.restore i]
  exact mul_mem_coeff M (hred i) (ax _ _ (hred (!i))) w

theorem descend {φ : S →+* R} (hφ : Injective φ)
    {a' : Bool → U S}
    (ha : ∀ i, carry φ (a' i) = a i)
    (hu : ∀ i, IsUnit ((dia a' i).val [i])) :
    ∃ b', Solution b' a' ∧ ∀ i, carry φ (b' i) = b i := by
  have hb (j : Bool) : ∃ g, carry φ g = b j := by
    apply exists_carry φ hφ
    refine h.recover φ.range ?_ ?_ j
    · intro i w
      rw [←ha, val_carry, map_apply]
      exact ⟨_, rfl⟩
    · intro i
      obtain ⟨z, hz⟩ := isUnit_iff_exists_inv.mp (hu i)
      refine ⟨φ z, ⟨_, rfl⟩, ?_⟩
      rw [dia, ←ha, ←carry_axis, val_carry, map_apply, ←map_mul]
      rw [dia] at hz
      rw [hz, map_one]
  choose b' hb' using hb
  exact ⟨_, h.of_carry hφ hb' ha, hb'⟩

end Solution

section

variable [TopologicalSpace R] [IsTopologicalRing R]

theorem continuous_runU (a : Bool → U R) : Continuous (runU a) := by
  apply continuous_induced_rng.mpr
  exact continuous_subst continuous_subtype_val continuous_const (by simp)

@[fun_prop] theorem continuous_axis (i : Bool) : Continuous (axis i (R := R)) :=
  continuous_runU _

variable [T2Space R] [CompactSpace R]

/-- Normalized solutions over compact rings vary continuously. -/
theorem solution_continuous {X : Type*} [TopologicalSpace X]
    {a b : X → Bool → U R} (h : ∀ s, Solution (b s) (a s))
    (hu : ∀ s i, IsUnit ((dia (a s) i).val [i]))
    (hc : Continuous a) : Continuous b := by
  let G : Set (X × (Bool → U R)) := {p | Solution p.2 (a p.1)}
  have hd : IsClosed G := by
    have e : G =
        (⋂ i, {p | p.2 i * dia (a p.1) i = a p.1 i * p.2 i}) ∩
        (⋂ i, ⋂ j, ⋂ k, {p | axis i (p.2 j) = axis i (p.2 k)}) := by
      ext p
      simp only [G, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun w => ⟨w.inter, w.norm⟩, fun w => ⟨w.1, w.2⟩⟩
    rw [e]
    unfold dia
    exact IsClosed.inter
      (isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop))
      (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_eq (by fun_prop) (by fun_prop))
  rw [continuous_iff_isClosed]
  intro s hs
  have e : b ⁻¹' s = Prod.fst '' (G ∩ Prod.snd ⁻¹' s) := by
    ext t
    refine ⟨fun ht => ⟨(t, b t), ⟨h t, ht⟩, rfl⟩, ?_⟩
    rintro ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
    change b t ∈ s
    rw [(h t).unique ht (hu t)]
    exact hy
  rw [e]
  exact isClosedMap_fst_of_compactSpace _ (hd.inter (hs.preimage continuous_snd))

end

theorem Solution.uncomp {b a b' z : Bool → U R} {t : R} (h : Solution b a)
    (h' : Solution b' (fun i => runU a (z i)))
    (hl : Leading a t) (ht : IsUnit t) :
    ∃ d, Solution d z ∧ ∀ i, b' i = runU a (d i) * b i := by
  choose d hd using fun i => (hl.bijective ht).2 (b' i * (b i)⁻¹)
  have e (i) : b' i = runU a (d i) * b i := by rw [hd, inv_mul_cancel_right]
  refine ⟨d, ⟨?_, ?_⟩, e⟩
  · intro i
    apply (hl.bijective ht).1
    apply mul_right_cancel (b := b i)
    rw [map_mul, map_mul, mul_assoc, ← h.axis_inter i (dia z i) (axis_twice ..),
      ← mul_assoc, ←e, mul_assoc (runU a (z i)), ←e, ← h.dia_comp]
    exact h'.inter i
  · intro i j k
    apply (hl.dia.bijective ht).1
    rw [← h.axis_run, ← h.axis_run, hd, hd]
    rw [map_mul, map_mul, map_inv, map_inv, h'.norm i j k, h.norm i j k]

theorem letter_mul (f g : U R) (j : Bool) :
    (f*g).val [j] = f.val [j] + g.val [j] := by
  rw [Submonoid.coe_mul, mul_single_letter]
  simp [add_comm]

theorem letter_inter {b y z : U R} (h : b * z = y * b) (j : Bool) :
    y.val [j] = z.val [j] := by
  have e := congrArg (fun v : U R => v.val [j]) h
  rw [letter_mul, letter_mul, add_comm] at e
  exact add_right_cancel e.symm

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Actor_Transfer
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_empty _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_letter _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proPush _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_proLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.comparison_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.galMatrix_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_proLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_magnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_magnusImage_inv _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_mapImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.eval_expPoly _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_cons_cons _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_nil _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_pi_single _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.magnus_mem _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_labelGL _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_id _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.aug_hol _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.hol_ordinary _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_coeff _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_residue _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_scaled _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.gauge_center _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.holonomySeries_app _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_refl _root_.OAI.NumberTheory.Transcendence.Curves.pathMatrix_deg _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.High.zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Z_c _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Z_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.aug_Δ _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.ia_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_bracket _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_delta _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.scale_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_c _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.merged_word
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Specializing the loop periods

We work with a partial specialization of complex numbers (via its graph).
Under a specialization of all the loop periods coming from a Betti
substitution, we show the torsor calculations are themselves integral
(over the Betti coefficient ring).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic

open Curves Series Function

namespace Graph

variable (g : Graph) {a a' b b' : ℂ}

theorem int (z : ℤ) : g.edge z z := by simpa using g.rat z

theorem uniq (h : g.edge a a') (k : g.edge a b') : a' = b' :=
  sub_eq_zero.mp (g.eq_zero (by
    rw [sub_eq_add_neg]; simpa using g.add h (g.neg k)))

theorem sum {ι : Type*} (s : Finset ι) {v w : ι → ℂ}
    (h : ∀ i, g.edge (v i) (w i)) : g.edge (∑ i ∈ s, v i) (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using g.zero
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact g.add (h i) ih

theorem pow (h : g.edge a a') (n : ℕ) : g.edge (a^n) (a'^n) := by
  induction n with
  | zero => simpa using g.one
  | succ n ih => rw [pow_succ, pow_succ]; exact g.mul ih h

open MvPolynomial in
theorem mv {ι : Type*} {v w : ι → ℂ}
    (h : ∀ i, g.edge (v i) (w i)) (p : MvPolynomial ι ℚ) :
    g.edge (aeval v p) (aeval w p) := by
  induction p using MvPolynomial.induction_on with
  | C q => simpa using g.rat q
  | add _ _ ih jh => simpa using g.add ih jh
  | mul_X _ i ih => simpa using g.mul ih (h i)

open MvPolynomial in
theorem exists_of_rel {ι : Type*} {v w : ι → ℂ}
    (h : ∀ p : MvPolynomial ι ℚ, aeval v p = 0 → aeval w p = 0) :
    ∃ g : Graph, ∀ i, g.edge (v i) (w i) := by
  refine ⟨⟨fun a b => ∃ p : MvPolynomial ι ℚ, aeval v p = a ∧ aeval w p = b,
    ?_, ?_, ?_, ?_⟩, fun i => ⟨MvPolynomial.X i, by simp⟩⟩
  · exact fun q => ⟨MvPolynomial.C q, by simp⟩
  · rintro _ _ _ _ ⟨p, rfl, rfl⟩ ⟨q, rfl, rfl⟩
    exact ⟨p+q, by simp⟩
  · rintro _ _ _ _ ⟨p, rfl, rfl⟩ ⟨q, rfl, rfl⟩
    exact ⟨p*q, by simp⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact h p hp

theorem to_frac (h : g.edge a b) : g.frac.edge a b :=
  ⟨1, 1, g.one, one_ne_zero, by simpa⟩

theorem inv_frac (h : g.edge a b) (ha : a ≠ 0) (hb : b ≠ 0) :
    g.frac.edge a⁻¹ b⁻¹ :=
  ⟨a, b, h, hb, by rw [mul_inv_cancel₀ ha, mul_inv_cancel₀ hb]; exact g.one⟩

open scoped ComplexConjugate

namespace Twin

variable {g} {F F' H H' : U ℂ}

theorem uniq (h : g.Twin F F') (k : g.Twin F H') : F' = H' :=
  Subtype.ext (Series.ext fun w _ => g.uniq (h w) (k w))

theorem mul (h : g.Twin F F') (k : g.Twin H H') : g.Twin (F*H) (F'*H') := by
  intro w
  rw [Submonoid.coe_mul, Submonoid.coe_mul, mul_apply _ _ (by simp), mul_apply _ _ (by simp)]
  exact g.sum _ fun _ => g.mul (h _) (k _)

theorem proj (h : g.Twin F F') (i : Bool) : g.Twin (axis i F) (axis i F') := by
  intro w
  rw [axis_val, axis_val]
  split
  · exact h _
  · exact g.zero

end Twin

theorem first_injective : Injective g.first := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨⟨x, y⟩, h⟩ (e : x = 0)
  subst x
  exact Subtype.ext (Prod.ext rfl (g.eq_zero h))

theorem mem_first (h : g.edge a b) : a ∈ g.first.range :=
  ⟨⟨(a, b), h⟩, rfl⟩

theorem twin_of_carry (f : U g.pairs) :
    g.Twin (carry g.first f) (carry g.second f) := by
  intro w
  rw [val_carry, val_carry, map_apply, map_apply]
  exact (f.val w).property

theorem Twin.inv {g : Graph} {F F' : U ℂ} (h : g.Twin F F') : g.Twin F⁻¹ F'⁻¹ := by
  obtain ⟨f, rfl⟩ := exists_carry g.first g.first_injective F (fun w => g.mem_first (h w))
  rw [h.uniq (g.twin_of_carry f), ← map_inv, ← map_inv]
  exact g.twin_of_carry _

/-- A normalized solution also specializes under a specialization of
the original series (assuming leading terms invertible in the graph). -/
theorem specialize {z y y' : Bool → U ℂ} (h : Solution z y)
    (hy : ∀ i, g.Twin (y i) (y' i))
    (hu : ∀ i, ∃ w w', g.edge w w' ∧ (dia y i).val [i] * w = 1) :
    ∃ z', Solution z' y' ∧ ∀ i, g.Twin (z i) (z' i) := by
  have ex (j) : ∃ f, g.Twin (z j) f := by
    obtain ⟨f, e⟩ := exists_carry g.first g.first_injective (z j) (h.recover g.first.range
      (fun i w => g.mem_first (hy i w))
      (fun i => let ⟨_, _, a, b⟩ := hu i; ⟨_, g.mem_first a, b⟩) j)
    rw [← e]
    exact ⟨_, g.twin_of_carry f⟩
  choose z' hz using ex
  refine ⟨z', ⟨?_, ?_⟩, hz⟩
  · intro i
    have e : g.Twin (z i * dia y i) (z' i * dia y' i) :=
      (hz i).mul ((hy i).proj i)
    rw [h.inter] at e
    exact e.uniq ((hy i).mul (hz i))
  · intro i j k
    have e := (hz j).proj i
    rw [h.norm i j k] at e
    exact e.uniq ((hz k).proj i)

end Graph

/-! ## Transfer calculation -/

theorem circ_leading (t : ℂ) : Leading (circ t) t := by
  intro i j
  simp [circ, exp_apply_singleton, X_apply]

theorem circ_add (t v : ℂ) (i : Bool) :
    circ (t+v) i = circ t i * circ v i := by
  apply Subtype.ext
  simp only [circ, add_smul]
  exact exp_add (((Commute.refl _).smul_left t).smul_right v)

theorem circ_axis (t : ℂ) (i : Bool) : axis i (circ t i) = circ t i := by
  apply Subtype.ext
  simp [axis, val_runU, send, circ, subst_exp, mask, x_val]

theorem circ_int (n : ℤ) (t : ℂ) (i : Bool) :
    circ (n*t) i = circ t i ^ n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [Int.cast_add, Int.cast_one, add_mul, one_mul, circ_add, ih, zpow_add_one]
  | pred n ih =>
    rw [zpow_sub_one, ←ih, eq_mul_inv_iff_mul_eq, ←circ_add]; congr 2
    push_cast
    ring

theorem Graph.circ_twin (g : Graph) {t u : ℂ} (h : g.edge t u) (i : Bool) :
    g.Twin (circ t i) (circ u i) := by
  intro w
  simp only [circ, Series.exp, univariate_smul_X_apply]
  split
  · exact g.mul (g.rat _) (g.pow h _)
  · exact g.zero

namespace LoopModel

variable (m : LoopModel)

theorem diag (i : Bool) : dia m.L i = circ m.t i :=
  Solution.of_inter _ m.inter (circ_axis _) i

theorem solution : Solution m.B m.L where
  inter i := by rw [diag, m.inter]
  norm := m.norm

theorem leading : Leading m.L m.t := by
  intro i j
  rw [letter_inter (m.inter i), circ_leading _ i]

theorem bijective : Bijective (runU m.L) :=
  m.leading.bijective (isUnit_iff_ne_zero.mpr m.nz)

@[simp] theorem aug_psi (f) : aug (m.psi f) = aug f := by simp [psi]

theorem val_psiU (f : U ℂ) : (m.psiU f).val = m.psi f.val := by
  rw [psi, AlgHom.comp_apply, ad_apply, inv_inv]
  rfl

theorem psiU_eq_one (f : U ℂ) (h : m.psiU f = 1) : f = 1 := by
  rw [psiU, mul_assoc, inv_mul_eq_one] at h
  apply m.bijective.1
  rw [map_one]
  exact mul_eq_right.mp h.symm

theorem psiU_false : m.psiU (x false) = circ m.t false := by
  rw [psiU, runU_x, mul_assoc, ←m.inter, inv_mul_cancel_left]

theorem psiU_true :
    m.A * m.psiU (x true) = circ m.t true * m.A := by
  rw [A, psiU, runU_x]
  apply mul_left_cancel (a := m.B true)
  simp only [←mul_assoc, mul_inv_cancel, one_mul]
  rw [m.inter, mul_inv_cancel_right]

variable {R : Type} [CommRing R]

namespace Switch

variable {m} {e : R →+* ℂ} {g : Graph} {c : R} {z : Bool → U R}
variable (s : m.Switch e g c z)
include s

theorem diag_shift (i : Bool) :
    runU (dia m.L) (carry e (dia z i)) = circ (e c * m.t) i := by
  change runU _ (carry e (axis i (z i))) = _
  rw [carry_axis, ← m.solution.axis_run]
  have h := (s.loop i).proj i
  change g.Twin (dia m.L i) _ at h
  rw [m.diag] at h
  exact h.uniq (g.circ_twin s.t i)

theorem diag_letter (i : Bool) :
    (dia z i).val [i] = c := by
  have h := congrArg (fun f : U ℂ => f.val [i]) (s.diag_shift i)
  rw [m.leading.dia.run, val_carry, map_apply, circ_leading _ i, ite_eq_left rfl,
    mul_comm (e c)] at h
  exact s.inj (mul_left_cancel₀ m.nz h)

theorem diag_unit (i : Bool) : IsUnit ((dia z i).val [i]) := by
  rw [s.diag_letter]
  exact s.unit

/-- If the cyclotomic value is an ordinary integer, the diagonal
projection is the corresponding power. -/
theorem diag_int (n : ℤ) (hn : c = n) (i : Bool) :
    dia z i = x i ^ n := by
  apply carry_inj s.inj
  apply (m.leading.dia.bijective (isUnit_iff_ne_zero.mpr m.nz)).1
  rw [s.diag_shift, map_zpow, carry_x, map_zpow, runU_x, m.diag, hn, map_intCast, circ_int]

/-- Solve for the two Betti displacement series integral over the
specified coefficient ring. -/
theorem displacement :
    ∃ d : Bool → U R, Solution d z ∧
      g.Twin m.A (m.A * m.psiU (carry e ((d true)⁻¹ * d false))) := by
  obtain ⟨b', hb', ht⟩ := g.specialize m.solution s.loop (fun i =>
    ⟨_, _, s.ti, by rw [m.diag, circ_leading _ i, ite_eq_left rfl, mul_inv_cancel₀ m.nz]⟩)
  obtain ⟨d', hd', hb⟩ := m.solution.uncomp (z := fun i => carry e (z i))
    hb' m.leading (isUnit_iff_ne_zero.mpr m.nz)
  obtain ⟨d, hd, hdd⟩ := hd'.descend (a' := z) s.inj (fun i => rfl) s.diag_unit
  refine ⟨d, hd, ?_⟩
  have h := (ht true).inv.mul (ht false)
  rw [hb, hb] at h
  rw [psiU, map_mul, map_inv, hdd, hdd, map_mul, map_inv, A]
  simp only [mul_inv_rev, mul_assoc, mul_inv_cancel_left] at h ⊢
  exact h

end Switch


open scoped ComplexConjugate

/-- Produce the arithmetic Hoffman input from transfer on loops. -/
theorem actor
    (period_m : m.t = period) (kz : IsKZ m.A.val)
    (real : ∀ w, conj (m.A.val w) = m.A.val w)
    {Γ : Type} [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ]
    (e : ℤ_[2] →+* ℂ) (χ : Γ →* ℤ_[2]) (hχ : Continuous χ)
    (c g : Γ) (hc : χ c = -1) (hg : χ g = 5)
    (z : Γ → Bool → U ℤ_[2]) (cont : Continuous z)
    (zone : z 1 = x)
    (zmul : ∀ s t, z (s*t) = fun i => runU (z s) (z t i))
    (hswitch : ∀ s, ∃ G : Graph,
      m.Switch e G (χ s) (z s) ∧ (s = c → G.Conjugates)) :
    ActorAssembly := by
  choose G hs hconj using hswitch
  choose d hd ht using fun s => (hs s).displacement
  have hu s := (hs s).diag_unit
  have cont_d : Continuous d := solution_continuous hd hu cont
  have done : d 1 = fun _ => 1 := (hd 1).unique (by rw [zone]; exact .one) (hu 1)
  have dmul (s t) : d (s*t) = fun i => runU (z s) (d t i) * d s i :=
    (hd _).unique (by rw [zmul]; exact (hd s).comp (hd t)) (hu (s*t))
  let h (s) := (d s true)⁻¹ * d s false
  have hc' : h c = 1 := by
    have eq : (G c).Twin m.A m.A := by
      intro w
      simpa [real] using hconj c rfl (m.A.val w)
    apply carry_inj (hs c).inj
    rw [map_one]
    exact m.psiU_eq_one _ (mul_eq_left.mp ((ht c).uniq eq))
  let φ (s) := (ad (d s false)⁻¹).comp (send (z s))
  let f (s) (u) := (d s false)⁻¹ * runU (z s) u * d s false
  have fval s u : φ s u.val = (f s u).val := by
    unfold φ
    rw [AlgHom.comp_apply, ad_apply, inv_inv]
    rfl
  have ff s : f s (x false) = dia (z s) false := by
    unfold f
    rw [runU_x, mul_assoc, ←(hd s).inter, inv_mul_cancel_left]
  have ft s : h s * f s (x true) = dia (z s) true * h s := by
    unfold h f
    rw [runU_x]
    apply mul_left_cancel (a := d s true)
    rw [←mul_assoc (d s true) (dia _ _), (hd s).inter]
    simp [mul_assoc]
  have fc i : f c (x i) = (x i)⁻¹ := by
    have fdiag : f c (x i) = dia (z c) i := by
      cases i
      · exact ff c
      · simpa [hc'] using ft c
    rw [fdiag, (hs c).diag_int (-1) (by simpa), zpow_neg, zpow_one]
  have p s (n : ℕ) (hn : χ s = n) :
      φ s (1 + X false) = (1 + X false)^n ∧
        (h s).val * φ s (1 + X true) = (1 + X true)^n * (h s).val := by
    have e' (i) : dia (z s) i = x i ^ n := by
      simpa using (hs s).diag_int n (by simpa) i
    constructor
    · rw [← x_val, fval, ff, e']
      rfl
    · rw [← x_val, fval]
      exact congrArg Subtype.val ((ft s).trans (by rw [e']))
  refine ⟨m.A.val, Γ, inferInstance, inferInstance, ⟨{
    kz := kz
    compact := inferInstance
    ι := e
    injective := (hs c).inj
    χ := χ
    c := c
    g := g
    χ_c := hc
    χ_g := hg
    continuous_χ := hχ
    h := fun s => (h s).val
    φ := φ
    aug_h := fun s => aug_principal _
    h_one := by simp [h, done]
    h_c := by rw [hc']; rfl
    aug_φ := by simp [φ]
    ψ := m.psi
    aug_ψ := m.aug_psi
    ψ_X := by
      rw [← x_val, ← val_psiU, psiU_false, ← period_m]
      rfl
    ψ_Y := by
      rw [← x_val, ← val_psiU, ← period_m]
      exact congrArg Subtype.val m.psiU_true
    φ_ker := fun {s} ks => by simpa using p s 1 (by simpa)
    φ_g := p g 5 (by simpa)
    φ_c := fun i => by
      rw [← x_val, fval, fc]
      exact congrArg Subtype.val (mul_inv_cancel (x i))
    continuous_h := ?_
    h_mul := ?_
    transfer := ?_
  }⟩⟩
  · intro w
    have : Continuous h := by unfold h; fun_prop
    exact (continuous_get w).comp this.subtype_val
  · intro s t
    rw [fval]
    have e' : h (s*t) = h s * f s (h t) := by
      simp [h, dmul, f, mul_assoc]
    exact congrArg Subtype.val e'
  · intro s p
    rw [←period_m, ←val_carry, ←val_psiU]
    intro hp
    apply (G s).eq_zero
    rw [←hp]
    apply (G s).mv
    rintro (_|w)
    · exact (hs s).t
    · exact ht s w

end LoopModel

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_LoopD_Qual
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.algebraIntegers _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsProbabilityMeasureGQHaarGQ _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.Drive.instSubsingletonVertexOfIsEmpty _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Qualitative de Rham stability, drive version

This is the analogue of D needed for the second paper; also used for
qualitative results related to papers 3, 4. It holds for the drive comparison
matrix directly. This interface is deliberately independent of motives,
algebraic groups, Hodge theory and of specific constructions of drives.
-/

section

namespace OAI.NumberTheory.Transcendence.LoopD

open Matrix MvPolynomial

theorem DQual.rat (d : DQual) {K : IntermediateField ℚ ℂ} [NumberField K] {ι : Type}
    [DecidableEq ι] [Fintype ι] (V : Drive.Vertex K ι)
    (h : V.Ready False) (hc : Continuous V.gal)
    (f : MvPolynomial (ι × ι) ℚ) (hf : aeval (fun i => V.P.val i.1 i.2) f = 0)
    (p : Nat.Primes) (e : ℤ_[p.val] →+* ℂ) (σ : GK K) :
    aeval (fun i =>
      (V.P * GeneralLinearGroup.map (e.comp (ZHat.proj p)) (V.gal σ)).val i.1 i.2) f = 0 := by
  rw [← aeval_map_algebraMap K] at hf ⊢
  exact d V h hc _ hf p e σ

end OAI.NumberTheory.Transcendence.LoopD
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_DenseNF
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Can always take dense extensions (e.g., adjoining i). -/

noncomputable section

namespace OAI.NumberTheory.Transcendence

open Complex

theorem dense_of_I_mem {K : IntermediateField ℚ ℂ} (h : I ∈ K) : Dense (K : Set ℂ) := by
  have hxy (x y : ℝ) : (x : ℂ) + y * I ∈ closure (K : Set ℂ) := by
    induction x using (Rat.denseRange_cast (𝕜 := ℝ)).induction_on with
    | hp => exact isClosed_closure.preimage (by fun_prop)
    | ih x =>
      induction y using (Rat.denseRange_cast (𝕜 := ℝ)).induction_on with
      | hp => exact isClosed_closure.preimage (by fun_prop)
      | ih y =>
        simp only [ofReal_ratCast]
        apply subset_closure
        exact K.add_mem (K.algebraMap_mem x) (K.mul_mem (K.algebraMap_mem y) h)
  intro z
  simpa using hxy z.re z.im

open IntermediateField

end OAI.NumberTheory.Transcendence
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Actor_Reflection
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Emb.Stage.instNumberFieldSubtypeMemIntermediateFieldRatField _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instCompleteSpaceCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsProbabilityMeasureGQHaarGQ _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.coe_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.repr_self _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.Carrier.rebase_loop _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.mem_words_zero _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.rebase_refl _root_.OAI.NumberTheory.Transcendence.Curves.Line.algebraMap_mem_Bdd _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.poly_algebraMap _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_ofSheaf _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.eval_expPoly _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_cons_cons _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_nil _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_pi_single _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_id _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.aug_hol _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.hol_ordinary _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_coeff _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_residue _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_scaled _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.gauge_center _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.pathMatrix_deg _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.High.zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.aug_Δ _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_bracket _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_delta _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.scale_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_c _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.merged_word _root_.OAI.NumberTheory.Transcendence.Mobile.family_label _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_left _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_right _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Complex conjugation and extending specialization to the full group

Path frames admit a direct reflection compatibility: complex conjugation
in the profinite Galois action is integral and realizes actual conjugation
on the periods. This lets us use transfer over a dense quadratic extension
to get specializations for all Galois elements over ℚ.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open scoped ComplexConjugate

namespace Curves

theorem bar_apply (z : ℂ) : barGal z = conj z := rfl

section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
variable {ι κ : k →+* ℂ} (e : ∀ a, conj (ι a) = κ a)

variable {x y : Sol ι A}

theorem ProPath.GalRel.reflect (p : ProPath x y) :
    ProPath.GalRel barGal p (p.map (reflectSol e)) := by
  refine ⟨fun _ => rfl, fun _ => rfl, fun B u u' h => ?_⟩
  let v : B.Fiber (reflectSol e y) :=
    Sol.conj barGal (fun _ => rfl) (B.tr p u)
  suffices k : B.tr (p.map (reflectSol e)) u' = v from k.symm ▸ fun _ => rfl
  obtain ⟨q, hq⟩ := (B.tr_eq_iff p u _).mp rfl
  refine (B.tr_eq_iff ..).mpr ⟨(q.map (reflectSol e)).cast (Sol.ext fun a => (h a).symm)
    (Sol.ext fun _ => rfl), ?_⟩
  erw [ProPath.map_cast, ← ProPath.map_comp, ProPath.map_congr q
    (f := (B.proj κ).comp (reflectSol e))
    (g := (reflectSol e).comp (B.proj ι)) (fun z => Sol.ext fun _ => rfl),
    ProPath.map_comp, hq, ProPath.map_cast, ProPath.cast_cast, ProPath.cast_cast]

open Analytic KaehlerDifferential

variable {p : ℂ → Sol ι A} {z : ℂ}

open Filter Topology in
theorem reflect_hol (hp : HolAt p z) :
    HolAt (fun w => reflectSol e (p (conj w))) (conj z) := by
  apply Sol.regAt_iff.mpr
  have h : ∀ᶠ y in 𝓝 (conj z), HolAt p (conj y) :=
    (show Tendsto conj (𝓝 (conj z)) (𝓝 z) by
      simpa using Complex.continuous_conj.tendsto (conj z)).eventually hp.eventually
  filter_upwards [eventually_eventually_nhds.mpr h] with y hy a
  apply holAt_of_analyticAt
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [hy] with w hw
  simpa only [starRingEnd_self_apply] using! (analytic_eval hw a).differentiableAt.conj_conj

theorem reflect_eval (hp : HolAt p z) (ω : Ω[A⁄k]) :
    (oneForm κ ω).eval (fun w => reflectSol e (p (conj w))) (conj z) =
    conj ((oneForm ι ω).eval p z) := by
  induction ω using differential_induction with
  | d a =>
    rw [oneForm_eval_D _ (reflect_hol e hp), oneForm_eval_D _ hp]
    exact (analytic_eval hp a).differentiableAt.hasDerivAt.conj_conj.deriv
  | add _ _ ih jh => simp [ih, jh]
  | smul a _ ih => simp [oneForm_eval_smul, ih]

variable [IsAnalyticCurve (Sol ι A)] [IsAnalyticCurve (Sol κ A)]

theorem reflect_integral (l : List Ω[A⁄k]) (γ : πpath x y) :
    conj (iteratedIntegral (γ.map (reflectSol e)) (l.map (oneForm κ))) =
    iteratedIntegral γ (l.map (oneForm ι)) := by
  induction l generalizing y with
  | nil => simp
  | cons ω l ih =>
    rw [List.map_cons, List.map_cons]
    refine PathFn.unique
      (fun _ δ => conj (iteratedIntegral (δ.map (reflectSol e))
        (oneForm κ ω :: l.map (oneForm κ))))
      (fun _ δ => iteratedIntegral δ (oneForm ι ω :: l.map (oneForm ι)))
      (by simp) ?_ γ
    intro y δ
    refine ⟨_, ?_, iteratedIntegral_deriv_cons ..⟩
    obtain ⟨g, ⟨U, hU, h⟩, hd⟩ :=
      iteratedIntegral_deriv_cons (δ.map (reflectSol e)) (oneForm κ ω) (l.map (oneForm κ))
    refine ⟨fun z => conj (g (reflectSol e z)), ⟨_, (reflectSol e).continuous.continuousAt.preimage_mem_nhds hU, ?_⟩, ?_⟩
    · intro z p hp
      beta_reduce
      rw [πpath.map_trans]
      exact congrArg conj (h (p.map (reflectSol e).continuous) hp)
    · intro p z hy hp
      have h' := (hd (by simp [hy]) (reflect_hol e hp)).conj_conj
      simpa [Function.comp_def, reflect_eval e hp, ih] using h'

end

open KaehlerDifferential Matrix Series

attribute [local instance] analyticCurve

/-- Betti matrix for complex conjugation is integral and realizes
the period comparison reflection, also when moving embeddings. -/
theorem reflect_matrix
    [CurveTopo] [Perfect] [ProGalois]
    {k A : Type} [Field k] [CommRing A] [Algebra k A] [SmoothCurve k A]
    {ι κ : k →+* ℂ}
    {α : Type} [Finite α] [DecidableEq α]
    (b : PathBasis (Sol ι A) α) (b' : PathBasis (Sol κ A) α)
    {ω : α → Ω[A⁄k]} (h : IsFormBasis ω)
    {x y : Sol ι A} {x' y' : Sol κ A}
    (hx : Sol.Conj barGal x x') (hy : Sol.Conj barGal y y') (n : ℕ) :
    ∃ Z : Matrix (Word α n) (Word α n) ℤ,
      (b.galMatrix n b' x y x' y' barGal).val = Z.map (Int.castRingHom _) ∧
      (b.compGL ω n x y).val.map conj = (b'.compGL ω n x' y').val * Z.map (Int.castRingHom _) := by
  have e : ∀ a, conj (ι a) = κ a := hx.base
  have ex : reflectSol e x = x' := Sol.ext hx
  have ey : reflectSol e y = y' := Sol.ext hy
  subst x' y'
  let Z := toMatrix (b.push ℤ n b' (reflectSol e) x y)
  have mapZ (R : Type) [CommRing R] :
      Z.map (Int.castRingHom R) = toMatrix (b.push R n b' (reflectSol e) x y) :=
    (toMatrix_map_iff ..).mpr (fun _ => b.map_push ..)
  refine ⟨Z, ?_, ?_⟩ <;> rw [mapZ] <;> apply b.matrix_ext x y
  · intro p
    rw [toMatrix_mulVec, b.push_betti]
    simpa using b.galMatrix_proBetti n b' (.reflect e (ProPath.of p))
  · intro p
    have he : conj ∘ (b.betti ℂ n p).coeff = (b.betti ℂ n p).coeff :=
      by rw [show conj ∘ _ = (Series.map conj (b.betti ℂ n p)).coeff from
          funext (fun i => by simp only [Function.comp_apply, coeff_eq, Series.map_apply]), b.map_betti]
    funext w
    rw [←mulVec_mulVec, toMatrix_mulVec, b.push_betti, b'.compGL_betti h,
      ←he, ←RingHom.map_mulVec, b.compGL_betti h,
      regularHolonomy_coeff, regularHolonomy_coeff,
      regularWord, regularWord, ←reflect_integral e _ p, starRingEnd_self_apply]

end Curves

namespace MixedTate.Hoffman.Arithmetic

open Curves Drive Matrix

open Arith.Local

variable {K : IntermediateField ℚ ℂ}
variable {ι ι' : Type} [DecidableEq ι] [Fintype ι] [DecidableEq ι'] [Fintype ι']

theorem arrows_joint [NumberField K] [Drive.Closure]
    (V : Vertex K ι) (V' : Vertex K ι')
    (h : V.Ready False) (h' : V'.Ready False)
    (hc : Continuous V.gal) (hc' : Continuous V'.gal)
    (d : LoopD.DQual) (s : GK K) :
    ∃ G, Arrows V s G ∧ Arrows V' s G := by
  obtain ⟨G, hG⟩ := Graph.exists_of_rel (fun p hp => d.rat (V.sum V') (h.sum h')
    (Vertex.continuous_gal_sum hc hc') p hp two emb s)
  have ha : Arrows (V.sum V') s G := fun i j => hG (i, j)
  unfold Arrows at ha
  rw [Vertex.sum_P, Vertex.sum_galC, ←map_mul] at ha
  exact ⟨G, fun i j => ha (.inl i) (.inl j), fun i j => ha (.inr i) (.inr j)⟩

theorem Reflects.bar_right {V : Vertex Q ι} (r : Reflects V)
    {s : Gamma} {G : Graph} (h : Arrows V s G) :
    Arrows V (s * bar) G.preStar := by
  intro i j
  rw [map_mul, ←mul_assoc]
  change G.edge (conj _) _
  rw [show conj _ = _ from r.1 i j]
  rw [Units.val_mul, Units.val_mul]
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine G.sum _ fun k => G.mul (h i k) ?_
  obtain ⟨z, hz⟩ := r.2 k j
  rw [hz]
  exact G.int z

theorem reflects_frame [CurveTopo] [Perfect] [ProGalois]
    {A : Type} [CommRing A] [Algebra Q A] [SmoothCurve Q A]
    {α : Type} [Finite α] [DecidableEq α] (F : PathFrame Q A α) (n : ℕ) :
    Reflects (F.vertex n) := by
  obtain ⟨Z, hg, hp⟩ := reflect_matrix F.b F.b F.basis
    (F.x.conj_extend_fixed bar.property) (F.y.conj_extend_fixed bar.property) n
  have h : ((F.vertex n).galC two bar).val = Z.map (Int.castRingHom _) := by
    ext
    rw [Vertex.galC_apply, GeneralLinearGroup.map_apply, PathFrame.vertex_gal,
      PathBasis.gal_apply (σ := barGal) _ _ _ _ _ rfl, hg]
    simp
  refine ⟨fun i j => ?_, fun i j => ⟨Z i j, by rw [h]; rfl⟩⟩
  rw [Units.val_mul, h]
  exact congrFun (congrFun hp i) j

theorem primed_cover [CurveTopo] [Perfect] [ProGalois] [CoverReady False]
    {L : Line Q} (A : Cover L) {α : Type} [Finite α] [DecidableEq α]
    (F : PathFrame Q A α) (n : ℕ) :
    Primed (F.vertex n) where
  reflection := reflects_frame F n
  cont := F.continuous_gal n
  dense_ready K _ hK := by
    have h : Q ≤ K := bot_le
    let := (IntermediateField.inclusion h).toRingHom.toAlgebra
    rw [←PathFrame.vertex_baseChange]
    exact CoverReady.ready hK (A.tensor K) (F.baseChange h) n

private theorem primed_dense [Drive.Closure] [NumberField K] (hK : Dense (K : Set ℂ))
    {V : Vertex Q ι} {V' : Vertex Q ι'} (h : Primed V) (h' : Primed V')
    (d : LoopD.DQual) {s : Gamma} (hs : s.val ∈ GK K) :
    ∃ G, Arrows V s G ∧ Arrows V' s G :=
  arrows_joint _ _ (h.dense_ready K hK) (h'.dense_ready K hK)
    (Vertex.continuous_gal_baseChange h.cont _) (Vertex.continuous_gal_baseChange h'.cont _)
    d ⟨s.val, hs⟩

open IntermediateField Complex in
theorem primed_transfer [Drive.Closure]
    {V : Vertex Q ι} {V' : Vertex Q ι'} (h : Primed V) (h' : Primed V')
    (d : LoopD.DQual) (s : Gamma) :
    ∃ G, Arrows V s G ∧ Arrows V' s G ∧ (s = bar → G.Conjugates) := by
  by_cases e : s = bar
  · subst s
    exact ⟨_, h.reflection.1, h'.reflection.1, fun _ _ => rfl⟩
  suffices ∃ G, Arrows V s G ∧ Arrows V' s G by simpa [e]
  obtain ⟨u, hu⟩ := galRes_surjective s.val
  let L := ℚ⟮I⟯
  have : NumberField L := by
    have : FiniteDimensional ℚ L := adjoin.finiteDimensional (by
      apply IsIntegral.of_pow (n := 2) (by decide)
      rw [I_sq]
      exact isIntegral_one.neg)
    exact NumberField.of_module_finite ℚ _
  have hd : Dense (L : Set ℂ) := dense_of_I_mem (mem_adjoin_simple_self _ _)
  have mem (v : Gal(ℂ/ℚ)) (hv : v I = I) : galRes v ∈ GK L := by
    have ev : v.toAlgHom.comp L.val = L.val := by
      apply adjoin_algHom_ext
      simpa using hv
    rw [galRes_mem_GK]
    exact fun x hx => DFunLike.congr_fun ev ⟨x, hx⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show u I ^ 2 = I ^ 2 by rw [←map_pow, I_sq]; simp)
    with eu|eu
  · exact primed_dense hd h h' d (hu ▸ mem u eu)
  · have he : (s*bar⁻¹ : Gamma).val ∈ GK L := by
      change s.val * (galRes barGal)⁻¹ ∈ _
      rw [← hu, ← map_inv, ← map_mul]
      apply mem
      have ei : barGal⁻¹ I = -I := by
        apply barGal.injective
        rw [show barGal (barGal⁻¹ I) = I from barGal.apply_symm_apply _, bar_apply, map_neg, conj_I, neg_neg]
      change u (barGal⁻¹ I) = I
      rw [ei, map_neg, eu, neg_neg]
    obtain ⟨G, hG, hG'⟩ := primed_dense hd h h' d he
    rw [← inv_mul_cancel_right s bar]
    exact ⟨_, h.reflection.bar_right hG, h'.reflection.bar_right hG'⟩

variable [CurveTopo] [Perfect] [ProGalois] [FreeLine] [Drive.Closure] [CoverReady False]

omit [Drive.Closure] in
private theorem tate_vertex :
    ∃ V : Vertex Q (Word Unit 1), Primed V ∧
      ∀ (s : Gamma) (G : Graph), Arrows V s G →
        G.edge period (emb (cyclo s) * period) := by
  let L : PadicLogarithms.LogData Q Unit := {
    alpha := fun _ => 1
    mem := fun _ => Q.one_mem
    ell := fun _ => 0
    exp_ell := by simp
  }
  obtain ⟨F, -, -, -, hp, hg⟩ := GM.exists_frame L () (by intro; rfl)
  refine ⟨F.vertex 1, primed_cover (Cover.unit (GM.line Q)) F 1, ?_⟩
  intro s G h
  have cyc : ZHat.proj two (((F.vertex 1).gal s).val GM.letter GM.letter) = cyclo s := by
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    change _ = PadicInt.toZModPow n (cycQ 2 s.val).val
    erw [← RingHom.comp_apply, ZHat.eq_mod (2^n) ((PadicInt.toZModPow n).comp (ZHat.proj two)), cycQ_toZModPow]
    erw [← GeneralLinearGroup.map_apply, hg]
    simp
  have edge := h GM.letter GM.letter
  rw [hp, Units.val_mul, mul_apply, Finset.sum_eq_single GM.letter] at edge
  · rw [GM.matrix_apply, Vertex.galC_apply, GeneralLinearGroup.map_apply, RingHom.comp_apply, cyc,
      mul_comm] at edge
    exact edge
  · intro i _ hi
    cases i using GM.casesWord
    · exact absurd rfl hi
    · simp [GM.matrix_apply, L]
  · simp

omit [CurveTopo] [Perfect] [ProGalois] [FreeLine] [Drive.Closure] [CoverReady False] in
theorem emb_injective : Function.Injective emb := stdEmbInt_injective _

theorem scaling (d : LoopD.DQual) : Nonempty Scaling := by
  obtain ⟨T, p, tate⟩ := tate_vertex
  refine ⟨⟨cyclo, ?_, ?_, ?_, ?_⟩⟩
  · exact Units.continuous_val.comp ((continuous_cycQ 2).comp continuous_subtype_val)
  · have e : conj period = emb (cyclo bar) * period :=
      tate bar Graph.starGraph p.reflection.1
    apply emb_injective
    apply mul_right_cancel₀ (show period ≠ 0 from tatePeriod_ne_zero)
    rw [← e]
    simp [period, map_ofNat]
  · -- as in Arith.Local.KW
    have h : IsUnit ((5 : ℕ) : ℤ_[2]) :=
      PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr (by decide))
    obtain ⟨s, hs⟩ := cycQ_surjective 2 h.unit
    refine ⟨gamma s, ?_⟩
    change (cycQ 2 s).val = 5
    rw [hs, h.unit_spec]
    norm_num
  · intro ι _ _ V h s
    obtain ⟨G, hv, ht, hc⟩ := primed_transfer h p d s
    exact ⟨G, hv, tate s G ht, hc⟩

end MixedTate.Hoffman.Arithmetic

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Hoffman_PolylogCoeff
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCharPResPadic _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCharPResPadicComplex _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCharPResQpbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCharPResSubtypeMemIntermediateFieldPadic _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instCompleteSpaceCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.antid_word _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.cons_word _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.del_nil _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.double_word _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.extend_word _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.head_cons _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.head_nil _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.head_twice _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.len_block _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.length_twice _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.merged_word _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.prev_cons _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.prev_nil _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.twice_nil _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.twice_pure _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.word_apply _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.admissible_nil _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.admissible_singleton
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# An elementary three-letter polylogarithm, via series

Preparations for the confluence argument based on Minoru Hirose,
*Confluence relations, Hoffman basis over ℤ_(2), and the
Deligne–Drinfeld conjecture*, arXiv:2610.23719. We will only need
confluence for certain words and give a direct proof with series.

Our polylogarithms are functions of a parameter t, with the three
letters corresponding to poles at 0, 1 and 1/t (the third letter
comes in many colors for combinatorial purposes). We use the power
series in the **endpoint** variable; here we give definitions,
bounds and continuity, including the asymptotic needed when the last
two poles merge. The differential formula comes later.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

/-! ## Index encoding -/

variable {s : List ℕ}

theorem code_append (s t : List ℕ) : code (s ++ t) = code t ++ code s := by
  simp [code]

theorem code_singleton (k : ℕ) :
    code [k] = List.replicate (k-1) false ++ [true] := by
  simp [code]

@[simp] theorem code_count_true (s : List ℕ) : (code s).count true = s.length := by
  induction s using List.reverseRecOn with
  | nil => simp
  | append_singleton s k ih => simp [code_append, code_singleton, ih, List.count_replicate]

theorem code_length (hs : ∀ k ∈ s, 0 < k) : (code s).length = s.sum := by
  induction s using List.reverseRecOn with
  | nil => simp
  | append_singleton s k ih =>
    rw [code_append, code_singleton]
    simp [or_imp, forall_and] at hs
    simp
    rw [ih hs.1]
    omega

theorem code_end (s : List ℕ) : (code s).getLast? ≠ some false := by
  cases s with
  | nil => simp
  | cons k s =>
    rw [show k :: s = [k] ++ s from rfl, code_append, code_singleton, ← List.append_assoc]
    simp

theorem Admissible.code_head (hs : Admissible s) :
    (code s).head? ≠ some true := by
  cases s using List.reverseRecOn with
  | nil => simp
  | append_singleton s k =>
    have := hs.2 k (by simp)
    rw [code_append, code_singleton, show k-1 = (k-2)+1 by omega, List.replicate_succ]
    simp

namespace Confluence

/-! ## Alphabet -/

open Letter

variable {w : W} {a : Letter} {v : List Bool}

theorem endOK_cons :
    EndOK (a :: w) ↔ EndOK w ∧ (w = [] → a ≠ X) := by
  cases w <;> simp [EndOK]

theorem legal_cons :
    Legal (a :: w) ↔ EndOK (a :: w) ∧ a ≠ Y := by
  exact ⟨fun h => ⟨h.ok, by simpa using h.first⟩,
    fun h => ⟨h.1, by simpa using h.2⟩⟩

theorem legal_aux (hv : v.getLast? ≠ some false) : Legal (v.map aux) := by
  constructor
  · rw [EndOK, List.getLast?_map]
    rcases h : v.getLast? with _|(_|_) <;> simp_all [aux]
  · rw [List.head?_map]
    simp [Option.map_eq_some_iff, aux]

theorem endOK_merge : (w.map merge).getLast? ≠ some false ↔ EndOK w := by
  simp [EndOK, Option.map_eq_some_iff]

/-! ## Coefficients -/

open Finset

theorem f_cons {a : Letter} (ha : a ≠ X) (t : ℝ) (w : W) (n : ℕ) :
    f t (a :: w) n =
      -(∑ m ∈ range n, r a t ^ (n-m) * f t w m) / n := by
  exact ite_eq_right ha

theorem differentiable_f (w : W) (n : ℕ) :
    Differentiable ℝ (fun t => f t w n) := by
  induction w generalizing n with
  | nil => exact differentiable_const _
  | cons a w ih =>
    by_cases ha : a = X
    · subst a; exact (ih n).div_const _
    simp_rw [f_cons ha]
    refine .div_const (.neg (.fun_sum (fun m _ => .mul (.pow ?_ _) (ih m)))) _
    unfold r
    by_cases a = Y <;> simp [*]

/-! ## Bounds -/

variable {t : ℝ} {n : ℕ}

theorem major_pos (d n : ℕ) : 0 < major d n := by unfold major; positivity

theorem major_succ (d n : ℕ) : major d n ≤ major (d+1) n := by
  unfold major; gcongr <;> simp

theorem summable_major (d : ℕ) : Summable (fun n => major d n / n) := by
  refine ((Real.summable_one_div_nat_rpow.mpr
    (show 1 < (1:ℝ)/2 + 1 by norm_num)).mul_left ((4:ℝ)^d)).of_nonneg_of_le
      (fun n => div_nonneg (major_pos d n).le (by positivity)) ?_
  intro n
  rcases n.eq_zero_or_pos with rfl|hn
  · simp <;> positivity
  unfold major
  rw [Real.rpow_add (by positivity), Real.rpow_one, ← Real.sqrt_eq_rpow, mul_one_div,
    div_div]
  gcongr
  simp

open Real (sqrt) in
theorem avg_major (d n : ℕ) :
    (∑ m ∈ range n, major d m) / n ≤ major (d+1) n := by
  have hsum (k : ℕ) : (∑ m ∈ range k, major d m) ≤ (4:ℝ)^d * (2 * sqrt k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ]
      apply (add_le_add_left ih _).trans
      rw [major, div_eq_mul_inv, ← mul_add, Nat.cast_succ]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← le_sub_iff_add_le', inv_eq_one_div, div_le_iff₀ (by positivity)]
      nlinarith [Real.sq_sqrt (show 0 ≤ (k:ℝ) by positivity),
        Real.sq_sqrt (show 0 ≤ (k:ℝ)+1 by positivity)]
  rcases n.eq_zero_or_pos with rfl|hn
  · simpa using (major_pos (d+1) 0).le
  rw [div_le_iff₀ (by positivity)]
  apply (hsum n).trans
  rw [major, pow_succ, mul_div_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [Real.sq_sqrt (show 0 ≤ (n:ℝ) by positivity),
    Real.sq_sqrt (show 0 ≤ (n:ℝ)+1 by positivity),
    show (1:ℝ) ≤ n by exact_mod_cast hn]

theorem div_nat_le {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : x / n ≤ x := by
  cases n with
  | zero => simpa
  | succ n => exact div_le_self hx (by simp)

private theorem avg_bound {g : ℕ → ℝ} {d : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ m < n, |g m| ≤ major d m * c) :
    |-(∑ m ∈ range n, g m) / n| ≤ major (d+1) n * c := by
  rw [abs_div, abs_neg, Nat.abs_cast]
  apply le_trans _ (mul_le_mul_of_nonneg_right (avg_major d n) hc)
  rw [div_mul_eq_mul_div, sum_mul]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun m hm => h m (mem_range.mp hm))

theorem r_mem (ht : t ∈ Set.Icc 0 1) (a : Letter) :
    t ≤ r a t ∧ r a t ≤ 1 := by unfold r; split <;> simp [ht.2]

theorem abs_f_le (ht : t ∈ Set.Icc 0 1) (w : W) (n : ℕ) :
    |f t w n| ≤ major w.length n := by
  induction w generalizing n with
  | nil => cases n <;> simp [major]
  | cons a w ih =>
    by_cases h : a = X
    · subst a
      rw [f_X, abs_div, Nat.abs_cast]
      exact (div_nat_le (abs_nonneg _) n).trans ((ih n).trans (major_succ ..))
    rw [f_cons h, ← mul_one (major _ _)]
    refine avg_bound zero_le_one fun m _ => ?_
    obtain ⟨h₁,h₂⟩ := r_mem ht a
    rw [abs_mul, abs_pow, abs_of_nonneg (ht.1.trans h₁), mul_one]
    exact le_trans (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀
      (ht.1.trans h₁) h₂)) (ih _)

/-! ## Convergence -/

open Filter Topology

theorem tendsto_major (d : ℕ) : Tendsto (major d) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))

open Real (sqrt) in
private theorem major_backward (d m k : ℕ) :
    major d m ≤ major d (m+k) * (k+1) := by
  unfold major
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Nat.cast_add, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  ring_nf
  nlinarith [show 0 ≤ (m:ℝ) * k^2 by positivity]

theorem Legal.bound (hw : Legal w) {A : ℝ} (hA : Usable w A) :
    ∃ C : ℝ, ∀ t ∈ Set.Icc 0 A, ∀ n, n * |f t w n| ≤ major w.length n * C := by
  have ha : A ≤ 1 := hA.elim (fun h => h.2.le) fun h => h.1.le
  cases w with
  | nil => exact ⟨0, fun t _ n => by cases n <;> simp⟩
  | cons x w =>
    cases x with
    | Y => exact False.elim (hw.first rfl)
    | X =>
      refine ⟨1, fun t ht n => ?_⟩
      rw [f_X, abs_div, Nat.abs_cast, mul_one]
      rcases n.eq_zero_or_pos with rfl|hn
      · simpa using (major_pos _ _).le
      rw [mul_div_cancel₀ _ (by positivity)]
      exact (abs_f_le ⟨ht.1,ht.2.trans ha⟩ _ _).trans (major_succ ..)
    | Z i =>
      have ⟨ha₀,ha₁⟩ : A ∈ Set.Ico (0:ℝ) 1 := by
        simpa [Usable] using hA
      let g (k : ℕ) : ℝ := (k+1) * A^k
      have gs : Summable g := by
        have hz : ‖A‖ < 1 := by rwa [Real.norm_of_nonneg ha₀]
        simpa [g, add_mul] using (summable_pow_mul_geometric_of_norm_lt_one 1 hz).add
          (summable_geometric_of_norm_lt_one hz)
      refine ⟨∑' k, g k, fun t ht n => ?_⟩
      rw [f_cons (by simp), abs_div, abs_neg, Nat.abs_cast,
        show r (Z i) t = t from rfl]
      have s : (∑ m ∈ range n, g (n-m)) ≤ ∑' k, g k := by
        rw [← sum_image]
        · exact gs.sum_le_tsum _ (fun k _ => by unfold g; positivity)
        · intro k hk m hm h
          simp only [mem_coe, mem_range] at hk hm
          omega
      apply le_trans _ (mul_le_mul_of_nonneg_left s (major_pos ..).le)
      rcases n.eq_zero_or_pos with rfl|hn
      · simp
      rw [mul_div_cancel₀ _ (by positivity), mul_sum]
      refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun m hm => ?_)
      rw [abs_mul, abs_pow, abs_of_nonneg ht.1, mul_comm]
      unfold g
      rw [← mul_assoc]
      have hmaj := major_backward (Z i :: w).length m (n-m)
      rw [Nat.add_sub_of_le (mem_range.mp hm).le] at hmaj
      exact mul_le_mul (((abs_f_le ⟨ht.1,ht.2.trans ha⟩ _ _).trans (major_succ ..)).trans hmaj)
        (pow_le_pow_left₀ ht.1 ht.2 _) (pow_nonneg ht.1 _) (le_trans (major_pos ..).le hmaj)

variable {A : ℝ}

theorem Legal.majorized (hw : Legal w) (hA : Usable w A) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ n, ∀ t ∈ Set.Icc 0 A, ‖f t w n‖ ≤ u n := by
  obtain ⟨C, h⟩ := hw.bound hA
  refine ⟨fun n => if n = 0 then 1 else major w.length n / n * C, ?_, ?_⟩
  · refine (summable_congr_atTop ?_).mpr ((summable_major w.length).mul_right C)
    filter_upwards [eventually_ne_atTop 0] with n hn using ite_eq_right hn
  intro n t ht
  rcases n.eq_zero_or_pos with rfl|hn
  · simp; split <;> simp
  dsimp only
  rw [ite_eq_right hn.ne', div_mul_eq_mul_div, le_div_iff₀' (by positivity), Real.norm_eq_abs]
  exact h t ht n

theorem Legal.summable (hw : Legal w) (ht : Usable w t) :
    Summable (f t w) := by
  obtain ⟨_, hu, h⟩ := hw.majorized ht
  have h0 : 0 ≤ t := ht.elim (fun x => x.1) (fun x => by simp [x.1])
  exact hu.of_norm_bounded (fun n => h n t ⟨h0, le_rfl⟩)

theorem Legal.uniform (hw : Legal w) (hA : Usable w A) :
    TendstoUniformlyOn (fun k t => ∑ n ∈ range k, f t w n) (G w)
      atTop (Set.Icc 0 A) := by
  obtain ⟨_, hu, h⟩ := hw.majorized hA
  exact tendstoUniformlyOn_tsum_nat hu h

theorem Legal.decay (hw : Legal w) (hA : Usable w A) :
    TendstoUniformlyOn (fun n t => n * f t w n) (fun _ => 0)
      atTop (Set.Icc 0 A) := by
  obtain ⟨C, h⟩ := hw.bound hA
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [((tendsto_major w.length).mul_const C).eventually
    (gt_mem_nhds (by simpa using hε))] with n hn t ht
  rw [dist_zero_left, norm_mul, Real.norm_natCast, Real.norm_eq_abs]
  exact (h t ht n).trans_lt hn

theorem Legal.continuousOn (hw : Legal w) (hA : Usable w A) :
    ContinuousOn (G w) (Set.Icc 0 A) := by
  refine (hw.uniform hA).continuousOn (Eventually.frequently
    (Eventually.of_forall fun k => Continuous.continuousOn ?_))
  exact continuous_finsetSum _ (fun n _ => (differentiable_f w n).continuous)

theorem Legal.at_zero (hw : Legal w) :
    Tendsto (G w) (𝓝[>] 0) (𝓝 (G w 0)) := by
  exact (hw.continuousOn (A := 1/2) (.inl (by constructor <;> norm_num))
    0 ⟨le_rfl, by norm_num⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT (by norm_num))

theorem Legal.at_one (hw : Legal w) (h : w.head?.getD X = X) :
    Tendsto (G w) (𝓝[<] 1) (𝓝 (G w 1)) := by
  exact (hw.continuousOn (.inr ⟨rfl, h⟩) 1 ⟨zero_le_one, le_rfl⟩).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsLT zero_lt_one)

/-! ## Merger at 1 -/

theorem merged_X (w : W) : merged (X :: w) = X :: merged w := rfl
theorem merged_cons (ha : a ≠ X) (w : W) :
    merged (a :: w) = Z 0 :: merged w := by cases a <;> first | rfl | contradiction

theorem Legal.merged (hw : Legal w) : Legal (merged w) :=
  legal_aux (endOK_merge.mpr hw.ok)

theorem f_diff_le (ht : t ∈ Set.Icc 0 1) (w : W) (n : ℕ) :
    |f t w n - f t (merged w) n| ≤ major w.length n * (1 - t^n) := by
  have h (k : ℕ) : 0 ≤ 1 - t^k := sub_nonneg.mpr (pow_le_one₀ ht.1 ht.2)
  induction w generalizing n with
  | nil =>
    rw [merged_nil, sub_self, abs_zero]
    exact mul_nonneg (major_pos ..).le (h n)
  | cons a w ih =>
    by_cases ha : a = X
    · subst a
      rw [merged_X, f_X, f_X, ← sub_div, abs_div, Nat.abs_cast]
      exact le_trans (div_nat_le (abs_nonneg _) n) <| (ih n).trans
        (mul_le_mul_of_nonneg_right (major_succ ..) (h n))
    rw [merged_cons ha, f_cons ha, f_cons (by simp), ← sub_div, neg_sub_neg, ← neg_sub,
        ← sum_sub_distrib, show r (Z 0) t = t by rfl]
    refine avg_bound (h n) fun m hm => ?_
    have ⟨h₁,h₂⟩ := r_mem ht a
    calc
      _ ≤ |r a t ^ (n-m) * f t w m - t ^ (n-m) * f t w m| +
          |t ^ (n-m) * f t w m - t ^ (n-m) * f t (merged w) m| := abs_sub_le ..
      _ ≤ (1 - t ^ (n-m)) * major w.length m + t ^ (n-m) * (major w.length m * (1-t^m)) := by
        have hpow := pow_nonneg ht.1 (n-m)
        rw [← sub_mul, ← mul_sub, abs_mul, abs_mul,
          abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ ht.1 h₁ _)), abs_of_nonneg hpow]
        gcongr
        · exact h _
        · exact pow_le_one₀ (ht.1.trans h₁) h₂
        · exact abs_f_le ht w m
        · exact ih m
      _ = _ := by
        have : t^(n-m) * t^m = t^n := by rw [← pow_add, Nat.sub_add_cancel hm.le]
        rw [← this]; ring

private theorem geom_aux (ht : t ∈ Set.Icc 0 1) {m : ℕ} (hm : m ≤ n) :
    t^(n-m) * ((1-t^m)/m) ≤ (1-t^n)/n := by
  rcases m.eq_zero_or_pos with rfl|h
  · simp
    exact div_nonneg (sub_nonneg.mpr (pow_le_one₀ ht.1 ht.2)) (by positivity)
  have bound (k : ℕ) : 1 - t^k ≤ k*(1-t) := by
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      rw [pow_succ]
      nlinarith [ht.2, sub_nonneg.mpr (pow_le_one₀ ht.1 ht.2 (n := k))]
  induction n, hm using Nat.le_induction with
  | base => simp
  | succ n hm ih =>
    have hn := lt_of_lt_of_le h hm
    rw [Nat.succ_sub hm, pow_succ', mul_assoc]
    apply (mul_le_mul_of_nonneg_left ih ht.1).trans
    rw [← mul_div_assoc, pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith [bound n, ht.2, sub_nonneg.mpr (pow_le_one₀ ht.1 ht.2 (n := n))]

theorem Safe.f_diff_le_div (hw : Safe w) (ht : t ∈ Set.Icc 0 1) (n : ℕ) :
    |f t w n - f t (merged w) n| ≤ major w.length n * ((1 - t^n) / n) := by
  have h (m : ℕ) : 0 ≤ (1-t^m) / m :=
    div_nonneg (sub_nonneg.mpr (pow_le_one₀ ht.1 ht.2)) (by positivity)
  induction w generalizing n with
  | nil =>
    rw [merged_nil, sub_self, abs_zero]
    exact mul_nonneg (major_pos ..).le (h n)
  | cons a w ih =>
    cases a with
    | Y => exact False.elim hw
    | X =>
      rw [merged_X, f_X, f_X, ← sub_div, abs_div, Nat.abs_cast]
      apply le_trans _ (mul_le_mul_of_nonneg_right (major_succ ..) (h n))
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (f_diff_le ht w n) (by positivity)
    | Z i =>
      rw [merged_cons (by simp), f_cons (by simp), f_cons (by simp), ← sub_div,
          neg_sub_neg, ← neg_sub, ← sum_sub_distrib]
      refine avg_bound (h n) fun m hm => ?_
      simp only [r, reduceCtorEq, ↓reduceIte]
      rw [← mul_sub, abs_mul, abs_pow, abs_of_nonneg ht.1]
      apply (mul_le_mul_of_nonneg_left (ih hw m) (pow_nonneg ht.1 _)).trans
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (geom_aux ht hm.le) (major_pos ..).le

theorem f_one_merged (w : W) (n : ℕ) : f 1 (merged w) n = f 1 w n := by
  symm; simpa [sub_eq_zero] using f_diff_le (t := 1) ⟨zero_le_one, le_rfl⟩ w n

theorem Safe.merger (h : Safe w) (hw : Legal w) :
    Tendsto (fun t => G w t - G (merged w) t) (𝓝[<] 1) (𝓝 0) := by
  have hc : ContinuousOn (fun t => ∑' n, (f t w n - f t (merged w) n)) (Set.Icc 0 1) := by
    refine continuousOn_tsum (fun n => ((differentiable_f w n).continuous.sub
      (differentiable_f (merged w) n).continuous).continuousOn)
      (summable_major w.length) ?_
    intro n t ht
    exact (h.f_diff_le_div ht n).trans (by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (major_pos ..).le
        (sub_le_self _ (pow_nonneg ht.1 _))) (by positivity))
  have hlim := (hc 1 ⟨zero_le_one, le_rfl⟩).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsLT zero_lt_one)
  simp only [ContinuousWithinAt, f_one_merged, sub_self, tsum_zero] at hlim
  apply hlim.congr'
  filter_upwards [Ico_mem_nhdsLT zero_lt_one] with t ht
  exact (hw.summable (.inl ht)).tsum_sub (hw.merged.summable (.inl ht))

theorem IsPure.f_invariant (hp : IsPure w) (t : ℝ) (n : ℕ) : f t w n = f 1 w n := by
  induction w generalizing n with
  | nil => simp
  | cons a w ih =>
    have hp' : IsPure w := fun i hi => hp i (by simp [hi])
    cases a with
    | X => simp [ih hp']
    | Y => simp [f_cons, r, ih hp']
    | Z i => exact (hp i (by simp)).elim

theorem f_at_zero (hp : ¬ IsPure w) (n : ℕ) : f 0 w n = 0 := by
  unfold IsPure at hp
  obtain ⟨i,hi⟩ := not_forall_not.mp hp
  clear hp
  induction w generalizing n with
  | nil => simp at hi
  | cons a w ih =>
    cases a with
    | X => simp at hi; simp [ih _ hi]
    | Y => simp at hi; simp [f_cons, ih _ hi]
    | Z j =>
      rw [f_cons (by simp), sum_eq_zero]
      · simp
      · intro m hm
        have h := mem_range.mp hm
        simp [r, zero_pow (show n-m ≠ 0 by omega)]

theorem G_at_zero (hp : ¬ IsPure w) : G w 0 = 0 := by simp [G, f_at_zero hp]

end Confluence

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Hoffman_Deletion
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.antid_word _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.len_block _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.merged_word
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Deletion operators

Preparations for the confluence argument based on Minoru Hirose,
*Confluence relations, Hoffman basis over ℤ_(2), and the
Deligne–Drinfeld conjecture*, arXiv:2610.23719.

Here we set up the algebraic differential operators for words, which
delete one letter at a time with a coefficient depending on the two
neighbors. We check their commutation laws locally (via an expansion
at the first two letters useful also later for the doubling argument).
We define the kernel condition: after applying any sequence of certain
deletions and projecting away all auxiliary letters, coefficients are
even. We'll show the kernel condition is stable under more operators,
corresponding roughly to Lemma 12 of Hirose's paper. We show it is stable
under doubling on legal words as well.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

namespace Confluence
open Letter

variable {P Q : Poly} {w : W} {a b l : Letter}

namespace On

variable {p q : W → Prop}

theorem mono (hp : On p P) (h : ∀ w, p w → q w) : On q P :=
  fun _ hw => h _ (hp hw)

theorem and (hp : On p P) (hq : On q P) : On (fun w => p w ∧ q w) P :=
  fun _ hw => ⟨hp hw, hq hw⟩

theorem zero : On p 0 := fun _ hw => (hw rfl).elim

theorem single (hw : p w) : On p (word w) := by
  intro v hv
  simp at hv
  exact hv ▸ hw

theorem add (hp : On p P) (hq : On p Q) : On p (P + Q) := by
  intro w hw
  by_cases h : P w = 0
  · exact hq (by simpa [h] using hw)
  · exact hp h

theorem neg (hp : On p P) : On p (-P) :=
  fun _ hw => hp (by simpa using hw)

theorem sub (hp : On p P) (hq : On p Q) : On p (P - Q) := by
  rw [sub_eq_add_neg]; exact hp.add hq.neg

theorem smul (hp : On p P) (k : ℤ) : On p (k • P) :=
  fun _ hw => hp (fun h => hw (by simp [h]))

theorem sum {ι : Type*} {s : Finset ι} {f : ι → Poly} (h : ∀ i ∈ s, On p (f i)) :
    On p (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

theorem map (h : On p P) {f : Poly →+ Poly} (hf : ∀ w, p w → On q (f (word w))) :
    On q (f P) := by
  refine h.induct ?_ hf ?_ ?_
  · rw [map_zero]; exact zero
  · exact fun _ _ hp hq => by rw [map_add]; exact hp.add hq
  · exact fun _ hp => by rw [map_neg]; exact hp.neg

end On

/-! ## Deletion -/

variable {p q : Weight}

theorem del_cons (p : Weight) (l a : Letter) (w : W) :
    del p l (word (a :: w)) =
      cons a (del p a (word w)) + (p a l - p a (head w)) • word w := by
  simp only [del, extend_word]
  rfl

theorem del_add (p q : Weight) (l : Letter) (P : Poly) :
    del (p + q) l P = del p l P + del q l P := by
  induction P using poly_induction with
  | zero => simp
  | add _ _ hp hq => rw [map_add, map_add, map_add, hp, hq, add_add_add_comm]
  | neg _ hp => rw [map_neg, map_neg, map_neg, hp, neg_add]
  | word w =>
    induction w generalizing l with
    | nil => simp
    | cons a w ih =>
      rw [del_cons, del_cons, del_cons, ih, map_add]
      simp only [Pi.add_apply]
      rw [add_sub_add_comm, add_smul, add_add_add_comm]

theorem on_del (p : Weight) (l : Letter) (w : W) :
    On (Cut p l w) (del p l (word w)) := by
  induction w generalizing l with
  | nil => rw [del_nil]; exact .zero
  | cons a w ih =>
    rw [del_cons]
    refine On.add ((ih a).map ?_) ?_
    · rintro _ ⟨u,b,v,rfl,rfl,h⟩
      rw [cons_word]
      exact .single ⟨a :: u, b, v, rfl, rfl, by simpa⟩
    · by_cases h : p a l = p a (head w)
      · rw [h, sub_self, zero_smul]; exact .zero
      · exact On.smul (.single ⟨[], a, w, rfl, rfl, h⟩) _

namespace Cut

variable {w' : W}

theorem sublist (h : Cut p l w w') : List.Sublist w' w := by
  obtain ⟨u,a,v,rfl,rfl,_⟩ := h
  exact (List.Sublist.refl u).append (List.sublist_cons_of_sublist a (List.Sublist.refl v))

theorem length (h : Cut p l w w') : w.length = w'.length + 1 := by
  obtain ⟨u,a,v,rfl,rfl,_⟩ := h
  simp; omega

theorem head_ok (h : Cut p l w w') (hw : w.head? ≠ some l) :
    w'.head? ≠ some l := by
  obtain ⟨u,a,v,rfl,rfl,h⟩ := h
  cases u with
  | nil =>
    simp at h ⊢
    intro hv
    simp [head,hv] at h
  | cons => simpa using hw

theorem end_ok (h : Cut p l w w') (hw : EndOK w) :
    EndOK w' := by
  obtain ⟨u,a,v,rfl,rfl,h⟩ := h
  cases v with
  | nil =>
    rw [List.append_nil]
    intro hu
    simp [prev,hu] at h
  | cons => simpa [EndOK] using hw

theorem cons_end_ok (h : Cut p l w w') (hw : EndOK w) :
    EndOK (l :: w') := by
  refine endOK_cons.mpr ⟨h.end_ok hw, ?_⟩
  rintro rfl rfl
  obtain ⟨u,a,v,_,he,h⟩ := h
  obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp he.symm
  simp at h

theorem legal (h : Cut p Y w w') (hw : Legal w) :
    Legal w' := ⟨h.end_ok hw.ok, h.head_ok hw.first⟩

end Cut

/-! ## Pure projection -/

theorem IsPure.proj_eq (hp : IsPure w) : proj (word w) = word w := by
  rw [proj, extend_word, ite_eq_left hp]

theorem proj_eq_zero (hp : ¬ IsPure w) : proj (word w) = 0 := by
  rw [proj, extend_word, ite_eq_right hp]

theorem On.proj_zero (h : On (fun w => ¬ IsPure w) P) : proj P = 0 := by
  refine h.induct (map_zero _) (fun w hw => proj_eq_zero hw) ?_ ?_
  · intro _ _ hp hq; rw [map_add,hp,hq,zero_add]
  · intro _ hp; rw [map_neg,hp,neg_zero]

theorem IsPure.base (hp : IsPure w) (ha : a ∈ w) : Base a := by
  cases a
  · left; rfl
  · right; rfl
  · exact False.elim (hp _ ha)

/-- Projection vanishes when comparing neighbors X and Y gives no change. -/
theorem proj_del_zero (hp : ∀ a, p a X = p a Y) (P : Poly) :
    proj (del p Y P) = 0 := by
  induction P using poly_induction with
  | zero => simp
  | add _ _ h g => rw [map_add,map_add,h,g,zero_add]
  | neg _ h => rw [map_neg,map_neg,h,neg_zero]
  | word w =>
    refine ((on_del p Y w).mono ?_).proj_zero
    rintro _ ⟨u, a, v, -, rfl, h⟩ hpure
    have hb : Base (prev Y u) := by
      rw [prev]
      cases h : u.getLast? with
      | none => right; rfl
      | some => exact hpure.base (List.mem_append_left v (List.mem_of_getLast? h))
    have hb' : Base (head v) := by
      cases v
      · left; rfl
      · exact hpure.base (by simp)
    apply h
    rcases hb with e|e <;> rcases hb' with e'|e' <;> simp [e, e', hp]

private theorem diag_aux (hp : ∀ a b, a ≠ b → p a b = 0)
    (hw : EndOK (a :: w)) (l : Letter) :
    del p l (word (a :: w)) = (p a l) • word w := by
  induction w generalizing a l with
  | nil =>
    have h := (endOK_cons.mp hw).2 rfl
    simp [del_cons, hp a X h]
  | cons b w ih =>
    rw [del_cons, ih (endOK_cons.mp hw).1, map_zsmul, cons_word, head_cons]
    by_cases h : a = b
    · subst b
      rw [← add_smul]
      congr 1
      abel
    · rw [hp _ _ h, hp _ _ (Ne.symm h), zero_smul, zero_add, sub_zero]

/-- The diagonal of the kernel doesn't matter on legal words. -/
theorem On.del_congr (h : On Legal P) (hp : ∀ a b, a ≠ b → p a b = q a b) :
    del p Y P = del q Y P := by
  refine h.induct (by simp) ?_ ?_ ?_
  · intro w hw
    cases w with
    | nil => simp
    | cons a w =>
      have hdiag : ∀ a b, a ≠ b → (p - q) a b = 0 :=
        fun a b hab => sub_eq_zero.mpr (hp a b hab)
      conv_lhs => rw [← sub_add_cancel p q, del_add]
      rw [diag_aux hdiag hw.ok, hdiag a Y (legal_cons.mp hw).2, zero_smul, zero_add]
  · intro _ _ h g; rw [map_add,map_add,h,g]
  · intro _ h; rw [map_neg,map_neg,h]

theorem pair_comm (a b : Letter) : pair a b = pair b a := by
  funext i j
  simp [pair, or_comm]

theorem D_comm (a b : Letter) : D a b = D b a := by unfold D; rw [pair_comm]

theorem On.proj_YX (h : On Legal P) : proj (D Y X P) = 0 := by
  let p : Weight := fun a b => if (a = X ∨ a = Y) ∧ (b = X ∨ b = Y) then 1 else 0
  rw [D, h.del_congr (q := p)]
  · exact proj_del_zero (by simp [p]) P
  · intro a b ne
    cases a <;> cases b <;> first | rfl | contradiction

theorem On.del_legal (h : On Legal P) (p : Weight) : On Legal (del p Y P) :=
  h.map fun w hw => (on_del p Y w).mono (fun _ hc => hc.legal hw)

/-! ## Local second derivative and commutation -/

theorem del_cons_cons (p : Weight) (l a b : Letter) (P : Poly) :
    del p l (cons a (cons b P)) =
      cons a (del p a (cons b P)) + (p a l - p a b) • cons b P := by
  induction P using poly_induction with
  | zero => simp
  | add _ _ h g => simp only [map_add, h, g, smul_add]; rw [add_add_add_comm]
  | neg _ h => simp only [map_neg, h, smul_neg, neg_add]
  | word w => rw [cons_word, cons_word, del_cons, head_cons]

theorem del_del_cons (p q : Weight) (l a b : Letter) (w : W) :
    del p l (del q l (word (a :: b :: w))) =
      cons a (del p a (del q a (word (b :: w)))) +
        (p a l - p a b) • del q a (word (b :: w)) +
        (q a l - q a b) • del p a (word (b :: w)) +
        (corner p q l a b + corner q p (head w) a b) • word w := by
  rw [del_cons, del_cons, map_add, map_add, map_zsmul]
  simp only [map_add, map_zsmul, cons_word, del_cons_cons, head_cons, del_cons, corner]
  module

theorem del_commute (h : ∀ l a b, corner p q l a b = corner q p l a b)
    (l : Letter) (P : Poly) :
    del p l (del q l P) = del q l (del p l P) := by
  induction P using poly_induction with
  | zero => simp
  | add _ _ hp hq => simp only [map_add, hp, hq]
  | neg _ hp => simp only [map_neg, hp]
  | word w =>
    induction w generalizing l with
    | nil => simp
    | cons a w ih =>
      cases w with
      | nil => simp [del_cons]
      | cons b w =>
        rw [del_del_cons, del_del_cons, ih, h l, h (head w)]
        abel

theorem pair_symm (a b i j : Letter) : pair a b i j = pair a b j i := by
  simp [pair, and_comm, or_comm]

private theorem pair_corner_aux {i j : Letter}
    (hs : ∀ x y, q x y = q y x)
    (h : ∀ k, k ≠ i → k ≠ j → q k i = q k j)
    (l a b : Letter) :
    corner (pair i j) q l a b = corner q (pair i j) l a b := by
  unfold corner
  by_cases e : a = b
  · subst b; exact mul_comm ..
  by_cases e' : a = l
  · subst l; simp
  by_cases e'' : b = l
  · subst l; simp
  rw [hs b a, pair_symm _ _ b a]
  have kill (k x y : Letter) (kx : k ≠ x) (ky : k ≠ y) :
      pair i j x y * (q k y - q k x) = 0 := by
    unfold pair
    split
    · next he =>
        rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · rw [h _ kx ky, sub_self, mul_zero]
        · rw [h _ ky kx, sub_self, mul_zero]
    · rw [zero_mul]
  have h₁ := kill a b l e e'
  have h₂ := kill b a l (Ne.symm e) e''
  have h₃ := kill l a b (Ne.symm e') (Ne.symm e'')
  rw [hs b a] at h₂
  rw [hs l b, hs l a] at h₃
  linear_combination h₁ - h₂ + h₃

theorem D_triangle (i j k : Letter) (P : Poly) :
    D i j (D k i P + D k j P) = D k i (D i j P) + D k j (D i j P) := by
  unfold D
  rw [← del_add, ← del_add]
  apply del_commute
  refine pair_corner_aux (fun a b => ?_) (fun l h₁ h₂ => ?_)
  · simp only [Pi.add_apply]
    rw [pair_symm _ _ a b, pair_symm _ _ a b]
  · by_cases i = j
    · subst j; rfl
    · rename_i h
      simp [pair, h, Ne.symm h, h₁, h₂]

theorem D_disjoint {i j k l : Letter} (ik : i ≠ k) (il : i ≠ l)
    (jk : j ≠ k) (jl : j ≠ l) (P : Poly) :
    D i j (D k l P) = D k l (D i j P) := by
  apply del_commute
  refine pair_corner_aux (pair_symm _ _) ?_
  simp [pair, ik, il, jk, jl]

/-! ## Kernel

Fix an axis label (X or Y in applications). The kernel imposes that the
projection is even, and likewise after any succession of deletions using
pairs through the axis. -/

variable {n : ℕ}

theorem level_succ :
    P ∈ level a (n+1) ↔ Even (proj P) ∧ ∀ b, b ≠ a → D a b P ∈ level a n := by
  rw [level]; rfl

theorem level_zero : P ∈ level a 0 := by rw [level]; trivial

theorem mem_kernel : P ∈ kernel a ↔ ∀ n, P ∈ level a n :=
  AddSubgroup.mem_iInf

theorem kernel_proj (h : P ∈ kernel a) : Even (proj P) :=
  (level_succ.mp (mem_kernel.mp h 1)).1

theorem kernel_D (h : P ∈ kernel a) (hne : b ≠ a) : D a b P ∈ kernel a :=
  mem_kernel.mpr fun n => (level_succ.mp (mem_kernel.mp h (n+1))).2 b hne

theorem kernel_intro (hp : Even (proj P)) (h : ∀ b, b ≠ a → D a b P ∈ kernel a) :
    P ∈ kernel a := by
  refine mem_kernel.mpr ?_
  rintro (_|n)
  · exact level_zero
  · exact level_succ.mpr ⟨hp, fun b ne => mem_kernel.mp (h b ne) n⟩

theorem level_of_even (hp : Even P) : P ∈ level a n := by
  induction n generalizing P with
  | zero => exact level_zero
  | succ n ih => exact level_succ.mpr ⟨hp.map _, fun b _ => ih (hp.map _)⟩

private theorem kernel_overlap {i j : Letter} (hi : i ≠ a) (hj : j ≠ a)
    (h : P ∈ kernel a) (ih : D i j (D a i P) ∈ level a n) :
    D a i (D i j P) ∈ level a n := by
  have he := D_triangle a i j P
  rw [D_comm j a, D_comm j i, map_add] at he
  rw [eq_sub_of_add_eq' he]
  exact (level a n).sub_mem ((level a n).add_mem
    (mem_kernel.mp (kernel_D (kernel_D h hi) hj) n) ih)
    (mem_kernel.mp (kernel_D (kernel_D h hj) hi) n)

private theorem kernel_other {i j : Letter} (hi : i ≠ a) (hj : j ≠ a)
    (hp : ∀ P, P ∈ kernel a → Even (proj (D i j P))) (h : P ∈ kernel a) :
    D i j P ∈ kernel a := by
  refine mem_kernel.mpr fun m => ?_
  induction m generalizing P with
  | zero => exact level_zero
  | succ n ih =>
    refine level_succ.mpr ⟨hp P h, fun k hk => ?_⟩
    have hind := ih (kernel_D h hk)
    by_cases hki : k = i
    · subst k; exact kernel_overlap hi hj h hind
    by_cases hkj : k = j
    · subst k
      rw [D_comm i j] at hind ⊢
      exact kernel_overlap hj hi h hind
    rw [D_disjoint hi.symm hj.symm hki hkj]
    exact hind

private theorem kernel_exchange (hab : a = X ∧ b = Y ∨ a = Y ∧ b = X) :
    kernel a ≤ kernel b := by
  have hb : b ≠ a := by rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  have aux (i : ℕ) (P) (h : P ∈ kernel a) : D b (Z i) P ∈ kernel a := by
    have hi : Z i ≠ a := by rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
    refine kernel_other hb hi ?_ h
    intro Q hQ
    have e : proj (D b (Z i) Q) + proj (D a (Z i) Q) = 0 := by
      rw [← map_add, D, D, ← del_add]
      exact proj_del_zero (fun c => by
        rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [pair]) Q
    rw [eq_neg_of_add_eq_zero_left e]
    exact (kernel_proj (kernel_D hQ hi)).neg
  intro P h
  refine mem_kernel.mpr fun m => ?_
  induction m generalizing P with
  | zero => exact level_zero
  | succ n ih =>
    refine level_succ.mpr ⟨kernel_proj h, fun k hk => ih ?_⟩
    by_cases e : k = a
    · rw [e, D_comm]
      exact kernel_D h hb
    have : ∃ i, k = Z i := by
      rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      cases k <;> first | contradiction | exact ⟨_,rfl⟩
    obtain ⟨i,rfl⟩ := this
    exact aux i P h

theorem kernel_eq : kernel X = kernel Y :=
  le_antisymm (kernel_exchange (.inl ⟨rfl,rfl⟩)) (kernel_exchange (.inr ⟨rfl,rfl⟩))

/-! ## Doubling

Insert X before each letter. We verify that the kernel test survives
doubling (on legal inputs). The local congruence is Hirose's Lemma 10
[cf. (4.2)], here derived by a corner computation.
-/

theorem Legal.twice_legal (h : Legal w) : Legal (twice w) := by
  refine ⟨?_, by cases w <;> simp [twice]⟩
  suffices EndOK (twice w) ↔ EndOK w from this.mpr h.ok
  clear h
  induction w with
  | nil => rfl
  | cons => simp [twice, endOK_cons, *]

theorem On.double_legal (h : On Legal P) : On Legal (doubleOp P) :=
  h.map fun w hw => by rw [double_word]; exact .single hw.twice_legal

theorem double_cons (a : Letter) (P : Poly) :
    doubleOp (cons a P) = cons X (cons a (doubleOp P)) := by
  induction P using poly_induction <;> simp [*, twice]

theorem double_proj (P : Poly) :
    proj (doubleOp P) = doubleOp (proj P) := by
  induction P using poly_induction with
  | word w =>
    by_cases h : IsPure w
    · rw [double_word, h.proj_eq, double_word]; exact ((twice_pure w).mpr h).proj_eq
    · rw [double_word, proj_eq_zero h, map_zero]
      exact proj_eq_zero (by simpa using h)
  | _ => simp [*]

private theorem del_twice_zero (i : ℕ) (l : Letter) (w : W) :
    del (pair Y (Z i)) l (word (twice w)) = 0 := by
  induction w generalizing l with
  | nil => exact del_nil ..
  | cons a w ih =>
    rw [twice, del_cons, del_cons, ih, head_twice, sub_self]
    simp [pair]

theorem D_double_zero (i : ℕ) (P : Poly) :
    D Y (Z i) (doubleOp P) = 0 := by
  induction P using poly_induction with
  | word w => rw [double_word]; exact del_twice_zero ..
  | _ => simp [*]

private theorem cons_inner (p q : Weight) (a : Letter) (w : W) :
    cons X (del p X (del q X (word (a :: twice w)))) =
      cons X (cons a (del p a (del q a (word (twice w))))) +
        corner p q (head w) X a • word (twice w) := by
  cases w with
  | nil =>
    simp [twice, del_cons, corner]
  | cons b w =>
    rw [twice, del_del_cons]
    simp [corner, mul_comm]

private theorem corner_adjusted (i : Letter) (l a : Letter) :
    corner (pair Y i) (pair Y X) l X a =
      (if a = Y then adjusted i a X - adjusted i a l
        else adjusted i a l - adjusted i a X) := by
  by_cases ha : a = Y <;> by_cases hl : l = Y <;>
    simp [corner, ha, hl, adjusted, pair]

private theorem even_cross {i : Letter} (hi : i ≠ Y) (l a : Letter) (w : W) :
    Even ((pair Y i X l - pair Y i X a) • del (pair Y X) X (word (a :: twice w)) +
      (pair Y X X l - pair Y X X a) • del (pair Y i) X (word (a :: twice w))) := by
  cases i with
  | Y => contradiction
  | X => exact ⟨_, rfl⟩
  | Z i =>
    rw [del_cons (pair Y (Z i)), del_twice_zero, head_twice, sub_self]
    simp [pair]

private theorem even_corner (i l a b : Letter) :
    Even (corner (pair Y i) (pair Y X) l X a +
      corner (pair Y i) (pair Y X) b X a -
      (adjusted i a l - adjusted i a b)) := by
  rw [corner_adjusted, corner_adjusted]
  split
  · exact ⟨adjusted i a X - adjusted i a l, by ring⟩
  · exact ⟨adjusted i a b - adjusted i a X, by ring⟩

private theorem double_seq {i : Letter} (hi : i ≠ Y) (l : Letter) (w : W) :
    Even (del (pair Y i) l (del (pair Y X) l (word (twice w))) -
      doubleOp (del (adjusted i) l (word w))) := by
  induction w generalizing l with
  | nil => simp [twice]
  | cons a w ih =>
    rw [twice, del_del_cons, cons_inner, head_twice]
    rw [del_cons (adjusted i), map_add, double_cons, map_zsmul, double_word,
      show corner (pair Y X) (pair Y i) X X a = 0 by simp [corner], add_zero]
    have hsmul {k : ℤ} (hk : Even k) : Even (k • word (twice w)) := by
      obtain ⟨_, rfl⟩ := hk
      exact ⟨_, add_smul ..⟩
    have even_of {A B : Poly} (h : Even B) (he : A = B) : Even A := he.symm ▸ h
    refine even_of (((((ih a).map (cons a)).map (cons X)).add (even_cross hi l a w)).add
      (hsmul (even_corner i l a (head w)))) ?_
    simp only [map_sub, sub_smul, add_smul]
    abel

theorem On.double_twice {i : Letter} (hi : i ≠ Y) (h : On Legal P) :
    Even (D Y i (D Y X (doubleOp P)) - doubleOp (D Y i P)) := by
  have hc : D Y i P = del (adjusted i) Y P :=
    h.del_congr (by
      intro a b hab
      have h' : ¬ (a = Y ∧ b = Y) := fun he => hab (he.1.trans he.2.symm)
      rw [adjusted, ite_eq_right h'])
  rw [hc]
  clear hc h
  induction P using poly_induction with
  | zero => simp
  | word w => rw [double_word]; exact double_seq hi Y w
  | add _ _ h g =>
    simp only [map_add]
    rw [add_sub_add_comm]
    exact h.add g
  | neg _ h =>
    simp only [map_neg, neg_sub_neg]
    simpa only [neg_sub] using h.neg

/-- Doubling preserves the kernel (on legal polynomials). -/
theorem kernel_double (h : On Legal P) (hk : P ∈ kernel Y) :
    doubleOp P ∈ kernel Y := by
  refine mem_kernel.mpr fun n => ?_
  suffices doubleOp P ∈ level Y n ∧ D Y X (doubleOp P) ∈ level Y n from this.1
  induction n generalizing P with
  | zero => exact ⟨level_zero, level_zero⟩
  | succ n ih =>
    constructor
    · refine level_succ.mpr ⟨?_, fun i hi => ?_⟩
      · rw [double_proj]; exact (kernel_proj hk).map _
      · cases i with
        | Y => contradiction
        | X => exact (ih h hk).2
        | Z i => rw [D_double_zero]; exact (level Y n).zero_mem
    · refine level_succ.mpr ⟨?_, fun i hi => ?_⟩
      · rw [h.double_legal.proj_YX]; exact Even.zero
      · rw [← sub_add_cancel (D Y i (D Y X (doubleOp P))) (doubleOp (D Y i P))]
        exact (level Y n).add_mem (level_of_even (h.double_twice hi))
          (ih (h.del_legal _) (kernel_D hk hi)).1

end Confluence

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Hoffman_Reduction
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.merged_word _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Gap.cons_iff _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Gap.reverse_iff _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Gap.singleton
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Combinatorial part of the confluence reduction

Based on Minoru Hirose, *Confluence relations, Hoffman basis over
ℤ_(2), and the Deligne–Drinfeld conjecture*, arXiv:2610.23719.
We streamline some of the induction and keep track of an extra
safety property so as to require only a simple case of analytic
confluence.

* Under the kernel congruence, words without Y can be replaced
  with polynomials without X.
* After doubling, this means inputs with all block lengths even
  reduce to combinations of alternating words.
* To treat an odd block, we need to delete a letter. This works
  up to an error term pushing the odd block further along. The
  colors of Z let us do it locally. An invariant ensures that
  even through these deletions, any Y is preceded (somewhere)
  by X; this crucial property ('safety') will be needed for
  merger.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

namespace Confluence

open Letter
variable {w : W} {a b : Letter} {P Q : Poly} {n : ℕ}

/-! ## Finite alphabets -/

theorem finite_alphabet (P : Poly) :
    ∃ s, X ∈ s ∧ Y ∈ s ∧ On (Uses s) P := by
  refine ⟨insert X (insert Y (P.support.biUnion List.toFinset)), by simp, by simp, ?_⟩
  intro w hw a ha
  simp only [Finset.mem_insert, Finset.mem_biUnion]
  exact .inr (.inr ⟨w,Finsupp.mem_support_iff.mpr hw, List.mem_toFinset.mpr ha⟩)

theorem del_congr_word {S : Letter → Prop} {p q : Weight} (hx : S X)
    (hp : ∀ a b, S a → S b → p a b = q a b)
    {l : Letter} (hl : S l) (hw : ∀ a ∈ w, S a) :
    del p l (word w) = del q l (word w) := by
  induction w generalizing l with
  | nil => simp
  | cons a w ih =>
    have ha := hw a (by simp)
    rw [del_cons, del_cons, ih ha (fun _ hb => hw _ (List.mem_cons_of_mem a hb)),
      hp _ _ ha hl, hp _ _ ha]
    cases w
    · exact hx
    · exact hw _ (by simp)

theorem On.del_congr_alphabet {s : Finset Letter} {p q : Weight}
    (h : On (Uses s) P) (hx : X ∈ s) (hy : Y ∈ s)
    (hp : ∀ a b, a ∈ s → b ∈ s → p a b = q a b) :
    del p Y P = del q Y P :=
  h.induct (by simp) (fun _ => del_congr_word hx hp hy)
    (fun _ _ h g => by rw [map_add,map_add,h,g])
    (fun _ h => by rw [map_neg,map_neg,h])

theorem del_zero (l : Letter) (P : Poly) : del 0 l P = 0 := by
  simpa using del_add 0 0 l P

theorem On.D_zero {s : Finset Letter} (h : On (Uses s) P)
    (hx : X ∈ s) (hy : Y ∈ s) (hb : b ∉ s) (a : Letter) :
    D a b P = 0 := by
  rw [D, h.del_congr_alphabet hx hy (q := 0), del_zero]
  intro i j hi hj
  simp [pair, show i ≠ b from fun e => hb (e ▸ hi), show j ≠ b from fun e => hb (e ▸ hj)]

theorem del_missing {p : Weight} (hp : ∀ i j, i ≠ b → j ≠ b → p i j = 0)
    (hx : X ≠ b) (hw : b ∉ a :: w) (l : Letter) :
    del p l (word (a :: w)) = p a l • word w := by
  simp only [List.mem_cons, not_or] at hw
  rw [del_cons, del_congr_word (q := 0) hx hp (Ne.symm hw.1)
    (fun _ hi e => hw.2 (e ▸ hi)), del_zero, hp _ (head w) (Ne.symm hw.1)]
  · simp
  · cases w
    · exact hx
    · exact fun e => hw.2 (List.mem_cons.mpr (.inl e.symm))

/-! ## Axis change -/

theorem Cut.face {p : Weight} {v : W} (h : Cut p Y w v) (hw : Face a (n+1) w) :
    Face a n v :=
  ⟨h.legal hw.legal, Nat.succ.inj (h.length.symm.trans hw.len),
    fun hm => hw.avoid (h.sublist.subset hm)⟩

theorem On.face_X_proj (h : On (Face X (n+1)) P) : proj P = 0 := by
  refine (h.mono ?_).proj_zero
  rintro (_ | ⟨a,w⟩) hw hp
  · simpa using hw.len
  · rcases hp.base (List.mem_cons_self (a := a)) with rfl|rfl
    · exact hw.avoid (by simp)
    · exact hw.legal.first rfl

theorem On.face_Y_proj (h : On (Face Y (n+1)) P) : proj P = 0 := by
  refine (h.mono ?_).proj_zero
  intro w hw hp
  cases w using List.reverseRecOn with
  | nil => simpa using hw.len
  | append_singleton w a =>
    rcases hp.base (a := a) (by simp) with rfl|rfl
    · exact hw.legal.ok (by simp)
    · exact hw.avoid (by simp)

theorem On.antid_face (h : On (Face X (n+1)) P) (ha : a ≠ X) :
    On (Face X (n+2)) (antid a P) := by
  refine h.map fun w hw => ?_
  rw [antid_word]
  refine On.neg (.single ⟨⟨by simpa [EndOK], ?_⟩, by simp [hw.len],
    by simp [hw.avoid, ha.symm]⟩)
  rw [List.head?_append_of_ne_nil]
  swap; · exact fun e => by simpa [e] using hw.len
  exact hw.legal.first

private theorem del_end (hw : X ∉ w) (ha : a ≠ X) {l : Letter} (hl : l ≠ X)
    (b : Letter) :
    del (pair X b) l (word (w ++ [a])) = if a = b then -word w else 0 := by
  induction w generalizing l with
  | nil =>
    rw [List.nil_append, del_cons]
    by_cases h : a = b
    · subst b; simp [pair, hl, ha]
    · simp [pair, ha, h]
  | cons c w ih =>
    simp at hw
    have hc : c ≠ X := Ne.symm hw.1
    have hn : head (w ++ [a]) ≠ X := by
      cases w
      · exact ha
      · exact fun e => hw.2 (List.mem_cons.mpr (.inl e.symm))
    rw [List.cons_append, del_cons, ih hw.2 hc]
    split <;> simp [pair, hc, hl, hn]

theorem On.D_antid (h : On (Face X n) P) (ha : a ≠ X) (b : Letter) :
    D X b (antid a P) = if a = b then P else 0 := by
  refine h.induct (by simp) ?_ ?_ ?_
  · intro w hw
    rw [antid_word,map_neg,D,del_end hw.avoid ha (by simp)]
    split <;> simp
  · intro _ _ h g; rw [map_add,map_add,h,g]; split <;> simp
  · intro _ h; rw [map_neg,map_neg,h]; split <;> simp

/-- Words without Y can be replaced simultaneously. -/
theorem On.replace (h : On (Face Y n) P) :
    ∃ Q, On (Face X n) Q ∧ P - Q ∈ kernel X := by
  induction n generalizing P with
  | zero =>
    refine ⟨P, h.mono fun w hw => ⟨hw.legal, hw.len, ?_⟩, by simp⟩
    simp [List.length_eq_zero_iff.mp hw.len]
  | succ n ih =>
    cases n with
    | zero =>
      refine ⟨P, h.mono fun w hw => ⟨hw.legal, hw.len, ?_⟩, by simp⟩
      obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp hw.len
      simpa [EndOK,eq_comm] using hw.legal.ok
    | succ n =>
      choose Q hQ hK using fun a =>
        ih (P := D X a P) (h.map fun w hw => (on_del _ _ w).mono fun _ hc => hc.face hw)
      obtain ⟨s,hx,hy,hs⟩ := finite_alphabet P
      have hout := On.sum fun a (ha : a ∈ s.erase X) => (hQ a).antid_face (Finset.mem_erase.mp ha).1
      refine ⟨_, hout, kernel_intro ?_ ?_⟩
      · rw [map_sub,h.face_Y_proj,hout.face_X_proj,sub_zero]
        exact Even.zero
      intro b hb
      rw [map_sub,map_sum,Finset.sum_congr rfl
        (fun a ha => (hQ a).D_antid (Finset.mem_erase.mp ha).1 b), Finset.sum_ite_eq']
      by_cases hbs : b ∈ s
      · rw [ite_eq_left (Finset.mem_erase.mpr ⟨hb,hbs⟩)]
        exact hK b
      · simp [hbs, hs.D_zero hx hy hbs]

end Confluence

namespace Confluence

open Letter
variable {a : Letter} {v w : W} {i j n : ℕ} {P Q : Poly}

/-! ## Safety -/

theorem Guard.mono (h : Guard i w) (hij : i ≤ j) : Guard j w := by
  intro u v e
  refine lt_of_le_of_lt (List.countP_mono_left ?_) (h u v e)
  rintro (_|_|k) _ <;> simp [live]
  omega

theorem Guard.safe (h : Guard i w) : Safe w := by
  induction w with
  | nil => trivial
  | cons a w ih =>
    cases a with
    | X => trivial
    | Y => simpa using h [] w rfl
    | Z j =>
      apply ih
      rintro u v rfl
      have hh := h (Z j :: u) v rfl
      rw [List.countP_cons, List.count_cons_of_ne (by simp)] at hh
      omega

private theorem live_drop (i : ℕ) (w : W) :
    w.countP (live i) = w.countP (live (i+1)) + w.count (Z i) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.countP_cons, List.countP_cons, List.count_cons, ih]
    cases a <;> simp [live]
    split_ifs <;> omega

theorem Cut.guard (hc : Cut (pair X (Z i)) Y w v) (hw : Guard i w) :
    Guard (i+1) v := by
  obtain ⟨x,a,y,rfl,rfl,h⟩ := hc
  intro u z he
  by_cases hin : ∃ t : W, u = x ++ t
  · obtain ⟨t,rfl⟩ := hin
    rw [List.append_assoc,List.append_cancel_left_eq] at he
    subst y
    have hb := hw (x ++ a :: t) z (by simp)
    rw [live_drop] at hb
    have zm : Z i ∈ x ++ a :: t := by
      by_contra hn
      simp at hn
      have hl : prev Y x ≠ Z i := by
        unfold prev
        cases e : x.getLast? with
        | none => simp
        | some => exact fun ee => hn.1 (ee ▸ List.mem_of_getLast? e)
      have hr : head (t ++ Y :: z) ≠ Z i := by
        cases t <;> simp at hn ⊢
        exact Ne.symm hn.2.2.1
      simp [pair,Ne.symm hn.2.1,hl,hr] at h
    have zp := List.count_pos_iff.mpr zm
    simp only [List.countP_append, List.count_append, List.countP_cons, List.count_cons] at hb zp ⊢
    have : (if a == X then 1 else 0) ≤ 1 := by split <;> decide
    omega
  · obtain ⟨t,rfl,he'⟩ := (List.append_eq_append_iff.mp he).resolve_left (by
      rintro ⟨t,ht,-⟩; exact hin ⟨t,ht⟩)
    cases t with
    | nil => exact (hin ⟨[], by simp⟩).elim
    | cons b t =>
      cases he'
      exact hw.mono (Nat.le_succ i) u (t ++ a :: y) (by simp)

theorem guard_twice (w : W) (i : ℕ) : Guard i (twice w) := by
  induction w with
  | nil =>
    intro u v h
    simp [twice] at h
  | cons a w ih =>
    rintro (_|⟨b,(_|⟨c,u⟩)⟩) v h
    · cases h
    · cases h; simp [live]
    obtain ⟨rfl,rfl,e⟩ : X = b ∧ a = c ∧ twice w = u ++ Y :: v := by simpa [twice] using h
    have := ih _ _ e
    rw [List.countP_cons,List.countP_cons,List.count_cons_self,List.count_cons]
    rw [show live i X = false from rfl, ite_eq_right (by decide : ¬false = true)]
    split <;> omega

/-! ## Shape of output -/

theorem Cut.gap {p : Weight} (h : Cut p Y w v) (hw : Gap X w) :
    Gap X v := by
  obtain ⟨u,a,t,rfl,rfl,h⟩ := h
  obtain ⟨hu,ht,-⟩ := List.isChain_append.mp hw
  refine hu.append (List.isChain_cons.mp ht).2 ?_
  rintro _ hx _ hy rfl rfl
  simp [prev,head,show _ = _ from hx,show _ = _ from hy] at h

variable {k : ℕ}

theorem Cut.good (hc : Cut (pair X (Z i)) Y w v) (hw : Good i (n+1) k w) :
    Good (i+1) n (k+1) v := by
  refine ⟨Nat.succ.inj (hc.length.symm.trans hw.len), ?_, hc.legal hw.legal,
    hc.gap hw.gap, hc.guard hw.guard⟩
  obtain ⟨u,a,t,rfl,rfl,-⟩ := hc
  have := hw.excess
  simp only [List.count_append,List.count_cons] at this ⊢
  split at this <;> omega

theorem Face.good_twice (h : Face X n w) (i : ℕ) :
    Good i (2*n) 0 (twice w) := by
  refine ⟨by simp [h.len], ?_, h.legal.twice_legal, ?_, guard_twice w i⟩
  · rw [← h.len, add_zero]
    clear h
    induction w with
    | nil => simp
    | cons a w ih =>
      rw [twice,List.count_cons_self,List.count_cons,List.length_cons]
      omega
  · have ha := h.avoid
    clear h
    induction w with
    | nil => exact List.isChain_nil
    | cons a w ih =>
      simp at ha
      rw [twice, Gap, List.isChain_cons, List.isChain_cons]
      exact ⟨by simpa using Ne.symm ha.1, fun _ _ h => (ha.1 h.symm).elim, ih ha.2⟩

namespace Red

theorem zero : Red i n k 0 := ⟨0,.zero,by simp⟩

theorem sub (h : Red i n k P) (g : Red i n k Q) : Red i n k (P - Q) := by
  obtain ⟨P',hp,h⟩ := h
  obtain ⟨Q',hq,g⟩ := g
  refine ⟨_,hp.sub hq,?_⟩
  rw [sub_sub_sub_comm]
  exact (kernel X).sub_mem h g

theorem mono {m k' : ℕ} (h : Red i n k P) (hi : i ≤ j) (hn : n = m) (hk : k ≤ k') :
    Red j m k' P := by
  obtain ⟨P',hp,h⟩ := h
  subst m
  exact ⟨P', hp.mono (fun w hw =>
    ⟨hw.len, hw.excess.trans (Nat.add_le_add_left hk _), hw.legal, hw.gap, hw.guard.mono hi⟩), h⟩

theorem cut (h : Red i (n+1) k P) : Red (i+1) n (k+1) (D X (Z i) P) := by
  obtain ⟨P',hp,h⟩ := h
  exact ⟨D X (Z i) P', hp.map (fun w hw => (on_del _ _ w).mono fun _ hc => hc.good hw),
    by rw [← map_sub]; exact kernel_D h (by simp)⟩

end Red

theorem Face.red_twice (h : Face Y n w) (i : ℕ) :
    Red i (2*n) 0 (word (twice w)) := by
  obtain ⟨P,hP,hK⟩ := (On.single h).replace
  refine ⟨doubleOp P,hP.map ?_,?_⟩
  · intro v hv; rw [double_word]; exact .single (hv.good_twice i)
  · rw [kernel_eq, ← double_word, ← map_sub]
    rw [kernel_eq] at hK
    exact kernel_double ((On.single h.legal).sub (hP.mono fun _ hv => hv.legal)) hK

/-! ## Odd-block step -/

private theorem cut_local (hw : Z i ∉ w) :
    cons X (del (pair X (Z i)) X (word (Z i :: w))) = correction i [] w := by
  rw [del_cons]
  cases w with
  | nil => simp [correction]
  | cons a w =>
    rw [del_missing (b := Z i) _ (by simp) hw]
    · by_cases ha : a = X
      · subst a; simp [pair,correction]
      · simp [pair,ha,correction]
    · intro j k hj hk; simp [pair,hj,hk]

private theorem cut_raise {u : W} (hu : Z i ∉ u) (hw : Z i ∉ w)
    {l : Letter} (hl : l ≠ Z i) :
    del (pair X (Z i)) l (word (u ++ X :: Z i :: w)) =
      correction i u w - word (u ++ Z i :: w) := by
  induction u generalizing l with
  | nil =>
    rw [List.nil_append, del_cons, cut_local hw]
    simp [pair, hl, sub_eq_add_neg]
  | cons a u ih =>
    simp at hu
    have ha : a ≠ Z i := Ne.symm hu.1
    rw [List.cons_append, del_cons, ih hu.2 ha]
    have hh : head (u ++ X :: Z i :: w) ≠ Z i := by
      cases u
      · simp
      · simp at hu
        exact Ne.symm hu.2.1
    simp [pair,hl,ha,hh]
    cases w <;> simp [correction]

theorem red_raise {u : W} (hu : Z i ∉ u) (hw : Z i ∉ w)
    (h : Red i (n+1) k (word (u ++ X :: Z i :: w)))
    (hc : Red (i+1) n (k+1) (correction i u w)) :
    Red (i+1) n (k+1) (word (u ++ Z i :: w)) := by
  have cut := h.cut
  rw [D,cut_raise hu hw (by simp)] at cut
  simpa using hc.sub cut

/-! ## Coding -/

theorem odds_cons (k : ℕ) (s : List ℕ) :
    odds (k :: s) = k % 2 + odds s := rfl

variable {s : List ℕ}

theorem map_colored (s : List ℕ) : (colored s).map merge = code s.reverse := by
  induction s with
  | nil => rfl
  | cons k s ih =>
    simp [colored, block, ih, code_append, code_singleton, merge]

theorem colored_legal (s : List ℕ) : Legal (colored s) ∧ Safe (colored s) := by
  have hy : Y ∉ colored s := by induction s <;> simp [colored,block, *]
  have hg : Guard 0 (colored s) := by
    intro u v he
    simp [he] at hy
  refine ⟨⟨endOK_merge.mp ?_, fun h => hy (List.mem_of_mem_head? h)⟩, hg.safe⟩
  rw [map_colored]
  exact code_end _

theorem colored_avoid (hi : s.length ≤ i) : Z i ∉ colored s := by
  induction s with
  | nil => simp [colored]
  | cons k s ih =>
    have ht : s.length < i := hi
    simp [colored,block,ht.ne',ih ht.le]

theorem twice_append (v w : W) : twice (v ++ w) = twice v ++ twice w := by
  induction v <;> simp [twice, *]

theorem twice_block (i k : ℕ) : twice (block i k) = block i (2*k+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show block i (k+1) = X :: block i k from rfl, twice, ih,
      show 2*(k+1)+1 = 2*k+1+1+1 by omega]
    rfl

theorem Start.nil (i : ℕ) : Start i [] :=
  ⟨⟨[],rfl,legal_nil,rfl,by simp⟩, by simp⟩

theorem Start.more (h : Start i w) (hj : j ≤ i) (hk : (k+1)%2 = 0) :
    Start j (w ++ block j k) := by
  constructor
  · obtain ⟨v,rfl,hv⟩ := h.base
    have hy : Y ∉ v ++ block j (k/2) := by simp [block,hv.avoid]
    exact ⟨_,by rw [twice_append,twice_block,show 2*(k/2)+1 = k by omega],
      ⟨by simp [EndOK,block],fun e => hy (List.mem_of_mem_head? e)⟩,rfl,hy⟩
  · intro l hl; simp [h.avoid l (hl.trans_le hj),block,hl.ne]

/-! ## Reduction -/

/-- Induct on the number of unprocessed blocks. -/
theorem Start.reduce (h : Start s.length w) (hs : ∀ k ∈ s, 0 < k) :
    Red s.length (w.length + s.sum) (odds s) (word (w ++ colored s)) := by
  induction s using (measure List.length).wf.induction generalizing w with
  | h s ih =>
    cases s with
    | nil =>
      obtain ⟨v,rfl,hv⟩ := h.base
      simpa [colored] using hv.red_twice 0
    | cons k s =>
      simp +contextual at hs
      obtain ⟨hk,hs⟩ := hs
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      rw [List.length_cons] at h ⊢
      rw [odds_cons,List.sum_cons,colored,Nat.succ_sub_one]
      have absorb (l : ℕ) (hl : (l+1)%2=0)
          (t : List ℕ) (lt : t.length ≤ s.length) (ht : ∀ k ∈ t, 0 < k) :
          Red t.length (w.length + (l+1+t.sum)) (odds t)
            (word ((w ++ List.replicate l X) ++ Z t.length :: colored t)) := by
        simpa [block,Nat.add_assoc] using ih t (Nat.lt_succ_of_le lt)
          (h.more (lt.trans (Nat.le_succ _)) hl) ht
      rw [block,List.append_assoc, ← List.append_assoc w]
      by_cases he : (k+1)%2=0
      · exact (absorb k he s le_rfl hs).mono (by omega) rfl (by omega)
      have he' : (k+1+1)%2=0 := by omega
      specialize absorb _ he'
      simp only [List.replicate_succ',List.append_assoc,List.cons_append,List.nil_append] at absorb
      rw [show _ % 2 + odds s = odds s + 1 by omega]
      refine red_raise ?_ (colored_avoid le_rfl) ?_ ?_
      · simp [h.avoid s.length (by omega)]
      · rw [List.append_assoc]
        exact (absorb s le_rfl hs).mono le_rfl (by omega) le_rfl
      cases s with
      | nil => exact Red.zero
      | cons l s =>
        simp at hs
        rw [List.sum_cons,List.length_cons,odds_cons]
        match l with
        | 0 => omega
        | 1 =>
          simp [colored,block,correction]
          exact (absorb s (by simp) hs.2).mono (by omega) (by omega) (by omega)
        | m+2 =>
          rw [colored,show block s.length (m+2-1) = X :: block s.length m by rfl]
          simp [correction]
          exact (absorb ((m+1) :: s) le_rfl (by simpa using hs.2)).mono (by simp)
            (by rw [List.sum_cons]; omega) (by rw [odds_cons]; omega)

/-- Combinatorial reduction for any (positively indexed) word. -/
theorem reduction (hs : ∀ k ∈ s, 0 < k) :
    ∃ w : W, w.map merge = code s ∧ w.length = s.sum ∧ Legal w ∧ Safe w ∧
      ∃ P, On (Good s.length s.sum (odds s)) P ∧ word w - P ∈ kernel Y := by
  have hm : (colored s.reverse).map merge = code s := by simp [map_colored]
  refine ⟨_, hm, ?_, (colored_legal _).1, (colored_legal _).2, ?_⟩
  · simpa [code_length hs] using congrArg List.length hm
  rw [← kernel_eq]
  simpa [Red] using (Start.nil _).reduce (s := s.reverse) (by simpa using hs)

end Confluence

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Hoffman_PolylogDeriv
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCharPResPadic _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCharPResPadicComplex _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCharPResQpbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instCharPResSubtypeMemIntermediateFieldPadic _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpaceSubtypeMemSubmonoidPrincipalOfT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompleteSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousAdd _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousConstSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousNeg _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instDiscreteTopologyTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFiniteTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalAddGroup _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalRing _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalSemiring _root_.OAI.NumberTheory.Transcendence.Curves.Series.instT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTotallyDisconnectedSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instUniformSpace _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_empty _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_letter _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_changeBasis _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_lift _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_liftLoop _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proPush _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_push _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_refPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_changeBasis _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_self _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_proLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.comparison_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.galMatrix_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_X _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_proLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_transportGL _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.orderGE_changeBasis _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_id _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_symm _root_.OAI.NumberTheory.Transcendence.Curves.Series.OrderGE.zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_X _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_mul _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_pow _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_inverse _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_magnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_principal _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_subst _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.basis_equivFun _root_.OAI.NumberTheory.Transcendence.Curves.Series.basis_repr _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_magnusImage_inv _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_mapImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_principal_inv _root_.OAI.NumberTheory.Transcendence.Curves.Series.coeffEquivₗ_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.coeffEquivₗ_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.coeffₗ_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.constr_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.eval_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.eval_X _root_.OAI.NumberTheory.Transcendence.Curves.Series.eval_expPoly _root_.OAI.NumberTheory.Transcendence.Curves.Series.exp_apply_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.exp_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.inverse_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_cons_cons _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_nil _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_pi_single _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.magnus_mem _root_.OAI.NumberTheory.Transcendence.Curves.Series.magnus_of _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_labelGL _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.mem_principal _root_.OAI.NumberTheory.Transcendence.Curves.Series.orderGE_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.orderGE_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.orderGE_succ_iff _root_.OAI.NumberTheory.Transcendence.Curves.Series.orderGE_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.pos_of_aug_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.pos_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_id _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_X _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_id _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_inverse _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.tail_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_inverse _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.aug_hol _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.hol_ordinary _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_coeff _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_residue _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_scaled _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.gauge_center _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.holonomySeries_app _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_refl _root_.OAI.NumberTheory.Transcendence.Curves.pathMatrix_deg _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.High.zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Z_c _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Z_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.aug_Δ _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.ia_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_bracket _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_delta _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.scale_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_c _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.LoopModel.aug_psi _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.aug_ad _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.aug_send _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_replicate _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_twice _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.carry_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.circ_zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_id _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.send_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.x_letter _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.merged_word
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Derivative of the auxiliary polylogarithms

For the confluence argument based on Minoru Hirose,
*Confluence relations, Hoffman basis over ℤ_(2), and the
Deligne–Drinfeld conjecture*, arXiv:2610.23719.

We prove the differential equation for G in terms of deletion
operators. To keep the analytic prerequisites light, we work
directly with the expansion f in the endpoint variable, say z:
it has a simple recursion under (z-p)∂_z, where p is the pole
associated to the leading letter.

With a correction for the moving endpoint pole (an arbitrary
left boundary label in the recursion), the error in the desired
equation satisfies the same recursion and zero initial data.
Then we take left boundary pole 1, sum the expansion at z=1,
and the correction vanishes in the sum.

We also identify this solution with the KZ path functions in
an appropriate special case.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

namespace Confluence

open Letter Filter Topology Finset
variable {a : Letter} {w : W} {t : ℝ} {P : Poly}

/-! ## Pole and velocity -/

theorem pole_deriv (ht : t ≠ 0) (a : Letter) :
    HasDerivAt (fun s => pole s a) (vel t a) t := by
  cases a
  · exact hasDerivAt_const ..
  · exact hasDerivAt_const ..
  · simpa [pole,vel] using hasDerivAt_inv ht

theorem pole_r (ht : t ≠ 0) (ha : a ≠ X) :
    pole t a * r a t = 1 := by cases a <;> simp_all [pole,r]

theorem ld_symm (t : ℝ) (a b : Letter) : ld t a b = ld t b a := by
  cases a <;> cases b <;> rfl

theorem ld_mul (ht : t ∈ Set.Ioo 0 1) (a b : Letter) :
    ld t a b * (pole t a - pole t b) = vel t a - vel t b := by
  have hn := ht.1.ne'
  have hn' := sub_ne_zero.mpr ht.2.ne
  cases a <;> cases b <;> simp [ld,wx,pair,wy,pole,vel] <;> field_simp <;> ring

theorem ld_continuous (a b : Letter) :
    ContinuousOn (fun t => ld t a b) (Set.Ioo 0 1) := by
  have hinv := continuousOn_id.inv₀ (fun (_ : ℝ) (ht : _ ∈ Set.Ioo 0 1) => ht.1.ne')
  exact ((hinv.mul continuousOn_const).add
    (((continuousOn_id.sub continuousOn_const).inv₀
      (fun _ ht => sub_ne_zero.mpr ht.2.ne)).mul continuousOn_const)).sub hinv

/-! ## Series recursion -/

theorem step_apply (p : ℝ) (g : ℕ → ℝ) (n : ℕ) :
    step p g n = n * g n - p * dz g n := rfl

theorem step_eq_zero {p : ℝ} {g : ℕ → ℝ} (hz : g 0 = 0) (h : step p g = 0) :
    g = 0 := by
  ext n
  change g n = 0
  induction n with
  | zero => exact hz
  | succ n ih =>
    by_cases hp : p = 0
    · simpa [hp,step_apply,show (n:ℝ)+1 ≠ 0 by positivity] using congrFun h (n+1)
    · simpa [step_apply,ih,hp,dz,show (n:ℝ)+1 ≠ 0 by positivity] using congrFun h n

theorem step_dz (p : ℝ) (g : ℕ → ℝ) :
    step p (dz g) = dz (step p g) - dz g := by
  ext; simp [step_apply,dz] <;> ring

theorem step_swap (p q : ℝ) (g : ℕ → ℝ) :
    step p g = step q g + (q-p) • dz g := by
  ext; simp [step_apply] <;> ring

theorem dz_nil (t : ℝ) : dz (f t []) = 0 := by ext; simp [dz]

theorem step_nil (p t : ℝ) : step p (f t []) = 0 := by
  ext n; cases n <;> simp [step_apply,dz_nil]

theorem f_mul (ha : a ≠ X) (t : ℝ) (w : W) (n : ℕ) :
    n * f t (a :: w) n = -(∑ m ∈ range n, r a t ^ (n-m) * f t w m) := by
  rcases n.eq_zero_or_pos with rfl|hn
  · simp
  rw [f_cons ha,mul_div_cancel₀ _ (by positivity)]

theorem step_f (ht : t ≠ 0) (hw : EndOK (a :: w)) :
    step (pole t a) (f t (a :: w)) = f t w := by
  ext n
  rw [step_apply]
  by_cases ha : a = X
  · subst a
    have hw' : w ≠ [] := fun e => (endOK_cons.mp hw).2 e rfl
    rw [pole,zero_mul,sub_zero,f_X]
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [hw']
    · rw [mul_div_cancel₀ _ (by positivity)]
  rw [f_mul ha, dz, ← Nat.cast_succ, f_mul ha, mul_neg, mul_sum, sum_range_succ,
    show n.succ-n = 1 by omega, pow_one, ← mul_assoc, pole_r ht ha, one_mul]
  have hm (m : ℕ) (hm : m ∈ range n) :
      pole t a * (r a t ^ (n.succ-m) * f t w m) = r a t ^ (n-m) * f t w m := by
    rw [Nat.succ_sub (mem_range.mp hm).le,pow_succ',mul_assoc,← mul_assoc (pole t a),
      pole_r ht ha, one_mul]
  rw [sum_congr rfl hm]
  abel

theorem ft_has (t : ℝ) (w : W) (n : ℕ) :
    HasDerivAt (fun s => f s w n) (ft t w n) t :=
  ((differentiable_f w n) t).hasDerivAt

theorem ft_nil (t : ℝ) : ft t [] = 0 := by ext; simp [ft]

theorem ft_zero (t : ℝ) (w : W) : ft t w 0 = 0 := by simp [ft]

theorem step_ft (ht : t ≠ 0) (hw : EndOK (a :: w)) :
    step (pole t a) (ft t (a :: w)) =
      ft t w + vel t a • dz (f t (a :: w)) := by
  ext n
  have h := ((ft_has t (a :: w) n).const_mul (n : ℝ)).sub
    ((pole_deriv ht a).mul ((ft_has t (a :: w) (n+1)).const_mul (n+1 : ℝ)))
  have e := (ft_has t w n).unique (h.congr_of_eventuallyEq (by
    filter_upwards [eventually_ne_nhds ht] with s hs using congrFun (step_f hs hw).symm n))
  simp [step_apply,e,dz]
  ring

/-! ## Differential formula -/

theorem step_extended (ht : t ≠ 0) (h : On (fun v => EndOK (a :: v)) P) :
    step (pole t a) (extend (f t) (cons a P)) = extend (f t) P := by
  refine h.induct (by simp) ?_ ?_ ?_
  · intro w hw; rw [cons_word,extend_word,extend_word,step_f ht hw]
  · intro _ _ h g; simp only [map_add,h,g]
  · intro _ h; simp only [map_neg,h]

theorem step_del (ht : t ≠ 0) (hw : EndOK w) (a : Letter) (p : Weight) :
    step (pole t a) (extend (f t) (cons a (del p a (word w)))) =
      extend (f t) (del p a (word w)) :=
  step_extended ht ((on_del p a w).mono fun _ hc => hc.cons_end_ok hw)

theorem del_X_zero (p : Weight) (t : ℝ) (w : W) :
    extend (f t) (del p X (word w)) 0 = 0 := by
  refine (on_del p X w).induct (by simp) ?_ ?_ ?_
  · rintro _ ⟨u,a,v,-,rfl,h⟩
    rw [extend_word,f_zero,ite_eq_right]
    intro e; obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp e; exact h rfl
  · intro _ _ h g; simp [h,g]
  · intro _ h; simp [h]

theorem err_cons (ht : t ∈ Set.Ioo 0 1) (hw : EndOK (a :: w)) (l : Letter) :
    err t l (a :: w) =
      ft t (a :: w) + ld t a (head w) • f t w + vel t a • dz (f t (a :: w))
      - t⁻¹ • extend (f t) (cons a (del wx a (word w)))
      - (t-1)⁻¹ • extend (f t) (cons a (del wy a (word w))) := by
  rw [err,step_swap _ (pole t a),step_f ht.1.ne' hw,head_cons,ld_symm t l,
    smul_add,smul_smul,ld_mul ht,del_cons,del_cons]
  simp only [map_add,map_zsmul,extend_word]
  rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ]
  unfold ld
  simp only [Int.cast_sub]
  module

theorem err_zero (ht : t ∈ Set.Ioo 0 1) (hw : EndOK w) (l : Letter) :
    err t l w = 0 := by
  induction w generalizing l with
  | nil => simp [err,ft_nil,step_nil,dz_nil]
  | cons a w ih =>
    refine step_eq_zero (p := pole t a) ?_ ?_
    · rw [err_cons ht hw,← err_cons ht hw X]
      simp [err,vel,pole,step_apply,ft_zero,del_X_zero]
    · have hw' := (endOK_cons.mp hw).1
      have hn := ht.1.ne'
      rw [err_cons ht hw]
      simp only [map_add,map_sub,map_smul,step_ft hn hw,step_dz,step_f hn hw,
        step_del hn hw']
      rw [← ih hw' a,err,smul_sub]
      abel

/-! ## Sum the series -/

theorem ps_step (g : ℕ → ℝ) (k : ℕ) :
    ps k (step 1 g) = -(k * g k) := by
  change (∑ n ∈ range k, step 1 g n) = _
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,ih,step_apply,dz,Nat.cast_succ]
    ring

theorem ps_has (hw : EndOK w) (ht : t ∈ Set.Ioo 0 1) (k : ℕ) :
    HasDerivAt (fun s => ps k (f s w))
      (t⁻¹ * ps k (extend (f t) (del wx Y (word w)))
       + (t-1)⁻¹ * ps k (extend (f t) (del wy Y (word w)))
       + ld t Y (head w) * (k * f t w k)) t := by
  have h : HasDerivAt (fun s => ps k (f s w)) (ps k (ft t w)) t :=
    HasDerivAt.fun_sum (fun n (_ : n ∈ range k) => ft_has t w n)
  have e := congrArg (ps k) (err_zero ht hw Y)
  simp [err,vel,pole,ps_step] at e
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  linear_combination -e

private theorem joint {F : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {s : Set ℝ}
    (h : TendstoUniformlyOn F g atTop s)
    (hc : ContinuousOn g s) (hs : s ∈ 𝓝 t) :
    Tendsto (fun p : ℕ × ℝ => F p.1 p.2) (atTop ×ˢ 𝓝 t) (𝓝 (g t)) := by
  refine ((hc.continuousAt hs).tendsto.comp tendsto_snd).congr_uniformity ?_
  intro U hU
  exact prod_mono le_rfl (le_principal_iff.mpr hs) (h.tendstoUniformlyOnFilter U hU)

theorem On.ps_joint (h : On Legal P) (ht : t ∈ Set.Ioo 0 1) :
    Tendsto (fun p : ℕ × ℝ => ps p.1 (extend (f p.2) P))
      (atTop ×ˢ 𝓝 t) (𝓝 (extend G P t)) := by
  refine h.induct (by simp) ?_ ?_ ?_
  · intro w hw
    simp only [extend_word]
    obtain ⟨A,lt,hA⟩ := exists_between ht.2
    have hu : Usable w A := .inl ⟨(ht.1.trans lt).le,hA⟩
    exact joint (hw.uniform hu) (hw.continuousOn hu) (Icc_mem_nhds ht.1 lt)
  · intro _ _ h g; simp only [map_add,Pi.add_apply]; exact h.add g
  · intro _ h; simp only [map_neg,Pi.neg_apply]; exact h.neg

private theorem joint_deriv {F F' : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {d : ℝ}
    (h : ∀ᶠ s in 𝓝 t, ∀ k, HasDerivAt (F k) (F' k s) s)
    (hg : ∀ᶠ s in 𝓝 t, Tendsto (fun k => F k s) atTop (𝓝 (g s)))
    (hd : Tendsto (fun p : ℕ × ℝ => F' p.1 p.2) (atTop ×ˢ 𝓝 t) (𝓝 d)) :
    HasDerivAt g d t := by
  refine hasDerivAt_of_tendstoUniformlyOnFilter (f' := F') (g' := fun _ => d) ?_ ?_ hg
  · have hh : Tendsto (fun p : ℕ × ℝ => (d,F' p.1 p.2)) (atTop ×ˢ 𝓝 t)
        (uniformity ℝ) := tendsto_uniformity_iff_dist_tendsto_zero.mpr (by
          simpa using (tendsto_const_nhds (x := d)).dist hd)
    exact fun _ hU => hh hU
  · filter_upwards [tendsto_snd.eventually h] with p hp using hp p.1

theorem Legal.deriv (hw : Legal w) (ht : t ∈ Set.Ioo 0 1) :
    HasDerivAt (G w)
      (t⁻¹ * extend G (del wx Y (word w)) t +
       (t-1)⁻¹ * extend G (del wy Y (word w)) t) t := by
  refine joint_deriv ((isOpen_Ioo.eventually_mem ht).mono (fun s hs => ps_has hw.ok hs)) ?_ ?_
  · filter_upwards [isOpen_Ioo.eventually_mem ht] with s hs using
      (hw.summable (.inl ⟨hs.1.le,hs.2⟩)).hasSum.tendsto_sum_nat
  · obtain ⟨A,lt,hA⟩ := exists_between ht.2
    have hu : Usable w A := .inl ⟨(ht.1.trans lt).le,hA⟩
    have hd := joint (hw.decay hu) continuousOn_const (Icc_mem_nhds ht.1 lt)
    have hc := (ld_continuous Y (head w)).continuousAt (isOpen_Ioo.mem_nhds ht)
    have sx := ((On.single hw).del_legal wx).ps_joint ht
    have sy := ((On.single hw).del_legal wy).ps_joint ht
    simpa only [Function.comp_apply,mul_zero,add_zero] using
      (((tendsto_snd.inv₀ ht.1.ne').mul sx).add
        (((tendsto_snd.sub_const 1).inv₀ (sub_ne_zero.mpr ht.2.ne)).mul sy)).add
        ((hc.tendsto.comp tendsto_snd).mul hd)

theorem On.deriv (h : On Legal P) (ht : t ∈ Set.Ioo 0 1) :
    HasDerivAt (extend G P)
      (t⁻¹ * extend G (del wx Y P) t + (t-1)⁻¹ * extend G (del wy Y P) t) t := by
  refine h.induct ?_ ?_ ?_ ?_
  · simp
  · intro w hw; rw [extend_word]; exact hw.deriv ht
  · intro _ _ h g; simp only [map_add,Pi.add_apply,mul_add]
    rw [add_add_add_comm]; exact h.add g
  · intro _ h; simp only [map_neg,Pi.neg_apply,mul_neg,← neg_add]; exact h.neg

/-! ## Kernel -/

theorem del_sum {ι : Type*} (s : Finset ι) (p : ι → Weight) (l : Letter) (P : Poly) :
    del (∑ i ∈ s, p i) l P = ∑ i ∈ s, del (p i) l P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [del_zero]
  | @insert i s hi ih => rw [sum_insert hi,sum_insert hi,del_add,ih]

private theorem wy_eq (s : Finset Letter) (a b : Letter) (ha : a ∈ s) (hb : b ∈ s) :
    wy a b = (∑ i ∈ (s.erase X).erase Y, pair Y i) a b := by
  simp only [Finset.sum_apply]
  cases a <;> cases b <;> simp [wy,pair,ha,hb]

theorem kernel_wx (h : P ∈ kernel Y) : del wx Y P ∈ kernel Y :=
  kernel_D h (by simp)

theorem kernel_wy (h : P ∈ kernel Y) : del wy Y P ∈ kernel Y := by
  obtain ⟨s,hx,hy,hs⟩ := finite_alphabet P
  rw [hs.del_congr_alphabet hx hy (wy_eq s),del_sum]
  exact (kernel Y).sum_mem fun _ hi => kernel_D h (mem_erase.mp hi).1

end Confluence

/-! ## Identification with KZ functions -/

open OAI.NumberTheory.Transcendence.Curves Filter Topology

namespace RegAt

open Polynomial
variable {f g : ℝ → ℂ} {x y : ℂ}

theorem add (h : RegAt f x) (h' : RegAt g y) :
    RegAt (f + g) (x + y) := by
  obtain ⟨p,hx,h⟩ := h
  obtain ⟨q,hy,h'⟩ := h'
  exact ⟨p+q,by simp [hx,hy],by simpa only [Pi.add_apply,eval_add,add_sub_add_comm,add_zero]
    using (h.add h')⟩

theorem const_mul (h : RegAt f x) (c : ℂ) :
    RegAt (fun t => c * f t) (c*x) := by
  obtain ⟨p,hx,h⟩ := h
  exact ⟨C c * p,by simp [hx], by simpa [mul_sub] using h.const_mul c⟩

theorem neg (h : RegAt f x) : RegAt (-f) (-x) := by
  simpa [Pi.neg_def] using h.const_mul (-1)

theorem of_tendsto (h : Tendsto f (𝓝[<] 1) (𝓝 x)) : RegAt f x :=
  ⟨C x,by simp,by simpa using h.sub_const x⟩

theorem add_error (h : RegAt f x) (he : Tendsto (g - f) (𝓝[<] 1) (𝓝 0)) :
    RegAt g x := by simpa using (of_tendsto he).add h

theorem congr (h : RegAt f x) (he : Set.EqOn f g (Set.Ioo 0 1)) : RegAt g x := by
  apply h.add_error
  apply tendsto_const_nhds.congr'
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  simp [he ht]

private theorem reg_zero_unique (h : RegAt 0 x) : x = 0 := by
  obtain ⟨p,hx,h⟩ := h
  let L (t : ℝ) : ℂ := Real.log (1-t)
  have hlim : Tendsto (fun t => p.eval (L t)) (𝓝[<] 1) (𝓝 0) := by simpa [L] using h.neg
  rcases le_or_gt p.degree 0 with hdeg|hdeg
  · rw [eq_C_of_degree_le_zero hdeg] at hx hlim
    simp at hx
    simp only [eval_C] at hlim
    exact hx.symm.trans (tendsto_nhds_unique tendsto_const_nhds hlim)
  · have sub : Tendsto (fun t : ℝ => 1-t) (𝓝[<] 1) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · rw [← sub_self (1:ℝ)]
        exact (tendsto_id'.mpr nhdsWithin_le_nhds).const_sub 1
      · filter_upwards [self_mem_nhdsWithin] with t ht using sub_pos.mpr (show t < 1 from ht)
    have norm_top : Tendsto (fun t => ‖L t‖) (𝓝[<] 1) atTop := by
      simp only [L,Complex.norm_real,Real.norm_eq_abs]
      exact tendsto_abs_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp sub)
    exact False.elim (hlim.norm.not_tendsto (disjoint_nhds_atTop _)
      (p.tendsto_norm_atTop hdeg norm_top))

theorem unique (h : RegAt f x) (h' : RegAt f y) : x = y :=
  sub_eq_zero.mp (reg_zero_unique (by simpa [sub_eq_add_neg] using h.add h'.neg))

end RegAt

theorem eq_path {f g : ℝ → ℂ} {x : ℂ}
    (hf : Tendsto f (𝓝[>] 0) (𝓝 x)) (hg : Tendsto g (𝓝[>] 0) (𝓝 x))
    (h : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∃ d : ℂ, HasDerivAt f d t ∧ HasDerivAt g d t) :
    Set.EqOn f g (Set.Ioo 0 1) := by
  have hd (t) (ht : t ∈ Set.Ioo (0:ℝ) 1) : HasDerivAt (f-g) 0 t := by
    obtain ⟨d,hf,hg⟩ := h t ht
    simpa using hf.sub hg
  intro t ht
  suffices (f-g) t = x - x by simpa [sub_eq_zero] using this
  refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds (hf.sub hg) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun u hu => (hd u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hd u hu).deriv) ht hs

open Confluence Letter

private theorem aux_deriv (b : Bool) (v : List Bool)
    (hv : (b :: v).getLast? ≠ some false) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    HasDerivAt (fun t => (G ((b :: v).map aux) t : ℂ))
      ((G (v.map aux) t : ℂ) / (t - if b then 1 else 0)) t := by
  have hm : Y ∉ aux b :: v.map aux := by
    change Y ∉ (b :: v).map aux
    intro h
    obtain ⟨a,_,e⟩ := List.mem_map.mp h
    cases a <;> cases e
  have hx : ∀ i j, i ≠ Y → j ≠ Y → wx i j = 0 :=
    fun i j hi hj => by simp [wx,pair,hi,hj]
  have hy : ∀ i j, i ≠ Y → j ≠ Y → wy i j = 0 := by
    intro i j hi hj
    cases i <;> cases j <;> first | rfl | contradiction
  have hd := (legal_aux hv).deriv ht
  rw [List.map_cons,del_missing hx (by simp) hm,del_missing hy (by simp) hm] at hd
  cases b <;> simpa [wx,pair,wy,aux,div_eq_mul_inv,mul_comm] using hd.ofReal_comp

variable {A : Words ℂ Bool} {F : List Bool → ℝ → ℂ} {v : List Bool}

theorem IsKZPath.aux_eq (h : IsKZPath A F) (hv : v.getLast? ≠ some false) :
    Set.EqOn (F v) (fun t => (G (v.map aux) t : ℂ)) (Set.Ioo 0 1) := by
  induction v with
  | nil => exact fun t ht => by simp [h.nil ht]
  | cons b v ih =>
    have he : (b :: v).getLast? = some true := by simpa [List.getLast?_cons] using hv
    have hp : ¬IsPure ((b :: v).map aux) :=
      fun hp => hp 0 (List.mem_map.mpr ⟨true,List.mem_of_getLast? he,rfl⟩)
    apply eq_path (h.at_zero _ he)
    · simpa only [Complex.ofReal_zero,G_at_zero hp] using (legal_aux hv).at_zero.ofReal
    intro t ht
    have hv' : v.getLast? ≠ some false :=
      fun e => hv (by simp [List.getLast?_cons,e])
    exact ⟨_,h.deriv _ _ ht,by rw [ih hv' ht]; exact aux_deriv b v hv ht⟩

theorem IsKZ.reg_aux (h : IsKZ A) (hv : v.getLast? ≠ some false) :
    RegAt (fun t => (G (v.map aux) t : ℂ)) (A v) := by
  obtain ⟨F,hF⟩ := h.path
  exact (hF.regularize v).congr (hF.aux_eq hv)

theorem IsKZ.reg_safe (h : IsKZ A) {w : W} (hw : Legal w) (hs : Safe w) :
    RegAt (fun t => (G w t : ℂ)) (A (w.map merge)) := by
  apply (h.reg_aux (endOK_merge.mpr hw.ok)).add_error
  simpa [Pi.sub_def,merged] using (hs.merger hw).ofReal

theorem IsKZ.aux_value (h : IsKZ A) (hv : v.getLast? ≠ some false)
    (hh : v.head? ≠ some true) :
    A v = (G (v.map aux) 1 : ℂ) := by
  apply (h.reg_aux hv).unique
  exact RegAt.of_tendsto ((legal_aux hv).at_one (by
    rw [List.head?_map]
    cases e : v.head? with
    | none => rfl
    | some b =>
      cases b
      · rfl
      · exact (hh e).elim)).ofReal

theorem IsKZ.pure_value (h : IsKZ A) {w : W} (hw : Legal w) (hp : IsPure w) :
    A (w.map merge) = (G w 0 : ℂ) := by
  have hs : Safe w := by
    cases w with
    | nil => trivial
    | cons a w =>
      rcases hp.base (List.mem_cons_self (a := a)) with rfl|rfl
      · trivial
      · exact (hw.first rfl).elim
  apply (h.reg_safe hw hs).unique
  have e (t : ℝ) : G w t = G w 0 := by
    exact tsum_congr fun n => (hp.f_invariant t n).trans (hp.f_invariant 0 n).symm
  exact RegAt.of_tendsto (tendsto_const_nhds.congr fun t => congrArg _ (e t).symm)

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Hoffman_Series
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.antid_word _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.cons_word _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.del_nil _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.double_word _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.extend_word _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.head_cons _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.head_nil _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.head_twice _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.len_block _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.length_twice _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.merged_word _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.prev_cons _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.prev_nil _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.twice_nil _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.twice_pure _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.word_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Multiple zeta series convergence

We check it using the coefficient bounds and at the same time relate the
three-letter series to actual MZVs.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

namespace SeriesProof

open Finset Filter Topology
open Confluence Letter

variable {d : ℕ}

theorem mono_box (d : ℕ) : Monotone (box d) :=
  fun _ _ h _ hm => mem_box.mpr fun i => (mem_box.mp hm i).trans_le h

theorem tendsto_box (d : ℕ) : Tendsto (box d) atTop atTop := by
  refine tendsto_atTop.2 fun s => ?_
  change ∀ᶠ n in atTop, ∀ ⦃m⦄, m ∈ s → m ∈ box d n
  rw [eventually_all_finset]
  intro m _
  simp only [mem_box, Below]
  exact eventually_all.mpr fun _ => eventually_gt_atTop _

theorem mem_box_succ {m : Tuple (d+1)} {n : ℕ} :
    m ∈ box (d+1) n ↔ m.val (Fin.last d) < n :=
  mem_box.trans ⟨fun h => h _, fun h _ => (m.2.monotone (Fin.le_last _)).trans_lt h⟩

theorem box_zero (d : ℕ) : box (d+1) 0 = ∅ := by ext; simp [mem_box_succ]

theorem mem_box_diff {m : Tuple (d+1)} {n : ℕ} :
    m ∈ box (d+1) (n+1) \ box (d+1) n ↔ m.val (Fin.last d) = n := by
  rw [Finset.mem_sdiff, mem_box_succ, mem_box_succ]; omega

theorem partialValue_diff (s : Fin (d+1) → ℕ) (n : ℕ) :
    partialValue s (n+1) - partialValue s n =
      partialValue (fun i => s i.castSucc) n / (n+1) ^ s (Fin.last d) := by
  unfold partialValue
  rw [← sum_sdiff_eq_sub (mono_box _ (Nat.le_succ n)), sum_div]
  refine sum_bij' (fun x _ => init x) snoc ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact mem_box.mpr fun i => (x.2 (Fin.castSucc_lt_last i)).trans_eq (mem_box_diff.mp hx)
  · intro y hy
    rw [mem_box_diff]
    simp [snoc]
  · intro x hx
    apply Subtype.ext; funext i
    cases i using Fin.lastCases <;> simp [snoc, init, mem_box_diff.mp hx]
  · intro y hy
    apply Subtype.ext; funext i
    simp [init, snoc]
  · intro x hx
    rw [Fin.prod_univ_castSucc, mem_box_diff.mp hx, mul_one_div]
    rfl

theorem partialValue_empty (s : Fin 0 → ℕ) (n : ℕ) : partialValue s n = 1 := by
  let x : Tuple 0 := ⟨Fin.elim0, fun {i} => Fin.elim0 i⟩
  have : box 0 n = {x} := by
    ext y
    rw [mem_box, mem_singleton]
    exact iff_of_true (fun i => Fin.elim0 i) (Subsingleton.elim ..)
  simp [partialValue, this]

theorem partialValue_zero (s : Fin (d+1) → ℕ) : partialValue s 0 = 0 := by
  simp [partialValue, box_zero]

theorem partialValue_cast {e : ℕ} (h : d = e) (s : Fin d → ℕ) :
    partialValue s = partialValue (fun i => s (Fin.cast h.symm i)) := by subst e; rfl

theorem partial_append_diff (s : List ℕ) (k n : ℕ) :
    partialValue (s ++ [k]).get (n+1) - partialValue (s ++ [k]).get n =
      partialValue s.get n / (n+1) ^ k := by
  have h : (s ++ [k]).length = s.length + 1 := by simp
  rw [partialValue_cast h, partialValue_diff]
  have h' : (fun i => (s ++ [k]).get (Fin.cast h.symm i.castSucc)) = s.get := by
    funext i; simp
  rw [h']
  simp

theorem partial_append_zero (s : List ℕ) (k : ℕ) :
    partialValue (s ++ [k]).get 0 = 0 := by
  have h : (s ++ [k]).length = s.length + 1 := by simp
  rw [partialValue_cast h, partialValue_zero]

/-- A block of weight k gives cumulative summation with denominator exponent k. -/
theorem f_block (w : W) {k : ℕ} (hk : k > 0) (n : ℕ) :
    f 1 ((code [k]).map aux ++ w) (n+1) =
      -(∑ i ∈ range (n+1), f 1 w i) / (n+1)^k := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [code_singleton]
    simp [aux, f_cons, r]
  | succ k hk ih =>
    rw [show code [k+1] = false :: code [k] by
      rw [code_singleton, code_singleton, show k+1-1 = k-1+1 by omega,
        List.replicate_succ, List.cons_append]]
    rw [List.map_cons, aux, List.cons_append, f_X, ih, div_div, pow_succ, Nat.cast_add_one]

theorem partial_identity (s : List ℕ) (hs : ∀ k ∈ s, 0 < k) (n : ℕ) :
    ∑ i ∈ range (n+1), f 1 ((code s).map aux) i = (-1)^s.length * partialValue s.get n := by
  induction s using List.reverseRecOn generalizing n with
  | nil =>
    rw [show partialValue ([] : List ℕ).get n = 1 from partialValue_empty _ _]
    simp
  | append_singleton s k ih =>
    simp [or_imp, forall_and] at hs
    induction n with
    | zero =>
      rw [partial_append_zero]
      simp [code_append, code_singleton]
    | succ n hn =>
      rw [sum_range_succ, hn, code_append, List.map_append, f_block _ hs.2, ih hs.1]
      rw [show (-1 : ℝ) ^ (s ++ [k]).length = (-1)^s.length * (-1) by simp [pow_succ],
        sub_eq_iff_eq_add.mp (partial_append_diff s k n)]
      ring

end SeriesProof

open SeriesProof Filter Topology Confluence

variable {s : List ℕ}

theorem Admissible.usable (hs : Admissible s) : Usable ((code s).map aux) 1 := by
  refine .inr ⟨rfl, ?_⟩
  rw [List.head?_map]
  have := hs.code_head
  rcases h : (code s).head? with _|(_|_) <;> simp_all [aux]

theorem mzvTerm_pos (s : List ℕ) (m) : 0 < mzvTerm s m :=
  Finset.prod_pos fun _ _ => by positivity

theorem Admissible.hasSum (hs : Admissible s) :
    HasSum (mzvTerm s) ((-1)^s.length * G ((code s).map aux) 1) := by
  let S (T : Finset (Tuple s.length)) := ∑ m ∈ T, mzvTerm s m
  have hmono : Monotone S := fun _ _ h =>
    Finset.sum_le_sum_of_subset_of_nonneg h (fun m _ _ => (mzvTerm_pos s m).le)
  let w := (code s).map aux
  have hf : HasSum (f 1 w) (G w 1) := ((legal_aux (code_end s)).summable hs.usable).hasSum
  have hp : Tendsto (fun n => S (box _ n)) atTop (𝓝 ((-1)^s.length * G w 1)) := by
    refine (((hf.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))).const_mul _).congr
      (fun n => ?_)
    dsimp only [Function.comp_apply, w]
    rw [partial_identity s hs.1, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul,
      one_pow, one_mul]
    rfl
  change Tendsto S atTop (𝓝 _)
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨n, hn⟩ := (hp.eventually (lt_mem_nhds ha)).exists
    filter_upwards [eventually_ge_atTop (box s.length n)] with T hT
    exact hn.trans_le (hmono hT)
  · refine Eventually.of_forall fun T => lt_of_le_of_lt ?_ ha
    refine ge_of_tendsto hp ?_
    filter_upwards [(tendsto_box s.length).eventually (eventually_ge_atTop T)]
      with n hn using hmono hn

theorem Admissible.G_eq (hs : Admissible s) :
    G ((code s).map aux) 1 = (-1)^s.length * mzv s := by
  rw [mzv, hs.hasSum.tsum_eq, ← mul_assoc, ← mul_pow]; simp

@[simp] theorem mzv_nil : mzv [] = 1 := by
  simpa using admissible_nil.G_eq.symm

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Hoffman_Confluence
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpaceSubtypeMemSubmonoidPrincipalOfT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompleteSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousAdd _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousConstSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousNeg _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instDiscreteTopologyTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFiniteTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalAddGroup _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalRing _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalSemiring _root_.OAI.NumberTheory.Transcendence.Curves.Series.instT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTotallyDisconnectedSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instUniformSpace _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_empty _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_letter _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_changeBasis _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_lift _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_liftLoop _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proPush _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_push _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_refPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_changeBasis _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_self _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_proLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.comparison_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.galMatrix_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_X _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_proLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_transportGL _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.orderGE_changeBasis _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_id _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_symm _root_.OAI.NumberTheory.Transcendence.Curves.Series.OrderGE.zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_X _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_mul _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_pow _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_inverse _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_magnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_principal _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_subst _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.basis_equivFun _root_.OAI.NumberTheory.Transcendence.Curves.Series.basis_repr _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_magnusImage_inv _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_mapImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_principal_inv _root_.OAI.NumberTheory.Transcendence.Curves.Series.coeffEquivₗ_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.coeffEquivₗ_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.coeffₗ_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.constr_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.eval_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.eval_X _root_.OAI.NumberTheory.Transcendence.Curves.Series.eval_expPoly _root_.OAI.NumberTheory.Transcendence.Curves.Series.exp_apply_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.exp_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.inverse_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_cons_cons _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_nil _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_pi_single _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.magnus_mem _root_.OAI.NumberTheory.Transcendence.Curves.Series.magnus_of _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_labelGL _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.mem_principal _root_.OAI.NumberTheory.Transcendence.Curves.Series.orderGE_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.orderGE_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.orderGE_succ_iff _root_.OAI.NumberTheory.Transcendence.Curves.Series.orderGE_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.pos_of_aug_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.pos_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_id _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_X _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_id _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_inverse _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.tail_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_inverse _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.aug_hol _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.hol_ordinary _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_coeff _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_residue _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_scaled _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.gauge_center _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.holonomySeries_app _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_refl _root_.OAI.NumberTheory.Transcendence.Curves.pathMatrix_deg _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.High.zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Z_c _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Z_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.aug_Δ _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.ia_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_bracket _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_delta _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.scale_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_c _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.LoopModel.aug_psi _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.aug_ad _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.aug_send _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_replicate _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_twice _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.carry_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.circ_zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_id _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.send_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.x_letter
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Confluence relation

Based on Minoru Hirose, *Confluence relations, Hoffman basis over
ℤ_(2), and the Deligne–Drinfeld conjecture*, arXiv:2610.23719.

Here we deduce the needed relation from differential equations.
Namely, for a homogeneous legal kernel element supported on safe
words, the merged value belongs to twice the lattice of associator
coefficients of that weight. Indeed, by the merger bound, that
value is the regularized limit; meanwhile by recursion, the whole
function can be expressed as a combination of KZ path functions
with coefficients in twice the lattice.

We also record here the realization formula for actual multiple zeta
values.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

open OAI.NumberTheory.Transcendence.Curves

variable {A : Words ℂ Bool}

theorem IsKZ.mzv (h : IsKZ A) {s : List ℕ} (hs : Admissible s) :
    A (code s) = (-1) ^ s.length * (mzv s : ℂ) := by
  rw [h.aux_value (code_end s) hs.code_head, hs.G_eq]
  push_cast
  rfl

/-! ## Spaces -/

variable {x y : ℂ} {m n : ℕ}

section
variable {R : Type*} [CommRing R] [Algebra R ℂ]

theorem coeff_mem {w : List Bool} (hw : w.length = n) :
    A w ∈ coeffSpace R A n := Submodule.subset_span ⟨w,hw,rfl⟩

theorem shuffleSum_mem (S : Submodule R ℂ) {f : List Bool → ℂ} {u v : List Bool}
    (hf : ∀ w ∈ shuffles u v, f w ∈ S) :
    shuffleSum f u v ∈ S := by
  apply list_sum_mem
  intro x hx
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
  exact hf w hw

theorem IsKZ.mul_mem (h : IsKZ A) (hx : x ∈ coeffSpace R A m)
    (hy : y ∈ coeffSpace R A n) :
    x * y ∈ coeffSpace R A (m+n) := by
  refine Submodule.span_induction₂ (p := fun x y _ _ => x*y ∈ coeffSpace R A (m+n))
    ?_ (by simp) (by simp) ?_ ?_ ?_ ?_ hx hy
  · rintro _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
    rw [← h.shuffle]
    exact shuffleSum_mem _ fun _ hw =>
      coeff_mem ((length_of_mem_shuffles hw).trans (congrArg₂ _ hu hv))
  · intros; rw [add_mul]; exact add_mem ‹_› ‹_›
  · intros; rw [mul_add]; exact add_mem ‹_› ‹_›
  · intros; rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ‹_›
  · intros; rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ‹_›

end

namespace Confluence

open Filter Topology Letter

theorem even_of_double (hx : x ∈ coeffSpace ℤ A n) : x + x ∈ evenSpace A n := by
  rw [← two_smul ℤ]
  exact Submodule.smul_mem_smul (Ideal.subset_span (by simp)) hx

theorem even_mul (h : IsKZ A) (hx : x ∈ evenSpace A m) (hy : y ∈ coeffSpace ℤ A n) :
    x*y ∈ evenSpace A (m+n) := by
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro r hr z hz; rw [smul_mul_assoc]
    exact Submodule.smul_mem_smul hr (h.mul_mem hz hy)
  · intro _ _ hf hg; rw [add_mul]; exact add_mem hf hg

/-! ## Specialization at 0 -/

variable {P : Poly} {p : W → Prop}

theorem On.merged_mem (h : On p P) (S : Submodule ℤ ℂ)
    (hw : ∀ w, p w → A (w.map merge) ∈ S) :
    mergedValue A P ∈ S :=
  h.induct (by simp) (fun w hp => by rw [merged_word]; exact hw w hp)
    (fun _ _ hf hg => by rw [map_add]; exact add_mem hf hg)
    (fun _ hf => by rw [map_neg]; exact neg_mem hf)

theorem On.proj_on (h : On p P) : On p (proj P) :=
  h.map fun w hw => by
    by_cases hp : IsPure w
    · rw [hp.proj_eq]; exact .single hw
    · rw [proj_eq_zero hp]; exact .zero

theorem On.halve (h : On p (P + P)) : On p P := by
  intro w hw
  apply h
  rw [Finsupp.add_apply]
  omega

theorem On.initial_even (h : On (fun w => w.length = n) P)
    (hk : P ∈ kernel Y) : initial A P ∈ evenSpace A n := by
  obtain ⟨Q,hQ⟩ := kernel_proj hk
  have hs := h.proj_on
  rw [hQ] at hs
  rw [initial,hQ,map_add]
  exact even_of_double (hs.halve.merged_mem _ fun w hw =>
    coeff_mem ((List.length_map ..).trans hw))

theorem On.initial_tendsto (h : On Legal P) (ha : IsKZ A) :
    Tendsto (polylog P) (𝓝[>] 0) (𝓝 (initial A P)) := by
  unfold initial polylog
  refine h.induct (by simp) ?_ ?_ ?_
  · intro w hw
    by_cases hp : IsPure w
    · rw [hp.proj_eq,merged_word,ha.pure_value hw hp]
      simpa using hw.at_zero.ofReal
    · rw [proj_eq_zero hp]
      simpa [G_at_zero hp] using hw.at_zero.ofReal
  · intro _ _ hf hg; simpa using hf.add hg
  · intro _ hf; simpa using hf.neg

theorem On.initial_wx (h : On Legal P) : initial A (del wx Y P) = 0 := by
  change mergedValue A (proj (D Y X P)) = 0
  rw [h.proj_YX,map_zero]

theorem On.polylog_deriv (h : On Legal P) (t : ℝ) (ht : t ∈ Set.Ioo 0 1) :
    HasDerivAt (polylog P)
      (polylog (del wx Y P) t / t + polylog (del wy Y P) t / (t-1)) t := by
  unfold polylog
  simpa [div_eq_mul_inv,mul_comm] using (h.deriv ht).ofReal_comp

/-! ## Integrating -/

variable {F : List Bool → ℝ → ℂ}

namespace Expansion

variable {g : ℝ → ℂ}

theorem at_zero (h : Expansion A F n g) (hf : IsKZPath A F) :
    Tendsto g (𝓝[>] 0) (𝓝 0) := by
  induction h with
  | zero => exact tendsto_const_nhds
  | @term c m w _ hw => simpa using (hf.at_zero w hw).const_mul c
  | add _ _ i j => simpa [Pi.add_def] using i.add j
  | congr _ he i => exact i.congr' (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) he)

theorem reg (h : Expansion A F n g) (ha : IsKZ A) (hf : IsKZPath A F) :
    ∃ x ∈ evenSpace A n, RegAt g x := by
  induction h with
  | zero => exact ⟨0,zero_mem _,RegAt.of_tendsto tendsto_const_nhds⟩
  | @term c m w hc _ hn =>
    exact ⟨_,hn ▸ even_mul ha hc (coeff_mem rfl), (hf.regularize w).const_mul c⟩
  | add _ _ i j =>
    obtain ⟨_,hx,rx⟩ := i
    obtain ⟨_,hy,ry⟩ := j
    exact ⟨_,add_mem hx hy,rx.add ry⟩
  | congr _ he i =>
    obtain ⟨_,hx,rx⟩ := i
    exact ⟨_,hx,rx.congr he⟩

theorem integrate (h : Expansion A F n g) (hf : IsKZPath A F) (b : Bool) :
    ∃ f, Expansion A F (n+1) f ∧
      ∀ t ∈ Set.Ioo (0:ℝ) 1, HasDerivAt f (g t / (t - if b then 1 else 0)) t := by
  induction h with
  | zero => exact ⟨0,.zero,fun _ _ => by simp⟩
  | @term c m w hc hw hn =>
    refine ⟨_, .term (w := b :: w) hc (by simp [List.getLast?_cons,hw])
      (by simp [← hn,Nat.add_assoc]), fun t ht => ?_⟩
    rw [mul_div_assoc]; exact (hf.deriv b w ht).const_mul c
  | add _ _ i j =>
    obtain ⟨_,hx,dx⟩ := i
    obtain ⟨_,hy,dy⟩ := j
    exact ⟨_,hx.add hy,fun t ht => by rw [Pi.add_apply,add_div]; exact (dx t ht).add (dy t ht)⟩
  | congr _ he i =>
    obtain ⟨_,hx,dx⟩ := i
    exact ⟨_,hx,fun t ht => by rw [← he ht]; exact dx t ht⟩

end Expansion

theorem On.del_len {p : Weight} (h : On (fun w => w.length = n+1) P) :
    On (fun w => w.length = n) (del p Y P) :=
  h.map (fun w hw => (on_del _ _ w).mono fun _ hc => Nat.succ.inj (hc.length.symm.trans hw))

theorem polylog_expansion (ha : IsKZ A) (hf : IsKZPath A F)
    (hl : On Legal P) (hs : On (fun w => w.length = n) P)
    (hk : P ∈ kernel Y) :
    Expansion A F n (fun t => polylog P t - initial A P) := by
  induction n generalizing P with
  | zero =>
    refine Expansion.zero.congr fun t _ => ?_
    simp only [Pi.zero_apply,eq_comm (a := (0:ℂ)),sub_eq_zero]
    unfold polylog initial
    refine hs.induct (by simp) ?_ ?_ ?_
    · intro w hw; obtain rfl := List.length_eq_zero_iff.mp hw
      rw [(show IsPure [] from fun _ => by simp).proj_eq]
      simp [ha.nil]
    · intro _ _ h g; simp [h,g]
    · intro _ h; simp [h]
  | succ n ih =>
    have hx := ih (hl.del_legal wx) hs.del_len (kernel_wx hk)
    have hy := ih (hl.del_legal wy) hs.del_len (kernel_wy hk)
    have hc : initial A (del wy Y P) ∈ evenSpace A n :=
      hs.del_len.initial_even (kernel_wy hk)
    obtain ⟨f,hf',df⟩ := hx.integrate hf false
    obtain ⟨g,hg,dg⟩ := hy.integrate hf true
    have he := (hf'.add hg).add (Expansion.term (w := [true]) hc rfl rfl)
    refine he.congr (eq_path (he.at_zero hf) ?_ ?_)
    · simpa using (hl.initial_tendsto ha).sub_const (initial A P)
    · intro t ht
      refine ⟨_, ?_, (hl.polylog_deriv t ht).sub_const _⟩
      convert ((df t ht).add (dg t ht)).add
        ((hf.deriv true [] ht).const_mul (initial A (del wy Y P))) using 1
      · rfl
      · simp only [hl.initial_wx, hf.nil ht, Bool.false_eq_true, ite_false, if_false, ite_true, if_true, sub_zero]
        rw [← mul_div_assoc, mul_one, add_assoc, ← add_div, sub_add_cancel]

theorem polylog_reg (ha : IsKZ A) (hl : On Legal P) (hs : On Safe P) :
    RegAt (polylog P) (mergedValue A P) := by
  unfold polylog
  refine (hl.and hs).induct ?_ ?_ ?_ ?_
  · apply RegAt.of_tendsto; simp
  · intro w hw; simpa using ha.reg_safe hw.1 hw.2
  · intro _ _ h g; simpa [Pi.add_def] using h.add g
  · intro _ h; simpa [Pi.neg_def] using h.neg

/-- Merging legal safe words in a kernel element gives a relation mod 2. -/
theorem confluence (ha : IsKZ A) (hl : On Legal P) (hsafe : On Safe P)
    (hs : On (fun w => w.length = n) P) (hk : P ∈ kernel Y) :
    mergedValue A P ∈ evenSpace A n := by
  obtain ⟨F,hf⟩ := ha.path
  obtain ⟨x,hx,rx⟩ := (polylog_expansion ha hf hl hs hk).reg ha hf
  have hr : RegAt (polylog P) (x + initial A P) := by
    simpa [Pi.add_def] using rx.add (RegAt.of_tendsto (tendsto_const_nhds (x := initial A P)))
  rw [(polylog_reg ha hl hsafe).unique hr]
  exact add_mem hx (hs.initial_even hk)

/-- Combine with the combinatorial reduction. -/
theorem code_reduction (ha : IsKZ A) {s : List ℕ} (hs : ∀ k ∈ s, 0 < k)
    (S : Submodule ℤ ℂ) (he : evenSpace A s.sum ≤ S)
    (hg : ∀ w, Good s.length s.sum (odds s) w → A (w.map merge) ∈ S) :
    A (code s) ∈ S := by
  obtain ⟨w,hw,hn,hl,hsafe,P,hP,hk⟩ := reduction hs
  have h := he (confluence ha
    ((On.single hl).sub (hP.mono fun _ g => g.legal))
    ((On.single hsafe).sub (hP.mono fun _ g => g.guard.safe))
    ((On.single hn).sub (hP.mono fun _ g => g.len)) hk)
  rw [map_sub,merged_word,hw] at h
  exact (S.sub_mem_iff_left (hP.merged_mem S hg)).mp h

end Confluence

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Hoffman_Lyndon
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Lyndon factorization and the Hoffman weights

We need existence of descending factorization (to compare dimensions), not
uniqueness. Also we need a Lyndon-bracketing split respecting whether the
word has one or multiple threes. We give the resulting dimension
comparison in a reusable form: if the weight spaces defined by Hoffman
spans are multiplicative, and a family of numerical values indexed by
Lyndon words is algebraically independent up to a given weight, we
can express every Hoffman value up to that weight by a homogeneous
polynomial. With independence in all weights this also gives the
linear independence of the whole Hoffman family at once.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

variable {u v w : List Bool}

theorem digit_ge (b : Bool) : 2 ≤ digit b := by cases b <;> simp

theorem admissible_digits (w : List Bool) : Admissible (digits w) := by
  have ge : ∀ n ∈ digits w, 2 ≤ n := by
    intro n h
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
    exact digit_ge _
  exact ⟨fun n hn => lt_of_lt_of_le (by decide) (ge n hn),
    fun n hn => ge n (List.mem_of_getLast? hn)⟩

theorem length_eq_finite (α : Type*) [Finite α] (n : ℕ) :
    {l : List α | l.length = n}.Finite := by
  let := Fintype.ofFinite α
  rw [Set.finite_coe_iff.symm]
  exact (inferInstance : Finite (List.Vector α n))

section hilbert

variable {I : Type*} {E : Type*} [Field E] [Algebra E ℂ]

theorem mem_hoffSpan (w : List Bool) :
    hoffman w ∈ hoffSpan E (weight w) :=
  Submodule.subset_span (Set.mem_range.mpr ⟨⟨w,rfl⟩,rfl⟩)

end hilbert

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Hoffman_Spanning
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpaceSubtypeMemSubmonoidPrincipalOfT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompleteSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousAdd _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousConstSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousNeg _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instDiscreteTopologyTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFiniteTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalAddGroup _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalRing _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalSemiring _root_.OAI.NumberTheory.Transcendence.Curves.Series.instT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTotallyDisconnectedSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instUniformSpace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_empty _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_letter _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_changeBasis _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_lift _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_liftLoop _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proPush _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_push _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_refPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_changeBasis _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_self _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_proLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.comparison_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.galMatrix_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_X _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_proLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_transportGL _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.orderGE_changeBasis _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_id _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_symm _root_.OAI.NumberTheory.Transcendence.Curves.Series.OrderGE.zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_X _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_mul _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_pow _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_inverse _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_magnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_principal _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_subst _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.basis_equivFun _root_.OAI.NumberTheory.Transcendence.Curves.Series.basis_repr _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_magnusImage_inv _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_mapImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_principal_inv _root_.OAI.NumberTheory.Transcendence.Curves.Series.coeffEquivₗ_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.coeffEquivₗ_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.coeffₗ_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.constr_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.eval_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.eval_X _root_.OAI.NumberTheory.Transcendence.Curves.Series.eval_expPoly _root_.OAI.NumberTheory.Transcendence.Curves.Series.exp_apply_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.exp_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.inverse_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_cons_cons _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_nil _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_pi_single _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.magnus_mem _root_.OAI.NumberTheory.Transcendence.Curves.Series.magnus_of _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_labelGL _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.mem_principal _root_.OAI.NumberTheory.Transcendence.Curves.Series.orderGE_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.orderGE_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.orderGE_succ_iff _root_.OAI.NumberTheory.Transcendence.Curves.Series.orderGE_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.pos_of_aug_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.pos_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_id _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_X _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_id _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_inverse _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.tail_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_inverse _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.aug_hol _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.hol_ordinary _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_coeff _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_residue _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_scaled _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.gauge_center _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.holonomySeries_app _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_refl _root_.OAI.NumberTheory.Transcendence.Curves.pathMatrix_deg _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.High.zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Z_c _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Z_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.aug_Δ _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.ia_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_bracket _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_delta _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.scale_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_c _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.LoopModel.aug_psi _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.aug_ad _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.aug_send _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_replicate _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_twice _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.carry_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.circ_zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_id _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.send_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.x_letter
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Spanning by Hoffman words

We finish the confluence argument based on Minoru Hirose,
*Confluence relations, Hoffman basis over ℤ_(2), and the
Deligne–Drinfeld conjecture*, arXiv:2610.23719.
The induction counts odd entries in an arbitrary positive index.
The excess condition and gap condition in our combinatorial
reduction ensure a strict improvement for all terms not yet
Hoffman (after an integral shuffle regularization and duality).

We also set up some convenient combinatorics for later use.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

open OAI.NumberTheory.Transcendence.Curves

variable {A : Words ℂ Bool}

/-- Sign changes cost nothing over the integers. -/
theorem sign_mem {R : Type*} [CommRing R] [Algebra R ℂ]
    {S : Submodule R ℂ} {z : ℂ} (n : ℕ) :
    (-1)^n * z ∈ S ↔ z ∈ S := by
  induction n with
  | zero => simp
  | succ n ih => simpa [pow_succ] using ih

/-! ## Words with gaps -/

namespace Gap
variable {α : Type*} {a b : α} {u v : List α}

theorem map_iff {β : Type*} {c : β} {f : α → β} (hf : ∀ x, f x = c ↔ x = a) :
    Gap c (v.map f) ↔ Gap a v := by
  simp [Gap,List.isChain_map,hf]

end Gap

variable {w v : List Bool}

theorem spaced_block (k : ℕ) (w : List Bool) :
    Spaced (List.replicate k false ++ true :: w) ↔ k ≠ 0 ∧ Spaced w := by
  have gap (k : ℕ) : Gap true (List.replicate k false ++ true :: w) ↔ Spaced w := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ,List.cons_append,Gap.cons_iff,ih]; simp
  rw [Spaced,Gap.cons_iff,gap]
  cases k <;> simp [List.replicate_succ]

theorem spaced_code (s : List ℕ) :
    Spaced (code s) ↔ ∀ k ∈ s, 2 ≤ k := by
  induction s using List.reverseRecOn with
  | nil => simp
  | append_singleton s k ih =>
    rw [code_append,code_singleton,List.append_assoc,List.singleton_append,spaced_block,ih]
    rw [show k - 1 ≠ 0 ↔ 2 ≤ k by omega]
    simp [and_comm, or_imp, forall_and]

theorem EndGap.dual_spaced (h : EndGap w) : Spaced (dual w) := by
  change Gap false _ at h
  replace h := (Gap.map_iff (f := Bool.not) (c := true) (by simp)).mpr
    (Gap.reverse_iff.mpr h)
  simpa [Spaced,dual] using h

theorem dual_end (h : w.head? ≠ some true) : (dual w).getLast? ≠ some false := by
  simpa [dual,Option.map_eq_some_iff]

theorem count_target {α : Type*} [DecidableEq α] (w : List α)
    {a : α} {f : α → Bool} {b : Bool} (hf : ∀ x, f x = b ↔ x = a) :
    (w.map f).count b = w.count a := by
  induction w <;> simp [List.count_cons, *]

@[simp] theorem dual_depth (w : List Bool) : (dual w).count true = w.count false := by
  rw [dual,count_target _ (a := false) (by simp),List.count_reverse]

private theorem run (b : Bool) (w : List Bool) :
    ∃ k v, w = List.replicate k b ++ v ∧ v.head? ≠ some b := by
  induction w with
  | nil => exact ⟨0,[],rfl,by simp⟩
  | cons a w ih =>
    by_cases h : a = b
    · subst a
      obtain ⟨k,v,rfl,hv⟩ := ih
      exact ⟨k+1,v,rfl,hv⟩
    · exact ⟨0,_,rfl,by simpa⟩

theorem exists_code (h : w.getLast? ≠ some false) :
    ∃ s, (∀ k ∈ s, 0 < k) ∧ code s = w := by
  induction w using (measure List.length).wf.induction with
  | h w ih =>
    obtain ⟨k,v,rfl,hv⟩ := run false w
    cases v with
    | nil =>
      cases k with
      | zero => exact ⟨[],by simp,rfl⟩
      | succ k => simp [List.replicate_succ'] at h
    | cons b v =>
      simp at hv
      subst b
      have lt : v.length < (List.replicate k false ++ true :: v).length := by simp; omega
      obtain ⟨s,hs,rfl⟩ := ih v lt (fun e => h (by simp [List.getLast?_cons,e]))
      exact ⟨s ++ [k+1],by simpa [or_imp,forall_and],by simp [code_append,code_singleton]⟩

/-! ## Integral regularization -/

theorem EndGap.insert_true {p : List Bool} (h : EndGap (p ++ v)) :
    EndGap (p ++ true :: v) := by
  rw [EndGap,List.append_assoc,Gap.append_iff] at h ⊢
  exact ⟨h.1, by simpa using h.2.1, by simp⟩

private theorem endGap_shuffle {v w p : List Bool} {k : ℕ}
    (hw : w ∈ shuffles (List.replicate k true) v) (h : EndGap (p ++ v)) :
    EndGap (p ++ w) := by
  induction k generalizing v w p with
  | zero => simp at hw; rwa [hw]
  | succ k ih =>
    rw [List.replicate_succ] at hw
    induction v generalizing w p with
    | nil =>
      simp at hw; subst w
      exact (ih (by simp) h).insert_true
    | cons a v ih' =>
      rw [shuffles_cons_cons] at hw
      rcases List.mem_append.mp hw with h'|h'
      · obtain ⟨_,hz,rfl⟩ := List.mem_map.mp h'
        exact (ih hz h).insert_true
      · obtain ⟨_,hz,rfl⟩ := List.mem_map.mp h'
        simpa using ih' (p := p ++ [a]) hz (by simpa)

theorem endGap_prepend (k : ℕ) : EndGap (List.replicate k true ++ w) ↔ EndGap w := by
  induction k <;> simp [List.replicate_succ, *]

/-- Regularize leading Y's without introducing denominators; retain
any end-gap constraint. -/
theorem regularize (ha : IsKZ A) (S : Submodule ℤ ℂ) (w : List Bool)
    (hs : ∀ v : List Bool, v.head? ≠ some true →
      v.length = w.length → v.count false = w.count false →
      (EndGap w → EndGap v) → A v ∈ S) :
    A w ∈ S := by
  let r := fun k => List.replicate k true
  let P (v : List Bool) :=
    v.length = w.length ∧ v.count false = w.count false ∧ (EndGap w → EndGap v)
  suffices ∀ (k : ℕ) (v : List Bool), v.head? ≠ some true → P (r k ++ v) → A (r k ++ v) ∈ S by
    obtain ⟨k,v,e,hv⟩ := run true w
    rw [e]; exact this k v hv (by rw [← e]; exact ⟨rfl,rfl,id⟩)
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro v hv hp
    by_cases hk : k = 0
    · subst k; exact hs v hv hp.1 hp.2.1 hp.2.2
    cases v with
    | nil => simp [r, ha.replicate true hk]
    | cons a v =>
      have aux (i : ℕ) (hi : i ≤ k) :
          shuffleSum (fun t => A (r i ++ t)) (r (k-i)) (a :: v) ∈ S := by
        induction i with
        | zero =>
          simp [r,ha.shuffle,ha.replicate true hk]
        | succ i hi' =>
          have hh := hi' (by omega)
          have hside : shuffleSum (fun t => A (r i ++ a :: t)) (r (k-i)) v ∈ S := by
            apply shuffleSum_mem
            intro t ht
            refine ih i hi (a :: t) hv ?_
            have hl := length_of_mem_shuffles ht
            have hc := (perm_of_mem_shuffles ht).count_eq false
            simp [P,r,List.count_cons,List.count_replicate,endGap_prepend] at hl hc hp ⊢
            exact ⟨by omega, by omega, fun h => endGap_shuffle (p := [a]) ht (hp.2.2 h)⟩
          have er : r (k-i) = true :: r (k-(i+1)) := by
            rw [show k-i=k-(i+1)+1 by omega]; rfl
          rw [er,shuffleSum_cons_cons] at hh
          rw [er] at hside
          rw [show r (i+1) = r i ++ [true] from List.replicate_succ']
          simp only [List.append_assoc,List.singleton_append]
          exact (S.add_mem_iff_left hside).mp hh
      simpa [r] using aux k le_rfl

theorem mem_of_codes (ha : IsKZ A) (S : Submodule ℤ ℂ) (w : List Bool)
    (hs : ∀ s : List ℕ, (∀ k ∈ s, 0 < k) →
      s.sum = w.length → s.length = w.count false →
      (EndGap w → ∀ k ∈ s, 2 ≤ k) → A (code s) ∈ S) :
    A w ∈ S := by
  refine regularize ha S w fun v hv hl hc hg => ?_
  obtain ⟨s,pos,e⟩ := exists_code (dual_end hv)
  rw [ha.duality,sign_mem,← e]
  apply hs s pos
  · rw [← code_length pos,e,dual_length,hl]
  · rw [← code_count_true,e,dual_depth,hc]
  · intro hw; rw [← spaced_code,e]; exact (hg hw).dual_spaced

/-! ## Hoffman words -/

@[simp] theorem symbol_length (w : List Bool) : (symbol w).length = weight w :=
  code_length (admissible_digits w).1

theorem IsKZ.symbol_value (ha : IsKZ A) (w : List Bool) :
    A (symbol w) = (-1)^w.length * hoffman w := by
  simpa [symbol,hoffman] using ha.mzv (admissible_digits w)

open Confluence

private theorem excess_test {s : List ℕ} (hs : ∀ k ∈ s, 2 ≤ k) :
    2 * s.length + odds s ≤ s.sum ∧
    (s.sum = 2 * s.length + odds s → ∃ w, digits w = s) := by
  induction s with
  | nil => exact ⟨le_rfl,fun _ => ⟨[],rfl⟩⟩
  | cons k s ih =>
    simp at hs
    obtain ⟨hb,he⟩ := ih hs.2
    rw [List.length_cons,List.sum_cons,odds_cons]
    refine ⟨by omega, fun h => ?_⟩
    obtain ⟨w,rfl⟩ := he (by omega)
    rcases show k = 2 ∨ k = 3 by omega with rfl|rfl
    · exact ⟨true :: w,rfl⟩
    · exact ⟨false :: w,rfl⟩

private theorem good_gap {w : W} {i n k : ℕ} (h : Good i n k w) :
    EndGap (w.map merge) := by
  rw [EndGap,Gap.append_iff,Gap.map_iff merge_false]
  exact ⟨h.gap,Gap.singleton,fun e => (endOK_merge.mpr h.legal.ok e).elim⟩

/-- Hoffman spanning modulo twice the lattice. -/
theorem span_mod_two (ha : IsKZ A) (n : ℕ) (S : Submodule ℤ ℂ)
    (he : evenSpace A n ≤ S)
    (hsym : ∀ w, weight w = n → A (symbol w) ∈ S) :
    coeffSpace ℤ A n ≤ S := by
  suffices ∀ s : List ℕ, (∀ k ∈ s, 0 < k) → s.sum = n → A (code s) ∈ S by
    rw [coeffSpace,Submodule.span_le]
    rintro _ ⟨w,hw,rfl⟩
    exact mem_of_codes ha S w fun s hs hn _ _ => this s hs (hn.trans hw)
  intro s
  induction s using (measure odds).wf.induction with
  | h s ih =>
    rintro hs rfl
    refine code_reduction ha hs S he fun w hw =>
      mem_of_codes ha S _ fun t ht htn htl hg => ?_
    rw [List.length_map,hw.len] at htn
    rw [count_target w merge_false] at htl
    by_cases lt : odds t < odds s
    · exact ih t lt ht htn
    have hx := hw.excess
    obtain ⟨hb,heq⟩ := excess_test (hg (good_gap hw))
    obtain ⟨v,rfl⟩ := heq (by omega)
    exact hsym v htn

variable (E : Type*) [Field E] [Algebra E ℂ]

theorem IsKZ.hoffman_mem (ha : IsKZ A) (w : List Bool) :
    hoffman w ∈ coeffSpace E A (weight w) := by
  rw [← sign_mem w.length, ← ha.symbol_value]
  exact coeff_mem (symbol_length _)

open scoped Pointwise in
theorem IsKZ.spanning (ha : IsKZ A) (n : ℕ) :
    coeffSpace E A n = hoffSpan E n := by
  apply le_antisymm
  · have fg : (coeffSpace ℤ A n).FG := Submodule.fg_span ((length_eq_finite Bool n).image _)
    let S := (hoffSpan E n).restrictScalars ℤ
    have h : coeffSpace ℤ A n ≤ S ⊔ evenSpace A n := by
      refine span_mod_two ha n _ le_sup_right (fun w hw => ?_)
      apply Submodule.mem_sup_left
      change A (symbol w) ∈ hoffSpan E n
      rw [ha.symbol_value,sign_mem,←hw]
      exact mem_hoffSpan _
    obtain ⟨r,hr,hr'⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup fg le_rfl h
    have hr0 : (r:E) ≠ 0 := by
      rw [Ideal.mem_span_singleton] at hr
      intro e
      apply_fun algebraMap E ℂ at e
      simp at e
      omega
    apply Submodule.span_le.mpr
    rintro _ ⟨w,hw,rfl⟩
    apply ((hoffSpan E n).smul_mem_iff hr0).mp
    rw [Int.cast_smul_eq_zsmul]
    exact hr' ((Submodule.mem_smul_pointwise_iff_exists ..).mpr ⟨_,coeff_mem hw,rfl⟩)
  · rw [hoffSpan,Submodule.span_le]
    rintro _ ⟨⟨w,rfl⟩,rfl⟩
    exact ha.hoffman_mem E w

/-! ## The generators -/

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Actor_Proof
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Emb.Stage.instNumberFieldSubtypeMemIntermediateFieldRatField _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsProbabilityMeasureGQHaarGQ _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.coe_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.repr_self _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.Carrier.rebase_loop _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.mem_words_zero _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.rebase_refl _root_.OAI.NumberTheory.Transcendence.Curves.Line.algebraMap_mem_Bdd _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.poly_algebraMap _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_ofSheaf _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.High.zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Z_c _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Z_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.aug_Δ _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.ia_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_bracket _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_delta _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.scale_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_c _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_one _root_.OAI.NumberTheory.Transcendence.Mobile.family_label _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_left _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_right _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Construction of a Hoffman actor

Use the *ordinary* loop vertex at 1/2 on the projective line minus 0, 1, ∞.
Its loop magnus coordinates can be normalized on two analytic inertia loops.
The leading-term comparison guarantees this coordinate change is integral.
Apply joint specialization with cyclotomic character over the whole Galois
group, and the two-conjugator recovery.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman
namespace Arithmetic

open Curves Series Function Matrix
attribute [local instance] analyticCurve

local notation "R" => ℤ_[2]

namespace Chart

variable {A : Type} [CommRing A] [Algebra Q A] (F : Chart A)

theorem trunc_mag (n) (p : F.Ω) :
    trunc (bound (n := n)) (F.mag p).val = F.b.proBetti R n p :=
  F.trunc_series n p

theorem continuous_mag : Continuous F.mag := by
  apply continuous_induced_rng.mpr
  refine continuous_iff_trunc.mpr fun n h => ?_
  simp only [Function.comp_apply, trunc_mag]
  exact F.b.continuous_proBetti

theorem mag_gen (i) : F.mag (.of (F.b.gen F.o i)) = x i :=
  Subtype.ext (trunc_ext fun n _ => by rw [trunc_mag]; simp [x_val])

theorem mag_universal (f : F.Ω →* U R) (hf : Continuous f) :
    ∃ a, ∀ p, runU a (F.mag p) = f p := by
  let a := fun i => f (.of (F.b.gen F.o i))
  refine ⟨a, fun p => ?_⟩
  induction p using ProPath.induction with
  | closed => exact isClosed_eq ((continuous_runU _).comp F.continuous_mag) hf
  | of p =>
    suffices e : ((runU a).comp F.mag).comp (ProPath.ofLoop _) = f.comp (ProPath.ofLoop _)
      from DFunLike.congr_fun e p
    apply F.b.hom_ext
    intro i
    change runU _ (F.mag (.of _)) = a i
    rw [mag_gen, runU_x]

/-! ## Normalization on two loops -/

theorem normalize (ell : Bool → F.Ω)
    (bij : Bijective (runU (F.mag ∘ ell))) :
    ∃ n : F.Ω →* U R, Continuous n ∧
      (∀ p, runU (F.mag ∘ ell) (n p) = F.mag p) ∧
      (∀ i, n (ell i) = x i) ∧
      (∀ f : F.Ω →* U R, Continuous f → ∀ p, runU (f ∘ ell) (n p) = f p) := by
  let e := MulEquiv.ofBijective _ bij
  refine ⟨e.symm.toMonoidHom.comp F.mag, ?_, fun _ => e.apply_symm_apply _,
    fun i => e.injective (Eq.trans (e.apply_symm_apply _) (runU_x (F.mag ∘ ell) i).symm), ?_⟩
  · have he : Continuous e.symm :=
      (Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv) (continuous_runU _)).symm.continuous
    exact he.comp F.continuous_mag
  intro f hf p
  obtain ⟨a, ha⟩ := F.mag_universal f hf
  rw [show f ∘ ell = fun i => runU a ((F.mag ∘ ell) i) from funext fun i => (ha _).symm,
    ← runU_runU]
  change runU a (e (e.symm _)) = _
  rw [e.apply_symm_apply, ha]

variable [SmoothCurve Q A] [CurveTopo]

theorem trunc_compare (f : U ℂ) (n) :
    trunc (bound (n := n)) (runU F.C f).val =
    F.b.comparison n (oneForm inc ∘ F.ω) F.o F.o (trunc bound f.val) := by
  rw [val_runU, send, trunc_subst, PathBasis.comparison, PathBasis.lift_self]
  simp [C, hol, regularHolonomy, PathBasis.liftLoop]

theorem realize_of (p : πpath F.o F.o) :
    F.realize (.of p) = F.hol p :=
  Subtype.ext (trunc_ext fun n _ => by
    rw [realize, trunc_compare, val_carry, trunc_map, trunc_mag,
      PathBasis.proBetti_of, PathBasis.map_betti, PathBasis.comparison_betti]
    simp [hol, regularHolonomy])

theorem change_bijective (m : LoopModel) (ell : Bool → πpath F.o F.o)
    (he : ∀ i, F.hol (ell i) = m.L i)
    (hl : Leading F.C m.t) :
    Bijective (runU (F.mag ∘ (fun i => .of (ell i)))) := by
  apply Leading.bijective _ isUnit_one
  intro i j
  have h := m.leading i j
  rw [← he, ← realize_of, realize, hl.run, val_carry, Series.map_apply] at h
  apply emb_injective
  apply mul_left_cancel₀ m.nz
  rw [Function.comp_apply, h]
  split <;> simp

/-! ## Specialization arrows and loop period vectors -/

variable [Curves.Perfect]

theorem realize_coeff (n : ℕ) (p : F.Ω) :
    (trunc bound (F.realize p).val).coeff =
      (F.frame.vertex n).P.val *ᵥ (Series.map emb (F.b.proBetti R n p)).coeff := by
  rw [realize, trunc_compare, val_carry, trunc_map, trunc_mag, PathFrame.vertex_P]
  change _ = (F.b.compGL F.ω n F.o F.o).val *ᵥ _
  rw [F.b.compGL_val F.basis, toMatrix_mulVec]

variable [ProGalois]

omit [Curves.Perfect] [CurveTopo] in
theorem gal_vector (n : ℕ) (p : πpath F.o F.o) (s : Gamma) :
    (Series.map emb (F.b.proBetti R n (F.gal s (.of p)))).coeff =
      ((F.frame.vertex n).galC two s).val *ᵥ (F.b.betti ℂ n p).coeff := by
  have h := F.b.map_gal_proBetti n F.point F.point (ZHat.continuous_proj two) s (.of p)
  rw [PathBasis.proBetti_of] at h
  rw [← F.b.map_betti emb]
  funext w
  have coeff_map (u : TWords R Bool n) :
      (Series.map emb u).coeff = emb ∘ u.coeff := by ext; simp
  simp only [coeff_map]
  rw [Function.comp_apply, gal]
  erw [← h, RingHom.map_mulVec]
  rfl

theorem arrows_loop (n : ℕ) (p : πpath F.o F.o) (s : Gamma)
    (G : Graph) (h : Arrows (F.frame.vertex n) s G)
    (w : List Bool) (hw : w.length ≤ n) :
    G.edge ((F.hol p).val w) ((F.realize (F.gal s (.of p))).val w) := by
  let v : Word Bool n := ⟨w, hw⟩
  have e (q : F.Ω) :
      (F.realize q).val w =
        (trunc bound (F.realize q).val).coeff v :=
    by rw [coeff_eq, trunc_apply _ _ v.isLe]
  rw [← realize_of, e, e, realize_coeff, realize_coeff, PathBasis.proBetti_of,
    PathBasis.map_betti, gal_vector, mulVec_mulVec]
  refine G.sum _ fun j => G.mul (h _ _) ?_
  rw [← F.b.map_betti (Int.castRingHom ℂ)]
  simpa only [coeff_eq, Series.map_apply, Int.coe_castRingHom] using G.int ((F.b.betti ℤ n p).coeff j)

open scoped ComplexConjugate
open Filter

theorem actor (m : LoopModel) (period_m : m.t = period)
    (kz : IsKZ m.A.val)
    (real : ∀ w, conj (m.A.val w) = m.A.val w)
    (ell : Bool → πpath F.o F.o)
    (he : ∀ i, F.hol (ell i) = m.L i)
    (hl : Leading F.C m.t)
    (T : Scaling)
    (hp : ∀ n, Primed (F.frame.vertex n)) :
    ActorAssembly := by
  let p : Bool → F.Ω := fun i => .of (ell i)
  obtain ⟨u, cont, norm, xu, univ⟩ :=
    F.normalize p (F.change_bijective m ell he hl)
  have eq (q : F.Ω) : runU m.L (carry emb (u q)) = F.realize q := by
    rw [realize, ← norm, carry_runU, runU_runU]
    congr 2
    funext i
    rw [← he, ← realize_of]; rfl
  obtain ⟨g, hg⟩ := T.five
  refine m.actor period_m kz real emb T.char T.cont bar g T.neg hg
    (fun s i => u (F.gal s (p i))) ?_ ?_ ?_ ?_
  · exact continuous_pi fun i => cont.comp
      (ProPath.continuous_galK _ _ continuous_id continuous_const)
  · simpa [gal] using funext xu
  · intro s t
    let f : F.Ω →* U R := u.comp (MonoidHom.mk' (F.gal s)
      fun a b => ProPath.galK_trans _ _ _ _ b a)
    funext i
    conv => lhs; rw [gal, ProPath.galK_mul]
    exact (univ f (cont.comp (F.gal s).continuous) (F.gal t (p i))).symm
  intro s
  choose G arrows t barG using fun n => T.transfer _ (hp n) s
  let H := Graph.eventual G
  have ht : H.edge m.t (emb (T.char s) * m.t) := period_m.symm ▸ Eventually.of_forall t
  have unit : IsUnit (T.char s) := (Group.isUnit s).map T.char
  refine ⟨H.frac, ⟨emb_injective, unit, H.to_frac ht,
    H.inv_frac ht m.nz (mul_ne_zero (unit.map emb).ne_zero m.nz), ?_⟩,
    fun hs z => H.to_frac (Eventually.of_forall fun n => barG n hs z)⟩
  intro i
  rw [eq, ← he]
  exact fun w => H.to_frac <| (eventually_ge_atTop w.length).mono fun n hw =>
    F.arrows_loop n (ell i) s _ (arrows n) w hw

end Chart

open Curves.Tangent

namespace Middle

open scoped ComplexConjugate

theorem real (w) : conj (associator w) = associator w := by
  have h : associator w ∈ hoffSpan ℝ w.length := by
    rw [← associator_kz.spanning ℝ]; exact coeff_mem rfl
  unfold hoffSpan at h
  generalize associator w = z at *
  induction h using Submodule.span_induction with
  | mem _ hx => obtain ⟨_, rfl⟩ := hx; simp [hoffman]
  | zero => simp
  | add => simp_all
  | smul => simp_all

theorem mid_loop (p : Bool ↪ ℂ) (hp : p = liPole 1)
    (z : poleDomain p) (hz : (z : ℂ) = half) (i) :
    ∃ γ : πpath z z, poleHolonomy p .top γ = (model.L i).val := by
  subst p
  obtain rfl : z = mid := Subtype.ext hz
  let p := liPole (1 : ℂˣ)
  let t : Endpoint ℂ := (p i, if i then -1 else 1)
  let w : ℂ := Real.log half
  have he : (mid:ℂ) - t.1 = Complex.exp w * t.2 := by
    rw [show Complex.exp w = half by rw [← Complex.ofReal_exp, Real.exp_log hhalf.1]]
    cases i <;> norm_num [mid, t, p, half]
  let a : Anchor p t := ⟨mid, w, slit_mid i, .inr he⟩
  let b : Anchor p t := ⟨mid, w + period, slit_mid i,
    .inr (by rwa [Complex.exp_add, period, Complex.exp_two_pi_mul_I, mul_one])⟩
  obtain ⟨γ, hγ⟩ := a.transport b
  refine ⟨γ, a.unit.mul_right_cancel ?_⟩
  erw [← hγ]
  change frame p (p i) mid (w + period) = (model.L i * model.B i).val
  rw [frame_add, residue_eq_X _ _ i rfl, ← model.inter]
  rfl

theorem poles_ok : poleMap poles inc = liPole 1 := by
  ext i
  cases i
  · change inc (0 : Q) = 0
    exact map_zero inc
  · change inc (1 : Q) = ((1 : ℂˣ) : ℂ)⁻¹
    simp

variable [CurveTopo] [Curves.Perfect] [FreeLine] [ProGalois]
    [Drive.Closure] [CoverReady False]

theorem build (d : LoopD.DQual) : ActorAssembly := by
  obtain ⟨T⟩ := scaling d
  obtain ⟨b, hb⟩ := poleLine_normal poles inc
  let z : poleDomain (poleMap poles inc) := ⟨half, poles_ok.symm ▸ mid.property⟩
  obtain ⟨point, hpoint⟩ := exists_polePt poles (z := z)
    ⟨1/2, by rw [map_div₀, map_one, map_ofNat]; simp [z, half]⟩
  let F : Chart line.R := ⟨point, b, poleDlog poles, poleDlog_basis poles inc⟩
  have hmid : ((poleEquiv poles inc F.o) : ℂ) = half :=
    congrArg Subtype.val hpoint
  have loop (i) : ∃ p : πpath F.o F.o, F.hol p = model.L i := by
    obtain ⟨γ, hγ⟩ := mid_loop _ poles_ok _ hmid i
    obtain ⟨p, rfl⟩ := (PathBasis.viaHomeo (poleEquiv poles inc) F.o F.o).surjective γ
    exact ⟨p, Subtype.ext ((poleHolonomy_map poles p .top).symm.trans hγ)⟩
  choose ell hell using loop
  have hA : model.A.val = associator := B_A
  refine F.actor model rfl (hA.symm ▸ associator_kz) (hA.symm ▸ real) ell hell ?_ T
    (primed_cover (Cover.unit line) F.frame)
  intro i j
  change regularHolonomy (poleDlog poles) .top (b.gen F.o i) [j] = _
  rw [regularHolonomy_apply _ _ (by trivial)]
  simp only [@eq_comm _ i j]
  exact hb F.o j i

end Middle
end Arithmetic

open Curves

theorem ActorAssembly.assemblyStep_s841_oai
    [CurveTopo] [Curves.Perfect] [FreeLine] [ProGalois]
    [Drive.Closure] (h : CoverReadyQual)
    (d : LoopD.DQual) :
    ActorAssembly := by
  let : CoverReady False := h
  exact Arithmetic.Middle.build d

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.MixedTate.Hoffman.ActorAssembly.assemblyStep_s841_oai := @OAI.NumberTheory.Transcendence.MixedTate.Hoffman.ActorAssembly.assemblyStep_s841_oai
