-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.SeedBank.exists_split_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T16:21:26.036983+00:00
-- url     : https://prove2.me/submissions/7b0bb39a-6f30-43e2-8754-0fa18490ce14

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Ring.Prod
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.TransferInstance
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Order.Filter.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.EReal.Lemmas
import Definitions.hex_a9.hex_e4.Def_OAIQ846ER033
import Definitions.hex_1b.hex_1e.Def_OAIQ846ER035
import Theorems.hex_2b.hex_ac.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Momentum_clockHoriz_of_q846
import Theorems.hex_e9.hex_b9.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Momentum_stable_clockHoriz_q846

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Transfer_SpectralAlgebra
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Working with virtual spectral algebras

Basic API for the algebra axioms (`SpectralAlgebra`, r:axioms).
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra

open Set

variable {k : Type} [Field k] {m : ℕ} (A : SpectralAlgebra k m)
  {x y : A} {i j : ℕ} {P : Momentum}

lemma pass_sum {ι : Type*} {s : Finset ι} {f : ι → A}
    (h : ∀ u ∈ s, A.Pass i (f u) P) : A.Pass i (∑ u ∈ s, f u) P :=
  Finset.sum_induction f (A.Pass i · P)
    (fun a b ha hb hp => (A.spec_add i a b hp).elim ha hb)
    (A.pass_zero _ _) h

variable {A}

lemma Pass.add (hx : A.Pass i x P) (hy : A.Pass i y P) : A.Pass i (x + y) P :=
  fun hp => (A.spec_add i x y hp).elim hx hy

end OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Geometry_Rigid
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.instCompactSpace _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.instT2Space _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transfer of finite geometry to compactified momenta

The rigid approximation filter `P.rigid` on the plane remembers about a momentum `P` not
just each finite tuple of linear coordinates approximately, but all its comparisons with
real numbers (including equalities). In `RigidBase`, finite-dimensionality implies this
filter is nontrivial. Moreover when `P + Q = R` in the closed-relation sense, they admit
joint rigid realizations as well (`SumsTo.realize`).
-/

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace
open Filter Topology

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum

open RigidApprox

namespace Stable

variable {p q : Momentum → Prop}

theorem not (h : Stable p) : Stable (fun P ↦ ¬ p P) :=
  fun P ↦ (h P).mono fun _ hx ↦ _root_.not_congr hx

theorem and (hp : Stable p) (hq : Stable q) : Stable (fun P ↦ p P ∧ q P) :=
  fun P ↦ ((hp P).and (hq P)).mono fun _ h ↦ _root_.and_congr h.1 h.2

end Stable

namespace StableObs

variable {f g : Momentum → EReal}

theorem lt (h : StableObs f) (x : ℝ) : Stable (fun P ↦ f P < ↑x) :=
  (h.ge x).not.congr (fun _ ↦ not_le)

theorem gt (h : StableObs f) (x : ℝ) : Stable (fun P ↦ ↑x < f P) :=
  (h.le x).not.congr (fun _ ↦ not_le)

end StableObs

end OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Comparison_CoreTest
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.instCompactSpace _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.instT2Space _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Core of a tag test

We pair a virtual spectral algebra with reduction and a map from the
algebra of label functions. Reduction here can incorporate applying
a field automorphism (e.g. inverse Frobenius of the chosen place), so
there's a single ring map to apply before using the algebra.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace CoreTest

variable {K k : Type} [Field K] [NumberField K] [Field k] {m : ℕ}
variable {A : SpectralAlgebra k m} {E : Type} (t : CoreTest K A E)

variable {F : Type}

variable {t : CoreTest K A E} {V : View Plane E}

/-- Restrict availability to base labels. -/
lemma Available.project (h : t.Available V) {W : View Plane F} {f : E → F}
    (hf : W.comap f ≤ V.center) : (t.project f).Available W :=
  fun _ _ hx _ hP => h (hx.pull_center hf) hP

end CoreTest
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_Geometry_Cell
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_toPL _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.cell_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_neg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_smul _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Supports and widths

`K.support` bundles the support function of a cell as a piecewise linear function.
Dual identity for intersections (inf-convolution) comes later.

`K.width` is defined from the Gaussian width of its vertices; in a later
module we express it via angular integration against half arc length.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
namespace Cell

open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace Classical

variable (K L : Cell)

lemma support_mono : Monotone support :=
  fun _ L h _ => (support_le _).mpr fun _ hx => L.inner_le_support (h hx) _

@[simp] lemma support_le_support : K.support ≤ L.support ↔ K ≤ L :=
  ⟨fun h _ hx => L.mem_iff.mpr fun P => (K.inner_le_support hx P).trans (h P),
   fun h => support_mono h⟩

end Cell
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_View_Basic
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic view identities and monotonicity

We often have definitional implications/equalities of the local
relations, but views bundle additional properties. This API lets one
work either at the level of views (e.g. as a semilattice), or at the
level of local data by reducing to `rel`.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

variable {S S' S'' X Y Z : Type} {A B : Type*} {I : Sort*}

/-! ## Suprema -/

/-! ## Signals held -/

variable {V W : View S X} {s : S} {f : X → A} {g : X → B}

/-! ## Label changes and site changes -/

theorem comap_comap (V : View S X) (r : Y → X) (q : Z → Y) :
    (V.comap r).comap q = V.comap (r ∘ q) := rfl

/-! ## Products -/

/-! ## Centering -/

/-! ## Separation -/

end OAI.NumberTheory.ExtendedRiemannHypothesis.View

/-! ## Compatibility with layout operations -/
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_View_Pure
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.expand_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_layout
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pure factors on views

A product of local factors is called pure. Adapts parts of
`OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions` to views.

Warning: a pure factor with integral values need not be pure over
the subring; the view may not have all combinations. Use purity over
the intended scalar type.
-/

section

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

variable {S S' X Y K : Type} {V : View S X} {W : View S Y}

/-! ## Extending a local function -/

/-- If a signal is held in a comap, extend it to a signal on the original view. -/
theorem Has.exists_extend {A : Type*} [Nonempty A] {s : S}
    {f : X → Y} {g : X → A} (h : (W.comap f).Has s g) :
    ∃ g' : Y → A, W.Has s g' ∧ ∀ x, g' (f x) = g x := by
  classical
  let e (y : Y) : Quotient (W.setoid s) := W.encode y s
  have he (y z : Y) : e y = e z ↔ W.rel s y z := W.rel_layout_encode ..
  let k (q : Quotient (W.setoid s)) : A :=
    if hq : ∃ x, e (f x) = q then g hq.choose else Classical.ofNonempty
  refine ⟨fun y => k (e y), fun _ _ h => congrArg k ((he ..).mpr h), ?_⟩
  intro x
  have hx : ∃ x', e (f x') = e (f x) := ⟨x, rfl⟩
  exact (dite_eq_left hx : k (e (f x)) = g hx.choose).trans (h ((he ..).mp hx.choose_spec))

/-! ## Closure operations -/

section Monoid
variable [CommMonoid K] {T U : X → K}

theorem Pure.exists_extend {f : X → Y} (h : (W.comap f).Pure T) :
    ∃ T', W.Pure T' ∧ ∀ x, T' (f x) = T x := by
  obtain ⟨s, c, g, hg, e⟩ := h
  obtain ⟨g', hg'⟩ := Classical.axiomOfChoice fun i => (hg i).exists_extend
  refine ⟨fun y => c * ∏ i ∈ s, g' i y, ⟨s, c, g', fun i => (hg' i).1, fun _ => rfl⟩, ?_⟩
  intro x
  simp only [e, fun i => (hg' i).2 x]

end Monoid

/-- Equality between quantities computable locally in each component. -/
theorem pure_eq [CommMonoidWithZero K] [DecidableEq Y] (hs : W.Separates)
    {f g : X → Y} (hf : W.comap f ≤ V) (hg : W.comap g ≤ V) :
    V.Pure (fun x => if f x = g x then (1 : K) else 0) := by
  classical
  let s := W.finite_supp.toFinset
  refine ⟨s, 1, fun i x => if W.rel i (f x) (g x) then 1 else 0, ?_, ?_⟩
  · intro i x y e
    have he : W.rel i (f x) (g x) ↔ W.rel i (f y) (g y) :=
      ⟨fun h => W.trans (W.symm (hf e)) (W.trans h (hg e)),
       fun h => W.trans (hf e) (W.trans h (W.symm (hg e)))⟩
    simp only [he]
  · intro x
    have he : (∀ i ∈ s, W.rel i (f x) (g x)) ↔ f x = g x := by
      constructor
      · intro h
        apply hs
        intro i
        by_cases hi : i ∈ W.supp
        · exact h i (by simpa [s])
        · exact W.rel_of_notMem hi _ _
      · intro h
        simp [h]
    simp only [one_mul, Finset.prod_boole, he]

end OAI.NumberTheory.ExtendedRiemannHypothesis.View
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_View_Push
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pushforward and expansion identities
-/

section

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

variable {X Y Z X' Y' K : Type}

section
variable [AddCommMonoid K]

theorem push_apply_filter [Fintype X] [DecidableEq Y] (f : X → Y) (T : X → K) (y : Y) :
    push f T y = ∑ x with f x = y, T x := by
  rw [push, finsum_eq_sum_of_fintype]
  exact (Finset.sum_subtype _ (by simp) T).symm

theorem push_apply [Fintype X] [DecidableEq Y] (f : X → Y) (T : X → K) (y : Y) :
    push f T y = ∑ x, if f x = y then T x else 0 := by
  rw [push_apply_filter, Finset.sum_filter]

theorem push_injective (f : X → Y) (hf : Function.Injective f) (T : X → K) (x : X) :
    push f T (f x) = T x :=
  finsum_eq_single (fun z : {z // f z = f x} => T z) ⟨x, rfl⟩ fun z h => (h (Subtype.ext (hf z.2))).elim

@[simp]
theorem push_id (T : X → K) : push id T = T :=
  funext (push_injective id Function.injective_id T)

theorem push_equiv (e : X ≃ Y) (T : X → K) :
    push e T = T ∘ e.symm := by
  funext y
  obtain ⟨x, rfl⟩ := e.surjective y
  simp [push_injective e e.injective]

theorem push_push [Finite X] [Finite Y] (g : Y → Z) (f : X → Y) (T : X → K) :
    push g (push f T) = push (g ∘ f) T := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  funext z
  rw [push_apply_filter]
  simp_rw [push_apply]
  rw [Finset.sum_comm]
  simp

end

section
variable [CommSemiring K]

theorem sum_push_mul [Fintype X] [Fintype Y] (f : X → Y) (T : X → K) (g : Y → K) :
    ∑ y, push f T y * g y = ∑ x, T x * g (f x) := by
  classical
  simp_rw [push_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

end


/-! ## Expansion -/

end OAI.NumberTheory.ExtendedRiemannHypothesis.View
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_View_Restrictions
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Restriction calculus on views

In particular the key principle: presenting a tensor via a comap
view is equivalent to pushing the coefficients forward via fiber
sums. Consequently instead of working on the canonical expansion,
one may use *any* expansion on a layout inducing the same local
relations, with the same push-forward recipe.

We work first at the level of restrictions with local kernels over a
specified subring. This is useful throughout, including to exhibit
algebraic degenerations over a field extension. Reindexings,
duplications etc. work over any subring, thus also give price
inequalities for any of our prices.
-/

section

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

open OAI.NumberTheory.ExtendedRiemannHypothesis View

variable {S X Y Z K : Type} [CommRing K]

/-- Apply a kernel that may depend on the input summand, provided
it uses only the corresponding local information. -/
theorem ires_push_kernel [Fintype X] [Finite Y] [Finite Z]
    {R : Subring K} {L : Layout S Y} {M : Layout S Z} {f : X → Y}
    {T : X → K} {U : Z → K} {k : X × Z → R}
    (hk : ((L.view.comap f).prod M.view).Pure k)
    (h : ∀ z, U z = ∑ x, T x * k (x, z)) :
    L.IRes R (push f T) M U := by
  let := Fintype.ofFinite Y
  change ((L.prod M).view.comap (Prod.map f id)).Pure k at hk
  obtain ⟨k', hk', h'⟩ := hk.exists_extend
  refine ires_iff.mpr ⟨k', hk', fun z => ?_⟩
  rw [sum_push_mul, h]
  exact Finset.sum_congr rfl fun x _ => congrArg (fun c : R => T x * (c : K)) (h' (x, z)).symm

/-- Present a tensor on one layout or another. If the first layout
can locally decode the second, the second expansion is a local image. -/
theorem ires_push_push [Finite X] [Finite Y] [Finite Z]
    (R : Subring K) {L : Layout S Y} {M : Layout S Z} {f : X → Y} {g : X → Z}
    (T : X → K) (h : M.view.comap g ≤ L.view.comap f) :
    L.IRes R (push f T) M (push g T) := by
  classical
  let := Fintype.ofFinite X
  apply ires_push_kernel (k := fun p => if g p.1 = p.2 then 1 else 0)
  · exact View.pure_eq M.separates_view (fun _ _ _ k => h k.1) le_sup_right
  · intro z
    rw [push_apply]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : g x = z <;> simp [hx]

end OAI.NumberTheory.Transcendence.Tensor.Layout

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

open OAI.NumberTheory.Transcendence.Tensor

variable {S X Y Z K : Type} [CommRing K]

section
variable [Finite X] [Finite Y] {R : Subring K} {V : View S X} {W : View S Y}

/-- Any realization restricts to the canonical one. -/
theorem ires_to_expand (R : Subring K) (T : X → K)
    (L : Layout S Y) (f : X → Y) (h : V ≤ L.view.comap f) :
    L.IRes R (push f T) V.layout (V.expand T) :=
  Layout.ires_push_push R T (by rwa [comap_encode])

theorem ires_of_expand (R : Subring K) (T : X → K)
    (L : Layout S Y) (f : X → Y) (h : L.view.comap f ≤ V) :
    V.layout.IRes R (V.expand T) L (push f T) :=
  Layout.ires_push_push R T (by rwa [comap_encode])

/-- Group terms according to an arbitrary function. -/
theorem ires_push (R : Subring K) (T : X → K) (f : X → Y) (h : W.comap f ≤ V) :
    V.IRes R T W (push f T) := by
  unfold IRes expand
  rw [push_push]
  exact ires_of_expand R T W.layout (W.encode ∘ f)
    (by rw [← comap_comap, comap_encode]; exact h)

theorem ires_of_push (R : Subring K) (T : X → K) (f : X → Y) (h : V ≤ W.comap f) :
    W.IRes R (push f T) V T := by
  unfold IRes expand
  rw [push_push]
  exact ires_to_expand R T W.layout (W.encode ∘ f)
    (by rw [← comap_comap, comap_encode]; exact h)

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.View
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_View_API
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pricing views

Restriction, reindexing, products, expansion, and basic values.

The restrictions here use kernels pure over a subring.
For a mixed classical/tensor system one may append outputs of a
pure kernel into layout-indexed labels; see `Price.cost_append`,
`Price.cost_kernel`. One may group arbitrarily many assignments
via a local function and add their coefficients; see
`Price.cost_push`. The case of perfect local coding in both
directions becomes simply `Price.cost_comap`. These operations
combine to avoid explicit manipulations with layouts and local
linear maps.

For converting to/from the bare `Price` API:
* Represent a layout-based tensor as a view: `Price.cost_view`.
* Represent a view on any layout via padding: `Price.cost_realize`.
* Collapse or change sites and pad at once: `Price.cost_map`.
* The latter also gives a fixed tensor to vary with site placement.

All apply directly to thermal or cold prices; many also work
for prices on abstract sites.
-/

section

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S X Y Z K : Type} [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}

namespace Price

open View

variable (p : Price W v)

/-! ## Basic reindexing -/

section
variable [Finite X] [Finite Y] {V : View S X} {V' : View S Y}

theorem cost_le_of_ires {R : Subring K} (hR : ∀ a ∈ R, v a ≤ 1)
    {T : X → K} {U : Y → K} (h : V.IRes R T V' U) :
    p.cost V' U ≤ p.cost V T :=
  p.val_le_of_ires hR h

theorem cost_push (T : X → K) (f : X → Y) (h : V'.comap f ≤ V) :
    p.cost V' (push f T) ≤ p.cost V T :=
  p.cost_le_of_ires p.toFlexPrice.integral_bot (ires_push _ T f h)

theorem cost_comap (V : View S Y) (f : X → Y) (T : X → K) :
    p.cost (V.comap f) T = p.cost V (push f T) :=
  le_antisymm
    (p.cost_le_of_ires p.toFlexPrice.integral_bot (ires_of_push _ T f le_rfl))
    (p.cost_push T f le_rfl)

theorem cost_equiv (e : X ≃ Y) (h : V'.comap e = V)
    {T : X → K} {U : Y → K} (hT : ∀ x, U (e x) = T x) :
    p.cost V T = p.cost V' U := by
  rw [← h, cost_comap, push_equiv]
  exact congrArg (p.cost V') (by simp [← funext hT, Function.comp_def])

end

/-! ## Realizations and placement -/

/-! ## Kernels -/

/-! ## Basic values -/

/-! ## Products -/

end Price
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Read_Mask
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.cell_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The profile of a mask

A finite family of cells represents the minimum of their supports. A family
of finite site sets can also be used: each gives a cell by taking convex hull
with the origin.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

namespace Cell

variable (K L : Cell)

@[simp] lemma profile_le_profile : K.profile ≤ L.profile ↔ K ≤ L := K.support_le_support L

end Cell

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Reflection_Fan_Tree
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Half-space decision trees

Sectors, their sides, and a logarithmic-depth binary search tree that sorts
points into bins. Branches may be taken on the boundaries arbitrarily.
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan

variable {n : ℕ} (f : Fan n)

lemma mem_inside_iff {i : Bin n} {P : Plane} :
    P ∈ f.inside i ↔ ∀ v ∈ f.sides i, 0 < ⟪v, P⟫ := by
  cases i <;>
    simp [inside, sides, normal, inner_sub_left, real_inner_smul_left]

lemma mem_cover_iff {i : Bin n} {P : Plane} :
    P ∈ f.cover i ↔ ∀ v ∈ f.sides i, 0 ≤ ⟪v, P⟫ := by
  cases i <;>
    simp [cover, sides, normal, inner_sub_left, real_inner_smul_left]

lemma inside_subset_cover (i : Bin n) : f.inside i ⊆ f.cover i :=
  fun _ hi => f.mem_cover_iff.mpr fun v hv => (f.mem_inside_iff.mp hi v hv).le

lemma unique {P : Plane} {i j : Bin n} (hi : P ∈ f.inside i) (hj : P ∈ f.cover j) :
    i = j := by
  by_cases bi : i = .back
  · subst i
    have hz : ⟪f.x, P⟫ < 0 := hi
    cases j
    · rfl
    all_goals simp only [cover, Set.mem_ofPred_eq] at hj
    all_goals exact (not_lt_of_ge hj.1 hz).elim
  have hz : 0 < ⟪f.x, P⟫ := by
    cases i
    · exact (bi rfl).elim
    all_goals simp only [inside, Set.mem_ofPred_eq] at hi
    all_goals exact hi.1
  have bj : j ≠ .back := by
    rintro rfl
    exact not_lt_of_ge (show ⟪f.x, P⟫ ≤ 0 from hj) hz
  -- Both in front. Compare the relevant endpoints via monotonicity.
  have m {a b : Fin (n + 1)} (h : a ≤ b) :
      f.cut a * ⟪f.x, P⟫ ≤ f.cut b * ⟪f.x, P⟫ :=
    mul_le_mul_of_nonneg_right (f.mono h) hz.le
  cases i
  · contradiction
  all_goals cases j
  all_goals try exact (bj rfl).elim
  all_goals simp only [inside, cover, Set.mem_ofPred_eq] at hi hj
  · rfl
  · exact (hi.2.not_ge ((m (Fin.zero_le _)).trans hj.2.1)).elim
  · exact (hi.2.not_ge ((m (Fin.zero_le _)).trans hj.2)).elim
  · exact (hi.2.1.not_ge (hj.2.trans (m (Fin.zero_le _)))).elim
  · rename_i i j
    rcases lt_trichotomy i j with h | h | h
    · exact (hi.2.2.not_ge ((m (a := i.succ) (b := j.castSucc) h).trans hj.2.1)).elim
    · rw [h]
    · exact (hi.2.1.not_ge (hj.2.2.trans (m (b := i.castSucc) (a := j.succ) h))).elim
  · exact (hi.2.2.not_ge ((m (Fin.le_last _)).trans hj.2)).elim
  · exact (hi.2.not_ge (hj.2.trans (m (Fin.zero_le _)))).elim
  · exact (hi.2.not_ge (hj.2.2.trans (m (Fin.le_last _)))).elim
  · rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Birth_Square
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Amalgamation of births

The pushout of two extensions has label space the pullback of the
label spaces. Such squares paste, are unique up to isomorphism (hence
determine the price), and exist subject to surjectivity. This proves

* `Nominal.of_exists`: any presentation of the contextual extension
  suffices to check the estimate
* `Born.trans`: composition adds errors
* `Born.push`: stability under extension.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Birth

open OAI.NumberTheory.Transcendence.Tensor Function

variable {S T U V : State} {b c ε δ : ℝ}

theorem Hom.ext {f g : Hom S T} (h : ∀ x, f x = g x) : f = g := by
  have := funext h
  cases f; cases g; cases this; rfl

theorem Hom.price_eq (f : Hom S T) (hf : Surjective f)
    (hr : ∀ ⦃s x y⦄, S.center.rel s (f x) (f y) → T.center.rel s x y)
    {K : Type} [Field K] (p : ColdPrice K) :
    p.center S.view = p.center T.view := by
  have hi : Injective f := by
    intro x y hxy
    have : T.center.rel 0 x y := hr (by rw [hxy])
    exact this.2 rfl
  let e := Equiv.ofBijective f ⟨hi, hf⟩
  have h : S.center.comap e = T.center := le_antisymm f.map (fun _ _ _ hxy => hr hxy)
  symm
  unfold Price.center
  rw [p.cost_equiv e h (T := 1) (U := 1) (fun _ => rfl)]

namespace Square

variable {f : Hom S T} {g : Hom S U} {h : Hom T V} {i : Hom U V}
variable {T' V' : State}

theorem flip (hs : Square f g h i) : Square g f i h where
  comm x := (hs.comm x).symm
  pair y x hyx := by
    obtain ⟨z, hz, hz'⟩ := hs.pair x y hyx.symm
    exact ⟨z, hz', hz⟩
  rel := fun h₁ h₂ => hs.rel h₂ h₁

theorem inj (hs : Square f g h i) {x y} (ht : h x = h y) (hu : i x = i y) :
    x = y := by
  have := hs.rel (s := 0) (x := x) (y := y) (by rw [ht]) (by rw [hu])
  exact this.2 rfl

theorem surj (hs : Square f g h i) (hf : Surjective f) : Surjective i := by
  intro y
  obtain ⟨x, hx⟩ := hf (g y)
  obtain ⟨z, -, hz⟩ := hs.pair x y hx
  exact ⟨z, hz⟩

theorem paste {f' : Hom T T'} {h' : Hom T' V'} {i' : Hom V V'}
    (hs : Square f g h i) (hs' : Square f' h h' i') :
    Square (f.trans f') g h' (i.trans i') where
  comm x := by rw [Hom.trans_apply, hs'.comm, hs.comm]; rfl
  pair x y hxy := by
    obtain ⟨z, hz, hz'⟩ := hs.pair (f' x) y hxy
    obtain ⟨w, hw, hw'⟩ := hs'.pair x z hz.symm
    exact ⟨w, hw, by rw [Hom.trans_apply, hw', hz']⟩
  rel h₁ h₂ := by
    refine hs'.rel h₁ (hs.rel ?_ h₂)
    rw [← hs'.comm, ← hs'.comm]
    exact f'.rel h₁

theorem id (f : Hom S T) : Square f (.id S) (.id T) f where
  comm _ := rfl
  pair x _ h := ⟨x, rfl, h⟩
  rel := fun ht _ => ht

theorem price_eq (hs : Square f g h i) {h' : Hom T V'} {i' : Hom U V'}
    (hs' : Square f g h' i') {K : Type} [Field K] (p : ColdPrice K) :
    p.center V.view = p.center V'.view := by
  choose φ hφ iφ using fun x => hs.pair _ _ (hs'.comm x)
  have hr (s) (x y) :
      V.center.rel s (φ x) (φ y) ↔ V'.center.rel s x y := by
    constructor
    · intro hxy
      exact hs'.rel (by rw [← hφ, ← hφ]; exact h.rel hxy)
        (by rw [← iφ, ← iφ]; exact i.rel hxy)
    · intro hxy
      exact hs.rel (by rw [hφ, hφ]; exact h'.rel hxy)
        (by rw [iφ, iφ]; exact i'.rel hxy)
  let e : Hom V V' := ⟨φ, fun _ _ _ => (hr ..).mpr⟩
  refine e.price_eq ?_ (fun _ _ _ => (hr ..).mp) p
  intro x
  obtain ⟨y, hy, hy'⟩ := hs'.pair _ _ (hs.comm x)
  exact ⟨y, hs.inj ((hφ y).trans hy) ((iφ y).trans hy')⟩

theorem exists_of_surjective (g : Hom S U) (hf : Surjective f) :
    ∃ (V : State) (h : Hom T V) (i : Hom U V), Square f g h i := by
  let E := {xy : T.E × U.E // f xy.1 = g xy.2}
  have : Nonempty E := by
    obtain ⟨y⟩ := U.nonempty
    obtain ⟨x, hx⟩ := hf (g y)
    exact ⟨⟨(x, y), hx⟩⟩
  let V := State.mk E (T.center.comap (fun x => x.val.1) ⊔ U.center.comap (fun x => x.val.2))
  let h : Hom T V := ⟨fun x => x.val.1, fun _ _ _ hxy => hxy.1.1⟩
  let i : Hom U V := ⟨fun x => x.val.2, fun _ _ _ hxy => hxy.1.2⟩
  refine ⟨V, h, i, fun x => x.property, fun x y hxy => ⟨⟨(x, y), hxy⟩, rfl, rfl⟩, ?_⟩
  intro s x y ht hu
  refine ⟨⟨ht, hu⟩, ?_⟩
  intro hs
  exact Subtype.ext (Prod.ext (ht.2 hs) (hu.2 hs))

end Square

variable {f : Hom S T}

/-- To prove the birth bound it suffices to exhibit a suitable
presentation of each contextual extension (amalgamation) and prove
the bound there. -/
theorem Nominal.of_exists (h : ∀ U (g : Hom S U),
    ∃ (V : State) (j : Hom T V) (i : Hom U V),
      Square f g j i ∧ ∀ ⦃K : Type⦄ [Field K] (p : ColdPrice K),
        p.center V.view - p.center U.view ∈ Set.Icc b (b + ε)) : Nominal f b ε := by
  intro U V g _ _ hs K _ p
  obtain ⟨_, _, _, hs', hp⟩ := h U g
  rw [hs.price_eq hs' p]
  exact hp p

theorem Born.refl (S : State) : Born (.id S) 0 := by
  refine ⟨fun x => ⟨x, rfl⟩, 0, Nominal.of_exists ?_⟩
  intro U g
  exact ⟨_, _, _, (Square.id g).flip, fun _ _ _ => by simp⟩

theorem Born.mono (h : Born f ε) (hε : ε ≤ δ) : Born f δ := by
  obtain ⟨hs, b, hb⟩ := h
  refine ⟨hs, b, ?_⟩
  intro _ _ _ _ _ sq _ _ p
  exact ⟨(hb sq p).1, (hb sq p).2.trans (by gcongr)⟩

theorem Born.trans {g : Hom T U} (hf : Born f ε) (hg : Born g δ) :
    Born (f.trans g) (ε + δ) := by
  obtain ⟨hf, b, hb⟩ := hf
  obtain ⟨hg, c, hc⟩ := hg
  refine ⟨hf.comp hg, b + c, Nominal.of_exists ?_⟩
  intro S' i
  obtain ⟨T', h, _, sq⟩ := Square.exists_of_surjective i hf
  obtain ⟨U', _, _, sq'⟩ := Square.exists_of_surjective h hg
  refine ⟨_, _, _, sq.paste sq', ?_⟩
  intro K _ p
  obtain ⟨lb, ub⟩ := hb sq p
  obtain ⟨lb', ub'⟩ := hc sq' p
  exact ⟨by linarith, by linarith⟩

variable {g : Hom S U} {h : Hom T V} {i : Hom U V}

theorem Nominal.push (hb : Nominal f b ε) (sq : Square f g h i) : Nominal i b ε := by
  intro _ _ _ _ _ sq'
  exact hb (sq.flip.paste sq'.flip).flip

theorem Born.push (hb : Born f ε) (sq : Square f g h i) : Born i ε := by
  obtain ⟨hs, b, hb⟩ := hb
  exact ⟨sq.surj hs, b, hb.push sq⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Birth
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Birth_Can
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Building sequences of births

Convenient proof rules for `Can`. With these rules one can reflect
the linear order of construction in a Lean proof.

A typical step is of the form

    refine h.bind δ ?_ ?_

where `h : Can S ε P`. We must check the budget for the whole
construction is at least ε + δ. Then

    intro T f x hx

gives a signal `x : T.E → A` and a guarantee

    hx : ∀ U g, P U (f.trans g) (x ∘ g)

(which may be tested at the identity); the remaining goal concerns
building in `T` with budget δ. Subsequent manipulations of the signal
in this or later states are by pure functions using `x` pulled back
along the appropriate projections.

Independent constructions can be put together with `Can.pi`.
-/

section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Birth

variable {S T : State} {A B : Type} {ε δ : ℝ}
variable {P : (T : State) → Hom S T → (T.E → A) → Prop}
variable {Q : (T : State) → Hom S T → (T.E → B) → Prop}

theorem Can.pure (x : S.E → A) (hε : 0 ≤ ε)
    (hx : ∀ T f, P T f (x ∘ f)) : Can S ε P :=
  ⟨S, .id S, (Born.refl S).mono hε, x, hx⟩

theorem Can.bind {budget : ℝ} (h : Can S ε P) (δ : ℝ) (hδ : ε + δ ≤ budget)
    (k : ∀ T (f : Hom S T) (x : T.E → A),
      (∀ U (g : Hom T U), P U (f.trans g) (x ∘ g)) →
      Can T δ (fun U g => Q U (f.trans g))) : Can S budget Q := by
  obtain ⟨T, f, hb, x, hx⟩ := h
  obtain ⟨U, g, hb', y, hy⟩ := k T f x hx
  exact ⟨U, f.trans g, (hb.trans hb').mono hδ, y, hy⟩

/-- Convenient binding with budget bookkeeping delayed by subtraction. -/
theorem Can.thenDo (h : Can S ε P)
    (k : ∀ T (f : Hom S T) (x : T.E → A),
      (∀ U (g : Hom T U), P U (f.trans g) (x ∘ g)) →
      Can T (δ - ε) (fun U g => Q U (f.trans g))) : Can S δ Q :=
  h.bind _ (by linarith) k

/-- Finish by a pure computation on the signal. This may depend
on the original labels too. -/
theorem Can.map (h : Can S ε P) (φ : S.E → A → B)
    (k : ∀ T f x, P T f x → Q T f (fun t => φ (f t) (x t))) :
    Can S ε Q := by
  refine h.thenDo ?_
  intro T f x hx
  exact .pure (fun t => φ (f t) (x t)) (by simp)
    fun U g => k U (f.trans g) (x ∘ g) (hx U g)

theorem Can.weaken {P' : (T : State) → Hom S T → (T.E → A) → Prop}
    (h : Can S ε P) (k : ∀ T f x, P T f x → P' T f x) :
    Can S ε P' :=
  h.map (fun _ x => x) k

/-- A construction can be postponed and used at a later state. -/
theorem Can.push (h : Can S ε P) (g : Hom S T) :
    Can T ε (fun U i => P U (g.trans i)) := by
  obtain ⟨U, f, hb, x, hx⟩ := h
  obtain ⟨V, j, i, sq⟩ := Square.exists_of_surjective g hb.surj
  have comm : f.trans j = g.trans i := Hom.ext sq.comm
  refine ⟨V, i, hb.push sq, x ∘ j, ?_⟩
  intro W k
  change P W ((g.trans i).trans k) _
  rw [← comm]
  exact hx W (j.trans k)

theorem Can.prod (h : Can S ε P) (k : Can S δ Q) :
    Can S (ε + δ) fun U f (z : U.E → A × B) =>
      P U f (fun t => (z t).1) ∧ Q U f (fun t => (z t).2) := by
  refine h.bind δ le_rfl ?_
  intro T f x hx
  refine (k.push f).map (fun t y => (x t, y)) ?_
  intro U g y hy
  exact ⟨hx U g, hy⟩

theorem Can.pi {ι : Type} [Fintype ι] {A : ι → Type} {ε : ι → ℝ}
    {P : (i : ι) → (T : State) → Hom S T → (T.E → A i) → Prop}
    (h : ∀ i, Can S (ε i) (P i)) :
    Can S (∑ i, ε i) fun T f (x : T.E → ∀ i, A i) =>
      ∀ i, P i T f (fun t => x t i) := by
  classical
  have : ∀ i, Nonempty (A i) := by
    intro i
    obtain ⟨T, _, _, x, _⟩ := h i
    exact T.nonempty.map x
  suffices h' : ∀ s : Finset ι, Can S (∑ i ∈ s, ε i) fun T f (x : T.E → ∀ i, A i) =>
      ∀ i ∈ s, P i T f (fun t => x t i) from
    (h' Finset.univ).weaken fun _ _ _ hx i => hx i (Finset.mem_univ i)
  intro s
  induction s using Finset.induction_on with
  | empty => exact .pure (fun _ i => Classical.choice (this i)) (by simp) (by simp)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine ((h i).prod ih).map (fun _ z => Function.update z.2 i z.1) ?_
    rintro T f x ⟨hx, hy⟩ j hj
    rcases Finset.mem_insert.mp hj with rfl | hjs
    · simpa using hx
    · simpa [Function.update_of_ne (ne_of_mem_of_not_mem hjs hi)] using hy j hjs

end OAI.NumberTheory.ExtendedRiemannHypothesis.Birth
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Seed_Endpoint
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_pair _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Endpoints for the high digit

Conditions at endpoints use the open sector of the output interval. Endpoints are defined
on all of `Momentum`, avoiding a reduction to finite points in the tag test itself.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

namespace ClockSector

theorem core_of {p : Plane} {I : ClockSector} (h : 0 < p 0) :
    I.core (Momentum.of p) ↔ I.interior p := by
  simp only [core, Momentum.coord, Momentum.of, evalMomentum, EReal.coe_lt_coe_iff]
  simp [interior, PiLp.inner_apply, Fin.sum_univ_two, h, lt_div_iff₀ h, div_lt_iff₀ h]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

theorem endpoint_of {p : Plane} {I : ClockSector} :
    I.Endpoint (Momentum.of p) ↔
      (0.9 ≤ p 0 ∧ p 0 ≤ 1.1) ∧ I.interior p := by
  rw [Endpoint, Momentum.clockHoriz_of_q846]
  exact and_congr_right fun h => core_of (lt_of_lt_of_le (by norm_num) h.1)

end ClockSector

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Seed_Basic
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.instCompactSpace _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.instT2Space _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Seed payload basics
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.SeedBank

open NumberField OAI.NumberTheory.Transcendence.Tensor

variable {K : Type} [Field K] [NumberField K] {q m n C : ℕ} {Z : ℝ}
variable {E : Type} {V : View Plane E} {o : Sig n E (𝓞 K)} {S : SeedBank K n E}

/-- Pass to larger uniform constant. -/
theorem ValidAt.mono (h : S.ValidAt q m C Z V o) {C' : ℕ}
    (hm : 1 ≤ m) (hl : 1 ≤ Real.log m) (hc : C ≤ C') :
    S.ValidAt q m C' Z V o :=
  { h with
    M_upper := h.M_upper.trans (pow_le_pow_right₀ (by exact_mod_cast hm) hc)
    card_X := h.card_X.trans (pow_le_pow_right₀ hm hc)
    card_W := h.card_W.trans (pow_le_pow_right₀ hm hc)
    width_x i j e := (h.width_x i j e).mono (pow_le_pow_right₀ hl hc)
    width_y i j e := (h.width_y i j e).mono (pow_le_pow_right₀ hl hc) }

/-- Pull the payload along a projection respecting centered views. -/
theorem ValidAt.pull (h : S.ValidAt q m C Z V o)
    {E' : Type} {V' : View Plane E'} {f : E' → E} (hf : V.center.comap f ≤ V'.center) :
    (S.pull f).ValidAt q m C Z V' (fun i ↦ o i ∘ f) :=
  let hf' : V.comap f ≤ V'.center := fun _ _ _ h ↦ (hf h).1
  { h with
    width_x i j e := h.width_x i j _
    width_y i j e := h.width_y i j _
    holds_x i j := (h.holds_x i j).pull hf
    holds_y i j := (h.holds_y i j).pull hf
    perm_pos i := (h.perm_pos i).pull hf
    perm_neg i := (h.perm_neg i).pull hf
    eq := by
      rw [h.eq]
      funext j e
      simp only [Function.comp_apply, Finset.sum_apply]
      rfl
    agree t ht i j P hp := h.agree _ (ht.project hf') i j P hp
    localize t ht i j P hh hp := h.localize _ (ht.project hf') i j P hh hp }

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.SeedBank
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Seed_EndpointStable
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.instCompactSpace _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.instT2Space _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rigidity of endpoint tests
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Momentum

theorem ClockSector.stable_core (I : ClockSector) : Stable I.core :=
  ((stableObs_coord _).gt _).and ((stableObs_coord _).lt _)

theorem ClockSector.stable_endpoint (I : ClockSector) : Stable I.Endpoint :=
  stable_clockHoriz_q846.and I.stable_core

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Scl_Search
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Search backend for `scl`

Input: guarded linear equalities and inequalities among real
quantities. Guards are also linear inequalities on those quantities.
Goal: derive a contradiction. We also add rules dynamically based on
the meaning of quantities (e.g., one is the log of another).

Algorithm overview:

* DPLL-style search, with a heuristic preference for saturating
  (finding consequences *without* case-splitting).
  The procedure is incomplete; it may not find the right cuts or
  may run out of resources.
* All the actual logical steps build (lazy) proofs. At a node, we want
  to prove False assuming all current branch literals. A new assumption
  may already give a conflict; there are also other possibilities, e.g.,
  no immediate effect, or triggering a wave of new inferences.
* `State.lp`: linear relaxation. We push unconditional facts (within
  the current branch) into the simplex engine; not the guarded clauses.
  We can check feasibility and get conflict proofs or a satisfying model
  (rational assignment). In particular this suffices for all the linear
  reasoning when there's no other structure.
* `infer`: exploit a rule for a new linear fact, forward when the guards
  are known, or backward when we can prove the negation of the conclusion
  and all guards but one. This uses an oracle (`prove?`: lookup, bounds,
  optionally LP entailment). Assertions to LP are implied by our problem
  and branch literals — *not* necessarily LP consequences of previous
  assertions.
* `State.known` / bounds: knowledge that should also hold in every model
  of the linear relaxation. We try to keep many guards resolved there
  because it's easier on the search. Much cheaper than making an LP query
  per guard, and more useful than just waiting for the model to suggest
  a cut on that guard. Interval propagation (`Bounds` below) is a
  workhorse.
* `Aliases`: direct equalities, also deriving equalities between
  logarithms by congruence.
* `lift`: when asserting a simple inequality, add a rule to lift it
  to logs (on the positive side). New assertions may in turn be lifted.
  E.g., an inequality on products of positives turns into an inequality
  on sums of logs; simplifying and lifting again might turn it into an
  inequality between logs-of-logs.
* `level`:
  1. Saturation loop (`State.step`) on interval bounds and deterministic
     rule propagation (watches for variables whose intervals/signs have
     changed). This doesn't call LP, so is fast and often incomplete.
  2. LP feasibility check. Try more deterministic inference (`eager`
     plugin and low-priority rules).
  3. The current model looks good so far. Find violated rules
     (`RuleViolated`) and run plugin producing suggested cuts by
     additional rules. Attempt deterministic propagation (`infer`)
     using LP queries as well, on a few high-priority cuts. Any new
     fact from such a propagation will cut off the model.
  4. Still stuck? Propose a case split on an unproved guard.
* `solve`: split and recurse if necessary. Conflict proofs come back
  with dependency information. If a branch wasn't used, we can prune.

Search parameters such as priorities and budget charges are heuristics
tuned to inequality problems from the project. Rank field on facts/rules:

* 0: primary; important also to lift. Through 3: used for cut generation,
  e.g., consider cancellations after lifting.
* 10: less useful for cuts; watch heuristic puts less emphasis on
  backward propagation.
* ≥100: don't watch.
* 200: flag to try after saturation (stored in `State.weak`).

The guardrails against excessive resource use are also heuristics.
-/

/-!
# Interval propagation

A fast but incomplete consequence procedure for the linear part.
We have hundreds of terms, and would like to know not just a feasible
assignment but the implied signs, to enable guarded rules. We propagate
explicit bounds on single variables (relative to our unit variable);
these are less sensitive to the choice of simplex basis.

This is a *finite* saturation: we limit the number of changes to
each endpoint. Sign improvements are prioritized.
-/

/-!
# Sparse echelon normal form

Used heuristically to select pairs of terms to relate, particularly
when they only come together after cancellation.
-/


/-!
# Search

A small search engine combining sparse linear real arithmetic with
guards and dynamic cut generation. All "known" facts carry proofs,
possibly depending on current case-split hypotheses.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl

section

theorem splitGuard (a b : ℝ) (h : a ≤ b → False) (g : b < a → False) : False :=
  (le_or_gt a b).elim h g

end

end OAI.NumberTheory.Transcendence.Arith.Scl
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Seed_Localize
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.cell_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_neg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_pair _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_smul _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.TagTest.project_l _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.TagTest.project_toCoreTest _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Localize a high seed's first factors

Re-split each distinct shared first factor, separately in each lane.
For estimates we can simply fix a sufficiently large, polynomial, fan
parameter; the width after this step only has to be polylog in multiplicity
(note we don't change the observable, whose width must remain polylog
in **precision**).
-/

noncomputable section

/-!
## Fan for re-splitting a seed's first packet

Its middle bin isolates the open sector containing the original angle.
This serves the same purpose as the fan in "Localizing the bits" (line 8317);
the two sector cuts suffice since we also cut first along the vertical.
-/
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector

open OAI.NumberTheory.Transcendence.Tensor (Plane)

theorem mem_inside_fan_mid {I : ClockSector} {p : Plane} :
    p ∈ I.fan.inside (.mid 0) ↔ I.interior p := by
  by_cases h : 0 < p 0
  · simp [fan, Fan.inside, EuclideanSpace.inner_single_left, interior, h,
      lt_div_iff₀ h, div_lt_iff₀ h]
  · simp [fan, Fan.inside, EuclideanSpace.inner_single_left, interior, h]

end OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector

/-!
## Separating anchor and output

Purely planar obstruction to a contribution from the discard pieces when re-splitting a
seed's bit packet, as in the argument immediately after (a:bitanchor). We measure separation
by a multiple of the linear functional `Iy.lo * s - r`, avoiding slope division in the
addition step.
-/
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple
open OAI.NumberTheory.Transcendence.Tensor

variable {q M : ℝ} {Ix Iy Iw : ClockSector}

private theorem ec57982_3315_1_3 :
    ∀ (M : Real), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv M)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true M))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) M → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv M)) (And (@LT.lt Real Real.instLT M (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv M) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) M → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv M)) (@LE.le Real Real.instLE M (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv M) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true M

private theorem ec57982_3315_1_28 :
    ∀ (y : Real) (s : Bool) (n d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale ec57982_3315_1_21 (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) s n d → OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec57982_3315_1_21 y) y s n d :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec57982_3315_1_21

private theorem ec57982_3315_1_32 :
    ∀ (q M : Real) (Ix Iy Iw : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector), OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple q M Ix Iy Iw → @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) M) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy) (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.hi Ix)) :=
  fun (q M : Real) (Ix Iy Iw : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (t : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple q M Ix Iy Iw) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.mg q M Ix Iy Iw t

private theorem ec57982_3315_1_45 :
    ∀ (q : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) q → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero q :=
  fun (q : Real) (hq : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_3315_1_21 q OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule hq

private theorem ec57982_3315_1_48 :
    ∀ (M : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) M → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) M ec57982_3315_1_15)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) M ec57982_3315_1_15)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec57982_3315_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true M))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) M → @LE.le Real Real.instLE M (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) M ec57982_3315_1_15) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (M : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true M ec57982_3315_1_15 ((by decide +kernel))).2

private theorem ec57982_3315_1_71 :
    ∀ (q : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec57982_3315_1_62 q) q Bool.false (nat_lit 1000) (nat_lit 1) :=
  fun (q : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec57982_3315_1_62 q Bool.false (nat_lit 1000) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000))

private theorem ec57982_3315_1_72 :
    ∀ (q : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec57982_3315_1_64 q) q Bool.false (nat_lit 2) (nat_lit 1) :=
  fun (q : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec57982_3315_1_64 q Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))

private theorem ec57982_3315_1_78 :
    ∀ (q : Real), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec57982_3315_1_74 q))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3315_1_74 q)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3315_1_74 q) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec57982_3315_1_74 q))) (And (@LT.lt Real Real.instLT (ec57982_3315_1_74 q) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec57982_3315_1_74 q)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3315_1_74 q) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec57982_3315_1_74 q))) (@LE.le Real Real.instLE (ec57982_3315_1_74 q) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec57982_3315_1_74 q)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (q : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec57982_3315_1_74 q)

private theorem ec57982_3315_1_81 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3315_1_58 M) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3315_1_44 Iy a) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3315_1_58 M) (ec57982_3315_1_44 Iy a))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3315_1_58 M) → @LT.lt Real Real.instLT (ec57982_3315_1_44 Iy a) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3315_1_58 M) (ec57982_3315_1_44 Iy a)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec57982_3315_1_58 M) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3315_1_44 Iy a) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3315_1_58 M) (ec57982_3315_1_44 Iy a)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec57982_3315_1_58 M) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec57982_3315_1_44 Iy a) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3315_1_58 M) (ec57982_3315_1_44 Iy a))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3315_1_58 M) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3315_1_44 Iy a) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3315_1_58 M) (ec57982_3315_1_44 Iy a))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3315_1_58 M) → @LE.le Real Real.instLE (ec57982_3315_1_44 Iy a) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3315_1_58 M) (ec57982_3315_1_44 Iy a)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57982_3315_1_58 M) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3315_1_44 Iy a) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3315_1_58 M) (ec57982_3315_1_44 Iy a)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57982_3315_1_58 M) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec57982_3315_1_44 Iy a) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3315_1_58 M) (ec57982_3315_1_44 Iy a))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3315_1_58 M) → @LE.le Real Real.instLE (ec57982_3315_1_58 M) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3315_1_58 M) (ec57982_3315_1_44 Iy a)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3315_1_44 Iy a) → @LE.le Real Real.instLE (ec57982_3315_1_44 Iy a) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3315_1_58 M) (ec57982_3315_1_44 Iy a)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3315_1_58 M) (ec57982_3315_1_44 Iy a)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3315_1_58 M) (ec57982_3315_1_44 Iy a))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3315_1_58 M)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3315_1_44 Iy a)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3315_1_58 M) (ec57982_3315_1_44 Iy a)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3315_1_58 M) (ec57982_3315_1_44 Iy a))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3315_1_58 M)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3315_1_44 Iy a)))))))))))))) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec57982_3315_1_58 M) (ec57982_3315_1_44 Iy a)

private theorem ec57982_3315_1_95 :
    ∀ (M : Real), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec57982_3315_1_56 M)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec57982_3315_1_12 M))) :=
  fun (M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec57982_3315_1_56 M) (ec57982_3315_1_12 M) Bool.false (nat_lit 1) (nat_lit 0) (ec57982_3315_1_28 (ec57982_3315_1_12 M) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one)

private theorem ec57982_3315_1_104 :
    ∀ (q : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec57982_3315_1_14 (ec57982_3315_1_90 q) ec57982_3315_1_14 (ec57982_3315_1_90 q) :=
  fun (q : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4004) ec57982_3315_1_14 (ec57982_3315_1_90 q)

private theorem ec57982_3315_1_105 :
    ∀ (q : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_3315_1_16 (ec57982_3315_1_89 q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec57982_3315_1_16 (ec57982_3315_1_89 q)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3315_1_16 d) :=
  fun (q : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec57982_3315_1_16 (ec57982_3315_1_89 q)

private theorem ec57982_3315_1_107 :
    ∀ (q : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_3315_1_16 (ec57982_3315_1_89 q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec57982_3315_1_16 (ec57982_3315_1_89 q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3315_1_16 d) :=
  fun (q : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec57982_3315_1_16 (ec57982_3315_1_89 q)

private theorem ec57982_3315_1_108 :
    ∀ (q : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec57982_3315_1_14 (ec57982_3315_1_90 q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec57982_3315_1_14 (ec57982_3315_1_90 q)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3315_1_14 d) :=
  fun (q : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4004) ec57982_3315_1_14 (ec57982_3315_1_90 q)

private theorem ec57982_3315_1_109 :
    ∀ (q : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_3315_1_16 (ec57982_3315_1_89 q) ec57982_3315_1_16 (ec57982_3315_1_89 q) :=
  fun (q : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec57982_3315_1_16 (ec57982_3315_1_89 q)

private theorem ec57982_3315_1_114 :
    ∀ (q : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec57982_3315_1_14 (ec57982_3315_1_90 q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec57982_3315_1_14 (ec57982_3315_1_90 q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3315_1_14 d) :=
  fun (q : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4004) ec57982_3315_1_14 (ec57982_3315_1_90 q)

private theorem ec57982_3315_1_125 :
    ∀ (q : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3315_1_100 q) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3315_1_46 Ix Iy) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3315_1_100 q) (ec57982_3315_1_46 Ix Iy))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3315_1_100 q) → @LT.lt Real Real.instLT (ec57982_3315_1_46 Ix Iy) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3315_1_100 q) (ec57982_3315_1_46 Ix Iy)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec57982_3315_1_100 q) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3315_1_46 Ix Iy) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3315_1_100 q) (ec57982_3315_1_46 Ix Iy)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec57982_3315_1_100 q) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec57982_3315_1_46 Ix Iy) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3315_1_100 q) (ec57982_3315_1_46 Ix Iy))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3315_1_100 q) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3315_1_46 Ix Iy) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3315_1_100 q) (ec57982_3315_1_46 Ix Iy))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3315_1_100 q) → @LE.le Real Real.instLE (ec57982_3315_1_46 Ix Iy) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3315_1_100 q) (ec57982_3315_1_46 Ix Iy)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57982_3315_1_100 q) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3315_1_46 Ix Iy) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3315_1_100 q) (ec57982_3315_1_46 Ix Iy)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57982_3315_1_100 q) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec57982_3315_1_46 Ix Iy) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3315_1_100 q) (ec57982_3315_1_46 Ix Iy))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3315_1_100 q) → @LE.le Real Real.instLE (ec57982_3315_1_100 q) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3315_1_100 q) (ec57982_3315_1_46 Ix Iy)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3315_1_46 Ix Iy) → @LE.le Real Real.instLE (ec57982_3315_1_46 Ix Iy) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3315_1_100 q) (ec57982_3315_1_46 Ix Iy)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3315_1_100 q) (ec57982_3315_1_46 Ix Iy)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3315_1_100 q) (ec57982_3315_1_46 Ix Iy))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3315_1_100 q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3315_1_46 Ix Iy)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3315_1_100 q) (ec57982_3315_1_46 Ix Iy)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3315_1_100 q) (ec57982_3315_1_46 Ix Iy))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3315_1_100 q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3315_1_46 Ix Iy)))))))))))))) :=
  fun (q : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec57982_3315_1_100 q) (ec57982_3315_1_46 Ix Iy)

private theorem ec57982_3315_1_160 :
    ∀ (q : Real), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec57982_3315_1_101 q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec57982_3315_1_80 q))) :=
  fun (q : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec57982_3315_1_101 q) (ec57982_3315_1_80 q) Bool.false (nat_lit 1) (nat_lit 0) (ec57982_3315_1_28 (ec57982_3315_1_80 q) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one)

private theorem ec57982_3315_1_162 :
    ∀ (q : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_3315_1_16 (ec57982_3315_1_89 q) ec57982_3315_1_1 (ec57982_3315_1_20 q) :=
  fun (q : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec57982_3315_1_16 (ec57982_3315_1_89 q) ec57982_3315_1_1 (ec57982_3315_1_74 q) (ec57982_3315_1_20 q) (ec57982_3315_1_109 q)

private theorem ec57982_3315_1_163 :
    ∀ (q : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec57982_3315_1_14 (ec57982_3315_1_90 q) ec57982_3315_1_2 (ec57982_3315_1_18 q) :=
  fun (q : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4004) ec57982_3315_1_14 (ec57982_3315_1_90 q) ec57982_3315_1_2 (ec57982_3315_1_73 q) (ec57982_3315_1_18 q) (ec57982_3315_1_104 q)

private theorem ec57982_3315_1_201 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec57982_3315_1_87 (ec57982_3315_1_200 q M Ix Iy a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec57982_3315_1_87 (ec57982_3315_1_200 q M Ix Iy a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3315_1_87 d) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 84) ec57982_3315_1_87 (ec57982_3315_1_200 q M Ix Iy a)

private theorem ec57982_3315_1_202 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec57982_3315_1_87 (ec57982_3315_1_200 q M Ix Iy a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec57982_3315_1_87 (ec57982_3315_1_200 q M Ix Iy a) d t :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 84) ec57982_3315_1_87 (ec57982_3315_1_200 q M Ix Iy a)

private theorem ec57982_3315_1_203 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec57982_3315_1_87 (ec57982_3315_1_200 q M Ix Iy a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec57982_3315_1_87 (ec57982_3315_1_200 q M Ix Iy a)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3315_1_87 d) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 84) ec57982_3315_1_87 (ec57982_3315_1_200 q M Ix Iy a)

private theorem ec57982_3315_1_204 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec57982_3315_1_87 (ec57982_3315_1_200 q M Ix Iy a) ec57982_3315_1_87 (ec57982_3315_1_200 q M Ix Iy a) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 84) ec57982_3315_1_87 (ec57982_3315_1_200 q M Ix Iy a)

private theorem ec57982_3315_1_206 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3315_1_205 q M Ix Iy a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3315_1_205 q M Ix Iy a) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add k l) Bool.false :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec57982_3315_1_205 q M Ix Iy a)

private theorem ec57982_3315_1_207 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3315_1_205 q M Ix Iy a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3315_1_205 q M Ix Iy a) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add k l) Bool.false :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec57982_3315_1_205 q M Ix Iy a)

private theorem ec57982_3315_1_208 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3315_1_205 q M Ix Iy a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3315_1_205 q M Ix Iy a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3315_1_205 q M Ix Iy a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec57982_3315_1_205 q M Ix Iy a)

private theorem ec57982_3315_1_209 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3315_1_205 q M Ix Iy a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3315_1_205 q M Ix Iy a) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add k l) Bool.false :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec57982_3315_1_205 q M Ix Iy a)

private theorem ec57982_3315_1_210 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add k l) (Bool.or s t) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57982_3315_1_205 q M Ix Iy a)

private theorem ec57982_3315_1_211 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3315_1_205 q M Ix Iy a) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3315_1_205 q M Ix Iy a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec57982_3315_1_205 q M Ix Iy a)

private theorem ec57982_3315_1_212 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3315_1_205 q M Ix Iy a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3315_1_205 q M Ix Iy a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec57982_3315_1_205 q M Ix Iy a)

private theorem ec57982_3315_1_213 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3315_1_205 q M Ix Iy a) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3315_1_205 q M Ix Iy a) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3315_1_205 q M Ix Iy a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec57982_3315_1_205 q M Ix Iy a)

private theorem ec57982_3315_1_216 :
    ∀ (q : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) q → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_3315_1_73 q) :=
  fun (q : Real) (hq : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4004) ec57982_3315_1_14 (ec57982_3315_1_90 q) (Nat.add ec57982_3315_1_49 ec57982_3315_1_60) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_3315_1_73 q) (nat_lit 0) (ec57982_3315_1_17 ec57982_3315_1_2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec57982_3315_1_110 q)) (ec57982_3315_1_114 q ec57982_3315_1_2 (ec57982_3315_1_73 q) (ec57982_3315_1_18 q) (ec57982_3315_1_104 q)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57982_3315_1_110 q) ec57982_3315_1_49 ec57982_3315_1_60 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec57982_3315_1_110 q) ec57982_3315_1_39 Bool.true (nat_lit 999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec57982_3315_1_110 q) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero q (nat_lit 0) ec57982_3315_1_31 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec57982_3315_1_110 q)) (ec57982_3315_1_108 q (nat_lit 1) q (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4004)) (ec57982_3315_1_163 q)) (ec57982_3315_1_45 q hq))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec57982_3315_1_110 q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) q) (ec57982_3315_1_73 q) ec57982_3315_1_40 ec57982_3315_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec57982_3315_1_110 q) q ec57982_3315_1_30 (nat_lit 1000) (ec57982_3315_1_114 q (nat_lit 1) q (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4004)) (ec57982_3315_1_163 q))) (ec57982_3315_1_108 q ec57982_3315_1_2 (ec57982_3315_1_73 q) (ec57982_3315_1_18 q) (ec57982_3315_1_104 q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec57982_3315_1_73 q) q Bool.false (nat_lit 1000) (nat_lit 0) (ec57982_3315_1_71 q))))

private theorem ec57982_3315_1_217 :
    ∀ (q M : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) q → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) q) M → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero M :=
  fun (q M : Real) (hq : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) q) (hM : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) q) M) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_3315_1_73 q) M (ec57982_3315_1_216 q hq) hM

private theorem ec57982_3315_1_218 :
    ∀ (q M : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) q → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) q) M → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_3315_1_56 M) :=
  fun (q M : Real) (hq : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) q) (hM : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) q) M) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_3315_1_12 M) (ec57982_3315_1_56 M) ((ec57982_3315_1_3 M).2.1 (ec57982_3315_1_217 q M hq hM)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec57982_3315_1_56 M) (ec57982_3315_1_12 M) (ec57982_3315_1_95 M))

private theorem ec57982_3315_1_219 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec57982_3315_1_87 (ec57982_3315_1_200 q M Ix Iy a) ec57982_3315_1_86 (ec57982_3315_1_199 q M Ix Iy a) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_202 q M Ix Iy a ec57982_3315_1_86 (ec57982_3315_1_6 q) (ec57982_3315_1_199 q M Ix Iy a) (ec57982_3315_1_204 q M Ix Iy a)

private theorem ec57982_3315_1_220 :
    ∀ (q M : Real) (Ix Iy Iw : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector), OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple q M Ix Iy Iw → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) q → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) q) M → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3315_1_100 q) (ec57982_3315_1_46 Ix Iy)) :=
  fun (q M : Real) (Ix Iy Iw : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (t : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple q M Ix Iy Iw) (hq : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) q) (hM : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) q) M) ↦ (ec57982_3315_1_125 q Ix Iy).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_3315_1_80 q) (ec57982_3315_1_101 q) ((ec57982_3315_1_78 q).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec57982_3315_1_16 (ec57982_3315_1_89 q) (Nat.add ec57982_3315_1_51 ec57982_3315_1_59) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_3315_1_74 q) (nat_lit 0) (ec57982_3315_1_19 ec57982_3315_1_1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec57982_3315_1_106 q)) (ec57982_3315_1_107 q ec57982_3315_1_1 (ec57982_3315_1_74 q) (ec57982_3315_1_20 q) (ec57982_3315_1_109 q)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57982_3315_1_106 q) ec57982_3315_1_51 ec57982_3315_1_59 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec57982_3315_1_106 q) ec57982_3315_1_42 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec57982_3315_1_106 q) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero q (nat_lit 0) ec57982_3315_1_33 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec57982_3315_1_106 q)) (ec57982_3315_1_105 q (nat_lit 1) q (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec57982_3315_1_162 q)) (ec57982_3315_1_45 q hq))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec57982_3315_1_106 q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) q) (ec57982_3315_1_74 q) ec57982_3315_1_37 ec57982_3315_1_41 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec57982_3315_1_106 q) q ec57982_3315_1_29 (nat_lit 2) (ec57982_3315_1_107 q (nat_lit 1) q (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec57982_3315_1_162 q))) (ec57982_3315_1_105 q ec57982_3315_1_1 (ec57982_3315_1_74 q) (ec57982_3315_1_20 q) (ec57982_3315_1_109 q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec57982_3315_1_74 q) q Bool.false (nat_lit 2) (nat_lit 0) (ec57982_3315_1_72 q)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec57982_3315_1_101 q) (ec57982_3315_1_80 q) (ec57982_3315_1_160 q))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_3315_1_56 M) (ec57982_3315_1_46 Ix Iy) (ec57982_3315_1_218 q M hq hM) (ec57982_3315_1_32 q M Ix Iy Iw t))

private theorem ec57982_3315_1_221 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec57982_3315_1_87 (ec57982_3315_1_200 q M Ix Iy a) ec57982_3315_1_84 (ec57982_3315_1_197 q M Ix Iy a) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_202 q M Ix Iy a ec57982_3315_1_84 (ec57982_3315_1_76 q) (ec57982_3315_1_197 q M Ix Iy a) (ec57982_3315_1_219 q M Ix Iy a)

private theorem ec57982_3315_1_223 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec57982_3315_1_87 (ec57982_3315_1_200 q M Ix Iy a) ec57982_3315_1_82 (ec57982_3315_1_196 q M Ix Iy a) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_202 q M Ix Iy a ec57982_3315_1_82 (ec57982_3315_1_0 M) (ec57982_3315_1_196 q M Ix Iy a) (ec57982_3315_1_221 q M Ix Iy a)

private theorem ec57982_3315_1_224 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec57982_3315_1_87 (ec57982_3315_1_200 q M Ix Iy a)) (ec57982_3315_1_0 M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3315_1_87 ec57982_3315_1_82) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_203 q M Ix Iy a ec57982_3315_1_82 (ec57982_3315_1_0 M) (ec57982_3315_1_196 q M Ix Iy a) (ec57982_3315_1_221 q M Ix Iy a)

private theorem ec57982_3315_1_225 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec57982_3315_1_87 (ec57982_3315_1_200 q M Ix Iy a) ec57982_3315_1_79 (ec57982_3315_1_193 q M Ix Iy a) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_202 q M Ix Iy a ec57982_3315_1_79 (ec57982_3315_1_22 M) (ec57982_3315_1_193 q M Ix Iy a) (ec57982_3315_1_223 q M Ix Iy a)

private theorem ec57982_3315_1_226 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec57982_3315_1_87 (ec57982_3315_1_200 q M Ix Iy a) ec57982_3315_1_75 (ec57982_3315_1_192 q M Ix Iy a) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_202 q M Ix Iy a ec57982_3315_1_75 (ec57982_3315_1_83 q) (ec57982_3315_1_192 q M Ix Iy a) (ec57982_3315_1_225 q M Ix Iy a)

private theorem ec57982_3315_1_227 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec57982_3315_1_87 (ec57982_3315_1_200 q M Ix Iy a) ec57982_3315_1_70 (ec57982_3315_1_190 q M Ix Iy a) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_202 q M Ix Iy a ec57982_3315_1_70 (ec57982_3315_1_50 Iy a) (ec57982_3315_1_190 q M Ix Iy a) (ec57982_3315_1_226 q M Ix Iy a)

private theorem ec57982_3315_1_228 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec57982_3315_1_87 (ec57982_3315_1_200 q M Ix Iy a) ec57982_3315_1_69 (ec57982_3315_1_189 q M Ix Iy a) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_202 q M Ix Iy a ec57982_3315_1_69 (ec57982_3315_1_66 M) (ec57982_3315_1_189 q M Ix Iy a) (ec57982_3315_1_227 q M Ix Iy a)

private theorem ec57982_3315_1_229 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3315_1_205 q M Ix Iy a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec57982_3315_1_50 Iy a)) ec57982_3315_1_135 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3315_1_205 q M Ix Iy a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_3315_1_66 M) (ec57982_3315_1_50 Iy a))) (Nat.add ec57982_3315_1_132 ec57982_3315_1_135) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_208 q M Ix Iy a (ec57982_3315_1_66 M) (ec57982_3315_1_50 Iy a) ec57982_3315_1_132 ec57982_3315_1_135 (ec57982_3315_1_201 q M Ix Iy a ec57982_3315_1_69 (ec57982_3315_1_66 M) (ec57982_3315_1_189 q M Ix Iy a) (ec57982_3315_1_227 q M Ix Iy a))

private theorem ec57982_3315_1_230 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec57982_3315_1_87 (ec57982_3315_1_200 q M Ix Iy a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec57982_3315_1_88 M Iy a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3315_1_87 ec57982_3315_1_68) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_201 q M Ix Iy a ec57982_3315_1_68 (ec57982_3315_1_88 M Iy a) (ec57982_3315_1_187 q M Ix Iy) (ec57982_3315_1_228 q M Ix Iy a)

private theorem ec57982_3315_1_231 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec57982_3315_1_87 (ec57982_3315_1_200 q M Ix Iy a)) (ec57982_3315_1_88 M Iy a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3315_1_87 ec57982_3315_1_68) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_203 q M Ix Iy a ec57982_3315_1_68 (ec57982_3315_1_88 M Iy a) (ec57982_3315_1_187 q M Ix Iy) (ec57982_3315_1_228 q M Ix Iy a)

private theorem ec57982_3315_1_232 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec57982_3315_1_87 (ec57982_3315_1_200 q M Ix Iy a) ec57982_3315_1_68 (ec57982_3315_1_187 q M Ix Iy) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_202 q M Ix Iy a ec57982_3315_1_68 (ec57982_3315_1_88 M Iy a) (ec57982_3315_1_187 q M Ix Iy) (ec57982_3315_1_228 q M Ix Iy a)

private theorem ec57982_3315_1_233 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3315_1_205 q M Ix Iy a) ec57982_3315_1_67 ec57982_3315_1_119 → @LT.lt Real Real.instLT (ec57982_3315_1_88 M Iy a) ec57982_3315_1_67 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add ec57982_3315_1_129 ec57982_3315_1_119) Bool.true :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec57982_3315_1_205 q M Ix Iy a) (ec57982_3315_1_88 M Iy a) ec57982_3315_1_67 ec57982_3315_1_129 ec57982_3315_1_119 (ec57982_3315_1_230 q M Ix Iy a)

private theorem ec57982_3315_1_234 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec57982_3315_1_87 (ec57982_3315_1_200 q M Ix Iy a)) ec57982_3315_1_7 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3315_1_87 ec57982_3315_1_63) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_203 q M Ix Iy a ec57982_3315_1_63 ec57982_3315_1_7 (ec57982_3315_1_186 q M Ix Iy) (ec57982_3315_1_232 q M Ix Iy a)

private theorem ec57982_3315_1_235 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec57982_3315_1_87 (ec57982_3315_1_200 q M Ix Iy a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec57982_3315_1_7) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3315_1_87 ec57982_3315_1_63) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_201 q M Ix Iy a ec57982_3315_1_63 ec57982_3315_1_7 (ec57982_3315_1_186 q M Ix Iy) (ec57982_3315_1_232 q M Ix Iy a)

private theorem ec57982_3315_1_236 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec57982_3315_1_87 (ec57982_3315_1_200 q M Ix Iy a) ec57982_3315_1_63 (ec57982_3315_1_186 q M Ix Iy) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_202 q M Ix Iy a ec57982_3315_1_63 ec57982_3315_1_7 (ec57982_3315_1_186 q M Ix Iy) (ec57982_3315_1_232 q M Ix Iy a)

private theorem ec57982_3315_1_237 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), @Eq Real (ec57982_3315_1_22 M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec57982_3315_1_0 M)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add ec57982_3315_1_140 ec57982_3315_1_139) Bool.false :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_206 q M Ix Iy a (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec57982_3315_1_0 M)) (ec57982_3315_1_22 M) ec57982_3315_1_140 ec57982_3315_1_139 (ec57982_3315_1_211 q M Ix Iy a (ec57982_3315_1_0 M) ec57982_3315_1_140 (ec57982_3315_1_224 q M Ix Iy a)) (ec57982_3315_1_203 q M Ix Iy a ec57982_3315_1_79 (ec57982_3315_1_22 M) (ec57982_3315_1_193 q M Ix Iy a) (ec57982_3315_1_223 q M Ix Iy a))

private theorem ec57982_3315_1_238 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add ec57982_3315_1_140 ec57982_3315_1_139) Bool.false :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_237 q M Ix Iy a (ec57982_3315_1_3 M).1

private theorem ec57982_3315_1_239 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), @Eq Real (ec57982_3315_1_83 q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec57982_3315_1_76 q)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add ec57982_3315_1_142 ec57982_3315_1_137) Bool.false :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_206 q M Ix Iy a (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec57982_3315_1_76 q)) (ec57982_3315_1_83 q) ec57982_3315_1_142 ec57982_3315_1_137 (ec57982_3315_1_211 q M Ix Iy a (ec57982_3315_1_76 q) ec57982_3315_1_142 (ec57982_3315_1_203 q M Ix Iy a ec57982_3315_1_84 (ec57982_3315_1_76 q) (ec57982_3315_1_197 q M Ix Iy a) (ec57982_3315_1_219 q M Ix Iy a))) (ec57982_3315_1_203 q M Ix Iy a ec57982_3315_1_75 (ec57982_3315_1_83 q) (ec57982_3315_1_192 q M Ix Iy a) (ec57982_3315_1_225 q M Ix Iy a))

private theorem ec57982_3315_1_240 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add ec57982_3315_1_142 ec57982_3315_1_137) Bool.false :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_239 q M Ix Iy a (ec57982_3315_1_78 q).1

private theorem ec57982_3315_1_241 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec57982_3315_1_87 (ec57982_3315_1_200 q M Ix Iy a) ec57982_3315_1_57 (ec57982_3315_1_184 q M Ix Iy) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_202 q M Ix Iy a ec57982_3315_1_57 ec57982_3315_1_11 (ec57982_3315_1_184 q M Ix Iy) (ec57982_3315_1_236 q M Ix Iy a)

private theorem ec57982_3315_1_242 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec57982_3315_1_87 (ec57982_3315_1_200 q M Ix Iy a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec57982_3315_1_11) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3315_1_87 ec57982_3315_1_57) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_201 q M Ix Iy a ec57982_3315_1_57 ec57982_3315_1_11 (ec57982_3315_1_184 q M Ix Iy) (ec57982_3315_1_236 q M Ix Iy a)

private theorem ec57982_3315_1_243 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec57982_3315_1_87 (ec57982_3315_1_200 q M Ix Iy a)) ec57982_3315_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3315_1_87 ec57982_3315_1_57) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_203 q M Ix Iy a ec57982_3315_1_57 ec57982_3315_1_11 (ec57982_3315_1_184 q M Ix Iy) (ec57982_3315_1_236 q M Ix Iy a)

private theorem ec57982_3315_1_244 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3315_1_205 q M Ix Iy a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec57982_3315_1_26 ec57982_3315_1_7) ec57982_3315_1_150 → @Eq Real ec57982_3315_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec57982_3315_1_26 ec57982_3315_1_7) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add ec57982_3315_1_123 ec57982_3315_1_150) Bool.false :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_209 q M Ix Iy a ec57982_3315_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec57982_3315_1_26 ec57982_3315_1_7) ec57982_3315_1_123 ec57982_3315_1_150 (ec57982_3315_1_242 q M Ix Iy a)

private theorem ec57982_3315_1_245 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec57982_3315_1_87 (ec57982_3315_1_200 q M Ix Iy a)) ec57982_3315_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3315_1_87 ec57982_3315_1_55) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_203 q M Ix Iy a ec57982_3315_1_55 ec57982_3315_1_10 (ec57982_3315_1_180 q M Ix Iy) (ec57982_3315_1_241 q M Ix Iy a)

private theorem ec57982_3315_1_246 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec57982_3315_1_87 (ec57982_3315_1_200 q M Ix Iy a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec57982_3315_1_10) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3315_1_87 ec57982_3315_1_55) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_201 q M Ix Iy a ec57982_3315_1_55 ec57982_3315_1_10 (ec57982_3315_1_180 q M Ix Iy) (ec57982_3315_1_241 q M Ix Iy a)

private theorem ec57982_3315_1_247 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec57982_3315_1_87 (ec57982_3315_1_200 q M Ix Iy a) ec57982_3315_1_55 (ec57982_3315_1_180 q M Ix Iy) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_202 q M Ix Iy a ec57982_3315_1_55 ec57982_3315_1_10 (ec57982_3315_1_180 q M Ix Iy) (ec57982_3315_1_241 q M Ix Iy a)

private theorem ec57982_3315_1_248 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec57982_3315_1_87 (ec57982_3315_1_200 q M Ix Iy a) ec57982_3315_1_53 (ec57982_3315_1_177 q M Ix Iy) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_202 q M Ix Iy a ec57982_3315_1_53 ec57982_3315_1_67 (ec57982_3315_1_177 q M Ix Iy) (ec57982_3315_1_247 q M Ix Iy a)

private theorem ec57982_3315_1_249 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec57982_3315_1_87 (ec57982_3315_1_200 q M Ix Iy a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec57982_3315_1_67) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3315_1_87 ec57982_3315_1_53) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_201 q M Ix Iy a ec57982_3315_1_53 ec57982_3315_1_67 (ec57982_3315_1_177 q M Ix Iy) (ec57982_3315_1_247 q M Ix Iy a)

private theorem ec57982_3315_1_250 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec57982_3315_1_87 (ec57982_3315_1_200 q M Ix Iy a)) ec57982_3315_1_67 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3315_1_87 ec57982_3315_1_53) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_203 q M Ix Iy a ec57982_3315_1_53 ec57982_3315_1_67 (ec57982_3315_1_177 q M Ix Iy) (ec57982_3315_1_247 q M Ix Iy a)

private theorem ec57982_3315_1_251 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3315_1_205 q M Ix Iy a) ec57982_3315_1_11 ec57982_3315_1_124 → @Eq Real ec57982_3315_1_67 ec57982_3315_1_11 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add ec57982_3315_1_120 ec57982_3315_1_124) Bool.false :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_209 q M Ix Iy a ec57982_3315_1_67 ec57982_3315_1_11 ec57982_3315_1_120 ec57982_3315_1_124 (ec57982_3315_1_249 q M Ix Iy a)

private theorem ec57982_3315_1_252 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec57982_3315_1_87 (ec57982_3315_1_200 q M Ix Iy a) ec57982_3315_1_47 (ec57982_3315_1_175 q M Ix Iy) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_202 q M Ix Iy a ec57982_3315_1_47 (ec57982_3315_1_54 Ix Iy) (ec57982_3315_1_175 q M Ix Iy) (ec57982_3315_1_248 q M Ix Iy a)

private theorem ec57982_3315_1_253 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec57982_3315_1_87 (ec57982_3315_1_200 q M Ix Iy a)) (ec57982_3315_1_54 Ix Iy) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3315_1_87 ec57982_3315_1_47) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_203 q M Ix Iy a ec57982_3315_1_47 (ec57982_3315_1_54 Ix Iy) (ec57982_3315_1_175 q M Ix Iy) (ec57982_3315_1_248 q M Ix Iy a)

private theorem ec57982_3315_1_254 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec57982_3315_1_87 (ec57982_3315_1_200 q M Ix Iy a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec57982_3315_1_54 Ix Iy)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3315_1_87 ec57982_3315_1_47) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_201 q M Ix Iy a ec57982_3315_1_47 (ec57982_3315_1_54 Ix Iy) (ec57982_3315_1_175 q M Ix Iy) (ec57982_3315_1_248 q M Ix Iy a)

private theorem ec57982_3315_1_255 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), @Eq Real (ec57982_3315_1_66 M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec57982_3315_1_0 M)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add ec57982_3315_1_143 ec57982_3315_1_131) Bool.false :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_206 q M Ix Iy a (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec57982_3315_1_0 M)) (ec57982_3315_1_66 M) ec57982_3315_1_143 ec57982_3315_1_131 (ec57982_3315_1_212 q M Ix Iy a (ec57982_3315_1_0 M) ec57982_3315_1_141 (nat_lit 2) (ec57982_3315_1_201 q M Ix Iy a ec57982_3315_1_82 (ec57982_3315_1_0 M) (ec57982_3315_1_196 q M Ix Iy a) (ec57982_3315_1_221 q M Ix Iy a))) (ec57982_3315_1_203 q M Ix Iy a ec57982_3315_1_69 (ec57982_3315_1_66 M) (ec57982_3315_1_189 q M Ix Iy a) (ec57982_3315_1_227 q M Ix Iy a))

private theorem ec57982_3315_1_256 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add ec57982_3315_1_143 ec57982_3315_1_131) Bool.false :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_255 q M Ix Iy a (ec57982_3315_1_48 M).2.1

private theorem ec57982_3315_1_257 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec57982_3315_1_87 (ec57982_3315_1_200 q M Ix Iy a) ec57982_3315_1_38 (ec57982_3315_1_169 q M Ix Iy) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_202 q M Ix Iy a ec57982_3315_1_38 (ec57982_3315_1_112 q) (ec57982_3315_1_169 q M Ix Iy) (ec57982_3315_1_252 q M Ix Iy a)

private theorem ec57982_3315_1_258 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec57982_3315_1_87 (ec57982_3315_1_200 q M Ix Iy a)) (ec57982_3315_1_112 q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3315_1_87 ec57982_3315_1_38) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_203 q M Ix Iy a ec57982_3315_1_38 (ec57982_3315_1_112 q) (ec57982_3315_1_169 q M Ix Iy) (ec57982_3315_1_252 q M Ix Iy a)

private theorem ec57982_3315_1_259 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec57982_3315_1_87 (ec57982_3315_1_200 q M Ix Iy a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec57982_3315_1_112 q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3315_1_87 ec57982_3315_1_38) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_201 q M Ix Iy a ec57982_3315_1_38 (ec57982_3315_1_112 q) (ec57982_3315_1_169 q M Ix Iy) (ec57982_3315_1_252 q M Ix Iy a)

private theorem ec57982_3315_1_260 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3315_1_205 q M Ix Iy a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_3315_1_6 q) ec57982_3315_1_10)) (Nat.add ec57982_3315_1_145 ec57982_3315_1_121) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_208 q M Ix Iy a (ec57982_3315_1_6 q) ec57982_3315_1_10 ec57982_3315_1_145 ec57982_3315_1_121 (ec57982_3315_1_201 q M Ix Iy a ec57982_3315_1_86 (ec57982_3315_1_6 q) (ec57982_3315_1_199 q M Ix Iy a) (ec57982_3315_1_204 q M Ix Iy a)) (ec57982_3315_1_246 q M Ix Iy a)

private theorem ec57982_3315_1_261 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) ec57982_3315_1_167 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add ec57982_3315_1_165 ec57982_3315_1_167) (Bool.or Bool.false Bool.false) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_210 q M Ix Iy a ec57982_3315_1_165 ec57982_3315_1_167 Bool.false Bool.false (ec57982_3315_1_256 q M Ix Iy a)

private theorem ec57982_3315_1_262 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec57982_3315_1_87 (ec57982_3315_1_200 q M Ix Iy a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec57982_3315_1_65 M)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3315_1_87 ec57982_3315_1_34) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_201 q M Ix Iy a ec57982_3315_1_34 (ec57982_3315_1_65 M) (ec57982_3315_1_155 q Ix Iy) (ec57982_3315_1_257 q M Ix Iy a)

private theorem ec57982_3315_1_263 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec57982_3315_1_87 (ec57982_3315_1_200 q M Ix Iy a) ec57982_3315_1_34 (ec57982_3315_1_155 q Ix Iy) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_202 q M Ix Iy a ec57982_3315_1_34 (ec57982_3315_1_65 M) (ec57982_3315_1_155 q Ix Iy) (ec57982_3315_1_257 q M Ix Iy a)

private theorem ec57982_3315_1_264 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec57982_3315_1_87 (ec57982_3315_1_200 q M Ix Iy a)) (ec57982_3315_1_65 M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3315_1_87 ec57982_3315_1_34) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_203 q M Ix Iy a ec57982_3315_1_34 (ec57982_3315_1_65 M) (ec57982_3315_1_155 q Ix Iy) (ec57982_3315_1_257 q M Ix Iy a)

private theorem ec57982_3315_1_265 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3315_1_205 q M Ix Iy a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec57982_3315_1_54 Ix Iy)) ec57982_3315_1_117 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3315_1_205 q M Ix Iy a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_3315_1_112 q) (ec57982_3315_1_54 Ix Iy))) (Nat.add ec57982_3315_1_115 ec57982_3315_1_117) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_208 q M Ix Iy a (ec57982_3315_1_112 q) (ec57982_3315_1_54 Ix Iy) ec57982_3315_1_115 ec57982_3315_1_117 (ec57982_3315_1_259 q M Ix Iy a)

private theorem ec57982_3315_1_266 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3315_1_205 q M Ix Iy a) (ec57982_3315_1_77 q) ec57982_3315_1_103 → @Eq Real (ec57982_3315_1_77 q) (ec57982_3315_1_9 q ec57982_3315_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add ec57982_3315_1_164 ec57982_3315_1_103) Bool.false :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_206 q M Ix Iy a (ec57982_3315_1_9 q ec57982_3315_1_10) (ec57982_3315_1_77 q) ec57982_3315_1_164 ec57982_3315_1_103 (ec57982_3315_1_260 q M Ix Iy a)

private theorem ec57982_3315_1_267 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec57982_3315_1_87 (ec57982_3315_1_200 q M Ix Iy a)) (ec57982_3315_1_77 q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3315_1_87 ec57982_3315_1_13) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_203 q M Ix Iy a ec57982_3315_1_13 (ec57982_3315_1_77 q) (ec57982_3315_1_147 q Ix Iy) (ec57982_3315_1_263 q M Ix Iy a)

private theorem ec57982_3315_1_268 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec57982_3315_1_87 (ec57982_3315_1_200 q M Ix Iy a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec57982_3315_1_77 q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3315_1_87 ec57982_3315_1_13) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_201 q M Ix Iy a ec57982_3315_1_13 (ec57982_3315_1_77 q) (ec57982_3315_1_147 q Ix Iy) (ec57982_3315_1_263 q M Ix Iy a)

private theorem ec57982_3315_1_269 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec57982_3315_1_87 (ec57982_3315_1_200 q M Ix Iy a) ec57982_3315_1_13 (ec57982_3315_1_147 q Ix Iy) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_202 q M Ix Iy a ec57982_3315_1_13 (ec57982_3315_1_77 q) (ec57982_3315_1_147 q Ix Iy) (ec57982_3315_1_263 q M Ix Iy a)

private theorem ec57982_3315_1_270 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3315_1_205 q M Ix Iy a) (ec57982_3315_1_54 Ix Iy) ec57982_3315_1_118 → @LE.le Real Real.instLE (ec57982_3315_1_65 M) (ec57982_3315_1_54 Ix Iy) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add ec57982_3315_1_113 ec57982_3315_1_118) Bool.false :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_207 q M Ix Iy a (ec57982_3315_1_65 M) (ec57982_3315_1_54 Ix Iy) ec57982_3315_1_113 ec57982_3315_1_118 (ec57982_3315_1_262 q M Ix Iy a)

private theorem ec57982_3315_1_271 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3315_1_205 q M Ix Iy a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_3315_1_66 M) (ec57982_3315_1_50 Iy a))) (Nat.add ec57982_3315_1_132 ec57982_3315_1_135) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_229 q M Ix Iy a (ec57982_3315_1_201 q M Ix Iy a ec57982_3315_1_70 (ec57982_3315_1_50 Iy a) (ec57982_3315_1_190 q M Ix Iy a) (ec57982_3315_1_226 q M Ix Iy a))

private theorem ec57982_3315_1_272 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec57982_3315_1_87 (ec57982_3315_1_200 q M Ix Iy a) ec57982_3315_1_5 ec57982_3315_1_35 :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_202 q M Ix Iy a ec57982_3315_1_5 (ec57982_3315_1_133 q Ix Iy) ec57982_3315_1_35 (ec57982_3315_1_269 q M Ix Iy a)

private theorem ec57982_3315_1_273 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec57982_3315_1_87 (ec57982_3315_1_200 q M Ix Iy a)) (ec57982_3315_1_133 q Ix Iy) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3315_1_87 ec57982_3315_1_5) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_203 q M Ix Iy a ec57982_3315_1_5 (ec57982_3315_1_133 q Ix Iy) ec57982_3315_1_35 (ec57982_3315_1_269 q M Ix Iy a)

private theorem ec57982_3315_1_274 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec57982_3315_1_87 (ec57982_3315_1_200 q M Ix Iy a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec57982_3315_1_133 q Ix Iy)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3315_1_87 ec57982_3315_1_5) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_201 q M Ix Iy a ec57982_3315_1_5 (ec57982_3315_1_133 q Ix Iy) ec57982_3315_1_35 (ec57982_3315_1_269 q M Ix Iy a)

private theorem ec57982_3315_1_275 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3315_1_205 q M Ix Iy a) (ec57982_3315_1_0 M) ec57982_3315_1_140 → @LE.le Real Real.instLE (ec57982_3315_1_77 q) (ec57982_3315_1_0 M) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add ec57982_3315_1_102 ec57982_3315_1_140) Bool.false :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_207 q M Ix Iy a (ec57982_3315_1_77 q) (ec57982_3315_1_0 M) ec57982_3315_1_102 ec57982_3315_1_140 (ec57982_3315_1_268 q M Ix Iy a)

private theorem ec57982_3315_1_276 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec57982_3315_1_87 (ec57982_3315_1_200 q M Ix Iy a)) ec57982_3315_1_8 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3315_1_87 (nat_lit 1)) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_203 q M Ix Iy a (nat_lit 1) ec57982_3315_1_8 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 84)) (ec57982_3315_1_272 q M Ix Iy a)

private theorem ec57982_3315_1_277 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec57982_3315_1_87 (ec57982_3315_1_200 q M Ix Iy a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec57982_3315_1_8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3315_1_87 (nat_lit 1)) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_201 q M Ix Iy a (nat_lit 1) ec57982_3315_1_8 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 84)) (ec57982_3315_1_272 q M Ix Iy a)

private theorem ec57982_3315_1_278 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3315_1_205 q M Ix Iy a) (ec57982_3315_1_50 Iy a) ec57982_3315_1_134 → @LE.le Real Real.instLE (ec57982_3315_1_133 q Ix Iy) (ec57982_3315_1_50 Iy a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add ec57982_3315_1_99 ec57982_3315_1_134) Bool.false :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_207 q M Ix Iy a (ec57982_3315_1_133 q Ix Iy) (ec57982_3315_1_50 Iy a) ec57982_3315_1_99 ec57982_3315_1_134 (ec57982_3315_1_274 q M Ix Iy a)

private theorem ec57982_3315_1_279 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3315_1_205 q M Ix Iy a) (ec57982_3315_1_88 M Iy a) ec57982_3315_1_128 → @Eq Real (ec57982_3315_1_88 M Iy a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_3315_1_66 M) (ec57982_3315_1_50 Iy a)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add ec57982_3315_1_161 ec57982_3315_1_128) Bool.false :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_206 q M Ix Iy a (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_3315_1_66 M) (ec57982_3315_1_50 Iy a)) (ec57982_3315_1_88 M Iy a) ec57982_3315_1_161 ec57982_3315_1_128 (ec57982_3315_1_271 q M Ix Iy a)

private theorem ec57982_3315_1_280 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3315_1_205 q M Ix Iy a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec57982_3315_1_8)) (Nat.mul (nat_lit 3) ec57982_3315_1_94) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_212 q M Ix Iy a ec57982_3315_1_8 ec57982_3315_1_94 (nat_lit 3) (ec57982_3315_1_277 q M Ix Iy a)

private theorem ec57982_3315_1_281 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3315_1_205 q M Ix Iy a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec57982_3315_1_8) (Nat.mul (nat_lit 2) ec57982_3315_1_93) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec57982_3315_1_205 q M Ix Iy a) ec57982_3315_1_8 ec57982_3315_1_93 (nat_lit 2) (ec57982_3315_1_276 q M Ix Iy a)

private theorem ec57982_3315_1_282 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3315_1_205 q M Ix Iy a) ec57982_3315_1_7 ec57982_3315_1_126 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3315_1_205 q M Ix Iy a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec57982_3315_1_26 ec57982_3315_1_7) (Nat.add ec57982_3315_1_97 ec57982_3315_1_126) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_213 q M Ix Iy a ec57982_3315_1_26 ec57982_3315_1_7 ec57982_3315_1_97 ec57982_3315_1_126 (ec57982_3315_1_281 q M Ix Iy a)

private theorem ec57982_3315_1_283 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3315_1_205 q M Ix Iy a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec57982_3315_1_7) ec57982_3315_1_127 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3315_1_205 q M Ix Iy a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec57982_3315_1_25 ec57982_3315_1_7)) (Nat.add ec57982_3315_1_98 ec57982_3315_1_127) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_208 q M Ix Iy a ec57982_3315_1_25 ec57982_3315_1_7 ec57982_3315_1_98 ec57982_3315_1_127 (ec57982_3315_1_280 q M Ix Iy a)

private theorem ec57982_3315_1_284 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3315_1_205 q M Ix Iy a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_3315_1_6 q) ec57982_3315_1_8) (Nat.add ec57982_3315_1_146 ec57982_3315_1_93) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_213 q M Ix Iy a (ec57982_3315_1_6 q) ec57982_3315_1_8 ec57982_3315_1_146 ec57982_3315_1_93 (ec57982_3315_1_203 q M Ix Iy a ec57982_3315_1_86 (ec57982_3315_1_6 q) (ec57982_3315_1_199 q M Ix Iy a) (ec57982_3315_1_204 q M Ix Iy a)) (ec57982_3315_1_276 q M Ix Iy a)

private theorem ec57982_3315_1_285 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), @LE.le Real Real.instLE (ec57982_3315_1_77 q) (ec57982_3315_1_0 M) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add ec57982_3315_1_102 ec57982_3315_1_140) Bool.false :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_275 q M Ix Iy a (ec57982_3315_1_224 q M Ix Iy a)

private theorem ec57982_3315_1_286 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), @Eq Real (ec57982_3315_1_65 M) (ec57982_3315_1_22 M) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add ec57982_3315_1_138 ec57982_3315_1_111) Bool.false :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_206 q M Ix Iy a (ec57982_3315_1_22 M) (ec57982_3315_1_65 M) ec57982_3315_1_138 ec57982_3315_1_111 (ec57982_3315_1_201 q M Ix Iy a ec57982_3315_1_79 (ec57982_3315_1_22 M) (ec57982_3315_1_193 q M Ix Iy a) (ec57982_3315_1_223 q M Ix Iy a)) (ec57982_3315_1_264 q M Ix Iy a)

private theorem ec57982_3315_1_287 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add ec57982_3315_1_138 ec57982_3315_1_111) Bool.false :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_286 q M Ix Iy a (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec57982_3315_1_56 M) (ec57982_3315_1_12 M) (ec57982_3315_1_95 M))

private theorem ec57982_3315_1_288 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), @Eq Real (ec57982_3315_1_112 q) (ec57982_3315_1_83 q) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add ec57982_3315_1_136 ec57982_3315_1_116) Bool.false :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_206 q M Ix Iy a (ec57982_3315_1_83 q) (ec57982_3315_1_112 q) ec57982_3315_1_136 ec57982_3315_1_116 (ec57982_3315_1_201 q M Ix Iy a ec57982_3315_1_75 (ec57982_3315_1_83 q) (ec57982_3315_1_192 q M Ix Iy a) (ec57982_3315_1_225 q M Ix Iy a)) (ec57982_3315_1_258 q M Ix Iy a)

private theorem ec57982_3315_1_289 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add ec57982_3315_1_136 ec57982_3315_1_116) Bool.false :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_288 q M Ix Iy a (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec57982_3315_1_101 q) (ec57982_3315_1_80 q) (ec57982_3315_1_160 q))

private theorem ec57982_3315_1_290 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) q → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) q) M → ∀ (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add ec57982_3315_1_102 ec57982_3315_1_140) Bool.false :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (hq : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) q) (hM : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) q) M) (a : Real) ↦ ec57982_3315_1_285 q M Ix Iy a (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec57982_3315_1_73 q) M hM (ec57982_3315_1_216 q hq))

private theorem ec57982_3315_1_291 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) ec57982_3315_1_166 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add ec57982_3315_1_157 ec57982_3315_1_166) (Bool.or Bool.false Bool.false) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_210 q M Ix Iy a ec57982_3315_1_157 ec57982_3315_1_166 Bool.false Bool.false (ec57982_3315_1_289 q M Ix Iy a)

private theorem ec57982_3315_1_292 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), @LT.lt Real Real.instLT (ec57982_3315_1_88 M Iy a) ec57982_3315_1_67 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add ec57982_3315_1_129 ec57982_3315_1_119) Bool.true :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_233 q M Ix Iy a (ec57982_3315_1_250 q M Ix Iy a)

private theorem ec57982_3315_1_293 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), @Eq Real (ec57982_3315_1_76 q) (ec57982_3315_1_9 q ec57982_3315_1_8) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add ec57982_3315_1_144 ec57982_3315_1_158) Bool.false :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_209 q M Ix Iy a (ec57982_3315_1_76 q) (ec57982_3315_1_9 q ec57982_3315_1_8) ec57982_3315_1_144 ec57982_3315_1_158 (ec57982_3315_1_201 q M Ix Iy a ec57982_3315_1_84 (ec57982_3315_1_76 q) (ec57982_3315_1_197 q M Ix Iy a) (ec57982_3315_1_219 q M Ix Iy a)) (ec57982_3315_1_284 q M Ix Iy a)

private theorem ec57982_3315_1_294 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) q → ∀ (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add ec57982_3315_1_144 ec57982_3315_1_158) Bool.false :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (hq : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) q) (a : Real) ↦ ec57982_3315_1_293 q M Ix Iy a ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec57982_3315_1_74 q) q Bool.false (nat_lit 2) (nat_lit 1) (ec57982_3315_1_72 q) ((by decide +kernel))).1 (ec57982_3315_1_45 q hq))

private theorem ec57982_3315_1_295 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) q → ∀ (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) ec57982_3315_1_172 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add ec57982_3315_1_173 ec57982_3315_1_172) (Bool.or Bool.false Bool.false) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (hq : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) q) (a : Real) ↦ ec57982_3315_1_210 q M Ix Iy a ec57982_3315_1_173 ec57982_3315_1_172 Bool.false Bool.false (ec57982_3315_1_294 q M Ix Iy hq a)

private theorem ec57982_3315_1_296 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), @Eq Real ec57982_3315_1_67 ec57982_3315_1_11 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add ec57982_3315_1_120 ec57982_3315_1_124) Bool.false :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_251 q M Ix Iy a (ec57982_3315_1_243 q M Ix Iy a)

private theorem ec57982_3315_1_297 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add ec57982_3315_1_120 ec57982_3315_1_124) Bool.false :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_296 q M Ix Iy a (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec57982_3315_1_61 Bool.false (nat_lit 500) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 500)))

private theorem ec57982_3315_1_298 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), @LE.le Real Real.instLE (ec57982_3315_1_133 q Ix Iy) (ec57982_3315_1_50 Iy a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add ec57982_3315_1_99 ec57982_3315_1_134) Bool.false :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_278 q M Ix Iy a (ec57982_3315_1_203 q M Ix Iy a ec57982_3315_1_70 (ec57982_3315_1_50 Iy a) (ec57982_3315_1_190 q M Ix Iy a) (ec57982_3315_1_226 q M Ix Iy a))

private theorem ec57982_3315_1_299 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) ec57982_3315_1_170 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add ec57982_3315_1_153 ec57982_3315_1_170) (Bool.or Bool.false Bool.false) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_210 q M Ix Iy a ec57982_3315_1_153 ec57982_3315_1_170 Bool.false Bool.false (ec57982_3315_1_297 q M Ix Iy a)

private theorem ec57982_3315_1_300 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add ec57982_3315_1_165 ec57982_3315_1_167) (Bool.or Bool.false Bool.false) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_261 q M Ix Iy a (ec57982_3315_1_240 q M Ix Iy a)

private theorem ec57982_3315_1_301 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), @Eq Real (ec57982_3315_1_88 M Iy a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_3315_1_66 M) (ec57982_3315_1_50 Iy a)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add ec57982_3315_1_161 ec57982_3315_1_128) Bool.false :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_279 q M Ix Iy a (ec57982_3315_1_231 q M Ix Iy a)

private theorem ec57982_3315_1_302 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) ec57982_3315_1_181 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add ec57982_3315_1_183 ec57982_3315_1_181) (Bool.or Bool.false Bool.false) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_210 q M Ix Iy a ec57982_3315_1_183 ec57982_3315_1_181 Bool.false Bool.false (ec57982_3315_1_300 q M Ix Iy a)

private theorem ec57982_3315_1_305 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3315_1_205 q M Ix Iy a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_3315_1_112 q) (ec57982_3315_1_54 Ix Iy))) (Nat.add ec57982_3315_1_115 ec57982_3315_1_117) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_265 q M Ix Iy a (ec57982_3315_1_254 q M Ix Iy a)

private theorem ec57982_3315_1_306 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3315_1_205 q M Ix Iy a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec57982_3315_1_26 ec57982_3315_1_7) (Nat.add ec57982_3315_1_97 ec57982_3315_1_126) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_282 q M Ix Iy a (ec57982_3315_1_234 q M Ix Iy a)

private theorem ec57982_3315_1_307 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3315_1_205 q M Ix Iy a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec57982_3315_1_25 ec57982_3315_1_7)) (Nat.add ec57982_3315_1_98 ec57982_3315_1_127) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_283 q M Ix Iy a (ec57982_3315_1_235 q M Ix Iy a)

private theorem ec57982_3315_1_308 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), @LE.le Real Real.instLE (ec57982_3315_1_65 M) (ec57982_3315_1_54 Ix Iy) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add ec57982_3315_1_113 ec57982_3315_1_118) Bool.false :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_270 q M Ix Iy a (ec57982_3315_1_253 q M Ix Iy a)

private theorem ec57982_3315_1_309 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3315_1_205 q M Ix Iy a) ec57982_3315_1_10 ec57982_3315_1_122 → @Eq Real ec57982_3315_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec57982_3315_1_25 ec57982_3315_1_7) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add ec57982_3315_1_151 ec57982_3315_1_122) Bool.false :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_206 q M Ix Iy a (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec57982_3315_1_25 ec57982_3315_1_7) ec57982_3315_1_10 ec57982_3315_1_151 ec57982_3315_1_122 (ec57982_3315_1_307 q M Ix Iy a)

private theorem ec57982_3315_1_310 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3315_1_205 q M Ix Iy a) (ec57982_3315_1_133 q Ix Iy) ec57982_3315_1_96 → @Eq Real (ec57982_3315_1_133 q Ix Iy) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_3315_1_112 q) (ec57982_3315_1_54 Ix Iy)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add ec57982_3315_1_149 ec57982_3315_1_96) Bool.false :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_206 q M Ix Iy a (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_3315_1_112 q) (ec57982_3315_1_54 Ix Iy)) (ec57982_3315_1_133 q Ix Iy) ec57982_3315_1_149 ec57982_3315_1_96 (ec57982_3315_1_305 q M Ix Iy a)

private theorem ec57982_3315_1_312 :
    ∀ (q M : Real) (Ix Iy Iw : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector), OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple q M Ix Iy Iw → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) q → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) q) M → ∀ (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add ec57982_3315_1_113 ec57982_3315_1_118) Bool.false :=
  fun (q M : Real) (Ix Iy Iw : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (t : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple q M Ix Iy Iw) (hq : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) q) (hM : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) q) M) (a : Real) ↦ ec57982_3315_1_308 q M Ix Iy a (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec57982_3315_1_56 M) (ec57982_3315_1_46 Ix Iy) (ec57982_3315_1_32 q M Ix Iy Iw t) (ec57982_3315_1_218 q M hq hM))

private theorem ec57982_3315_1_313 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), @Eq Real (ec57982_3315_1_77 q) (ec57982_3315_1_9 q ec57982_3315_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add ec57982_3315_1_164 ec57982_3315_1_103) Bool.false :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_266 q M Ix Iy a (ec57982_3315_1_267 q M Ix Iy a)

private theorem ec57982_3315_1_314 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) q → ∀ (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add ec57982_3315_1_164 ec57982_3315_1_103) Bool.false :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (hq : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) q) (a : Real) ↦ ec57982_3315_1_313 q M Ix Iy a ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec57982_3315_1_73 q) q Bool.false (nat_lit 1000) (nat_lit 1) (ec57982_3315_1_71 q) ((by decide +kernel))).1 (ec57982_3315_1_45 q hq))

private theorem ec57982_3315_1_315 :
    ∀ (q M : Real) (Ix Iy Iw : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector), OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple q M Ix Iy Iw → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) q → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) q) M → ∀ (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) ec57982_3315_1_156 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add ec57982_3315_1_148 ec57982_3315_1_156) (Bool.or Bool.false Bool.false) :=
  fun (q M : Real) (Ix Iy Iw : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (t : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple q M Ix Iy Iw) (hq : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) q) (hM : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) q) M) (a : Real) ↦ ec57982_3315_1_210 q M Ix Iy a ec57982_3315_1_148 ec57982_3315_1_156 Bool.false Bool.false (ec57982_3315_1_312 q M Ix Iy Iw t hq hM a)

private theorem ec57982_3315_1_316 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add ec57982_3315_1_157 ec57982_3315_1_166) (Bool.or Bool.false Bool.false) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_291 q M Ix Iy a (ec57982_3315_1_238 q M Ix Iy a)

private theorem ec57982_3315_1_317 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), @Eq Real ec57982_3315_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec57982_3315_1_26 ec57982_3315_1_7) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add ec57982_3315_1_123 ec57982_3315_1_150) Bool.false :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_244 q M Ix Iy a (ec57982_3315_1_306 q M Ix Iy a)

private theorem ec57982_3315_1_318 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add ec57982_3315_1_123 ec57982_3315_1_150) Bool.false :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_317 q M Ix Iy a (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 500) (nat_lit 2) (nat_lit 2) (nat_lit 125) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec57982_3315_1_319 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), @Eq Real ec57982_3315_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec57982_3315_1_25 ec57982_3315_1_7) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add ec57982_3315_1_151 ec57982_3315_1_122) Bool.false :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_309 q M Ix Iy a (ec57982_3315_1_245 q M Ix Iy a)

private theorem ec57982_3315_1_320 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) ec57982_3315_1_159 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add ec57982_3315_1_171 ec57982_3315_1_159) (Bool.or Bool.false Bool.false) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_210 q M Ix Iy a ec57982_3315_1_171 ec57982_3315_1_159 Bool.false Bool.false (ec57982_3315_1_318 q M Ix Iy a)

private theorem ec57982_3315_1_321 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add ec57982_3315_1_151 ec57982_3315_1_122) Bool.false :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_319 q M Ix Iy a (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 1000) (nat_lit 3) (nat_lit 2) (nat_lit 125) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec57982_3315_1_322 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), @Eq Real (ec57982_3315_1_133 q Ix Iy) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_3315_1_112 q) (ec57982_3315_1_54 Ix Iy)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add ec57982_3315_1_149 ec57982_3315_1_96) Bool.false :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_310 q M Ix Iy a (ec57982_3315_1_273 q M Ix Iy a)

private theorem ec57982_3315_1_323 :
    ∀ (q M : Real) (Ix Iy Iw : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector), OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple q M Ix Iy Iw → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) q → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) q) M → ∀ (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add ec57982_3315_1_149 ec57982_3315_1_96) Bool.false :=
  fun (q M : Real) (Ix Iy Iw : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (t : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple q M Ix Iy Iw) (hq : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) q) (hM : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) q) M) (a : Real) ↦ ec57982_3315_1_322 q M Ix Iy a ((ec57982_3315_1_125 q Ix Iy).2.2.2.2.2.2.2.2.2.2.1 (ec57982_3315_1_220 q M Ix Iy Iw t hq hM))

private theorem ec57982_3315_1_324 :
    ∀ (q M : Real) (Ix Iy Iw : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector), OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple q M Ix Iy Iw → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) q → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) q) M → ∀ (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add ec57982_3315_1_148 ec57982_3315_1_156) (Bool.or Bool.false Bool.false) :=
  fun (q M : Real) (Ix Iy Iw : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (t : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple q M Ix Iy Iw) (hq : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) q) (hM : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) q) M) (a : Real) ↦ ec57982_3315_1_315 q M Ix Iy Iw t hq hM a (ec57982_3315_1_287 q M Ix Iy a)

private theorem ec57982_3315_1_325 :
    ∀ (q M : Real) (Ix Iy Iw : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector), OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple q M Ix Iy Iw → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) q → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) q) M → ∀ (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) ec57982_3315_1_179 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add ec57982_3315_1_176 ec57982_3315_1_179) (Bool.or Bool.false Bool.false) :=
  fun (q M : Real) (Ix Iy Iw : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (t : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple q M Ix Iy Iw) (hq : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) q) (hM : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) q) M) (a : Real) ↦ ec57982_3315_1_210 q M Ix Iy a ec57982_3315_1_176 ec57982_3315_1_179 Bool.false Bool.false (ec57982_3315_1_324 q M Ix Iy Iw t hq hM a)

private theorem ec57982_3315_1_326 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) q → ∀ (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add ec57982_3315_1_173 ec57982_3315_1_172) (Bool.or Bool.false Bool.false) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (hq : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) q) (a : Real) ↦ ec57982_3315_1_295 q M Ix Iy hq a (ec57982_3315_1_314 q M Ix Iy hq a)

private theorem ec57982_3315_1_327 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) q → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) q) M → ∀ (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add ec57982_3315_1_171 ec57982_3315_1_159) (Bool.or Bool.false Bool.false) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (hq : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) q) (hM : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) q) M) (a : Real) ↦ ec57982_3315_1_320 q M Ix Iy a (ec57982_3315_1_290 q M Ix Iy hq hM a)

private theorem ec57982_3315_1_328 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) q → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) q) M → ∀ (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) ec57982_3315_1_188 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add ec57982_3315_1_182 ec57982_3315_1_188) (Bool.or Bool.false Bool.false) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (hq : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) q) (hM : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) q) M) (a : Real) ↦ ec57982_3315_1_210 q M Ix Iy a ec57982_3315_1_182 ec57982_3315_1_188 Bool.false Bool.false (ec57982_3315_1_327 q M Ix Iy hq hM a)

private theorem ec57982_3315_1_329 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add ec57982_3315_1_153 ec57982_3315_1_170) (Bool.or Bool.false Bool.false) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_299 q M Ix Iy a (ec57982_3315_1_321 q M Ix Iy a)

private theorem ec57982_3315_1_332 :
    ∀ (q M : Real) (Ix Iy Iw : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector), OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple q M Ix Iy Iw → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) q → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) q) M → ∀ (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add ec57982_3315_1_176 ec57982_3315_1_179) (Bool.or Bool.false Bool.false) :=
  fun (q M : Real) (Ix Iy Iw : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (t : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple q M Ix Iy Iw) (hq : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) q) (hM : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) q) M) (a : Real) ↦ ec57982_3315_1_325 q M Ix Iy Iw t hq hM a (ec57982_3315_1_316 q M Ix Iy a)

private theorem ec57982_3315_1_333 :
    ∀ (q M : Real) (Ix Iy Iw : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector), OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple q M Ix Iy Iw → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) q → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) q) M → ∀ (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) ec57982_3315_1_194 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add ec57982_3315_1_191 ec57982_3315_1_194) (Bool.or Bool.false Bool.false) :=
  fun (q M : Real) (Ix Iy Iw : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (t : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple q M Ix Iy Iw) (hq : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) q) (hM : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) q) M) (a : Real) ↦ ec57982_3315_1_210 q M Ix Iy a ec57982_3315_1_191 ec57982_3315_1_194 Bool.false Bool.false (ec57982_3315_1_332 q M Ix Iy Iw t hq hM a)

private theorem ec57982_3315_1_334 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add ec57982_3315_1_183 ec57982_3315_1_181) (Bool.or Bool.false Bool.false) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_302 q M Ix Iy a (ec57982_3315_1_329 q M Ix Iy a)

private theorem ec57982_3315_1_335 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) q → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) q) M → ∀ (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add ec57982_3315_1_182 ec57982_3315_1_188) (Bool.or Bool.false Bool.false) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (hq : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) q) (hM : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) q) M) (a : Real) ↦ ec57982_3315_1_328 q M Ix Iy hq hM a (ec57982_3315_1_326 q M Ix Iy hq a)

private theorem ec57982_3315_1_336 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) q → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) q) M → ∀ (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) ec57982_3315_1_195 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add ec57982_3315_1_198 ec57982_3315_1_195) (Bool.or Bool.false Bool.true) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (hq : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) q) (hM : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) q) M) (a : Real) ↦ ec57982_3315_1_210 q M Ix Iy a ec57982_3315_1_198 ec57982_3315_1_195 Bool.false Bool.true (ec57982_3315_1_335 q M Ix Iy hq hM a)

private theorem ec57982_3315_1_337 :
    ∀ (q M : Real) (Ix Iy Iw : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector), OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple q M Ix Iy Iw → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) q → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) q) M → ∀ (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add ec57982_3315_1_191 ec57982_3315_1_194) (Bool.or Bool.false Bool.false) :=
  fun (q M : Real) (Ix Iy Iw : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (t : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple q M Ix Iy Iw) (hq : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) q) (hM : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) q) M) (a : Real) ↦ ec57982_3315_1_333 q M Ix Iy Iw t hq hM a (ec57982_3315_1_334 q M Ix Iy a)

private theorem ec57982_3315_1_338 :
    ∀ (q M : Real) (Ix Iy Iw : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector), OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple q M Ix Iy Iw → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) q → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) q) M → ∀ (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) ec57982_3315_1_215 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add ec57982_3315_1_214 ec57982_3315_1_215) (Bool.or Bool.false Bool.true) :=
  fun (q M : Real) (Ix Iy Iw : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (t : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple q M Ix Iy Iw) (hq : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) q) (hM : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) q) M) (a : Real) ↦ ec57982_3315_1_210 q M Ix Iy a ec57982_3315_1_214 ec57982_3315_1_215 Bool.false Bool.true (ec57982_3315_1_337 q M Ix Iy Iw t hq hM a)

private theorem ec57982_3315_1_340 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3315_1_58 M) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3315_1_44 Iy a) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3315_1_58 M) (ec57982_3315_1_44 Iy a))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3315_1_58 M) → @LT.lt Real Real.instLT (ec57982_3315_1_44 Iy a) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3315_1_58 M) (ec57982_3315_1_44 Iy a)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec57982_3315_1_58 M) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3315_1_44 Iy a) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3315_1_58 M) (ec57982_3315_1_44 Iy a)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec57982_3315_1_58 M) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec57982_3315_1_44 Iy a) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3315_1_58 M) (ec57982_3315_1_44 Iy a))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3315_1_58 M) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3315_1_44 Iy a) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3315_1_58 M) (ec57982_3315_1_44 Iy a))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3315_1_58 M) → @LE.le Real Real.instLE (ec57982_3315_1_44 Iy a) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3315_1_58 M) (ec57982_3315_1_44 Iy a)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57982_3315_1_58 M) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3315_1_44 Iy a) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3315_1_58 M) (ec57982_3315_1_44 Iy a)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57982_3315_1_58 M) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec57982_3315_1_44 Iy a) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3315_1_58 M) (ec57982_3315_1_44 Iy a))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3315_1_58 M) → @LE.le Real Real.instLE (ec57982_3315_1_58 M) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3315_1_58 M) (ec57982_3315_1_44 Iy a)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3315_1_44 Iy a) → @LE.le Real Real.instLE (ec57982_3315_1_44 Iy a) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3315_1_58 M) (ec57982_3315_1_44 Iy a)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3315_1_58 M) (ec57982_3315_1_44 Iy a)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3315_1_58 M) (ec57982_3315_1_44 Iy a))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3315_1_58 M)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3315_1_44 Iy a)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3315_1_58 M) (ec57982_3315_1_44 Iy a)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3315_1_58 M) (ec57982_3315_1_44 Iy a))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3315_1_58 M)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3315_1_44 Iy a)))))))))))))) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_81 M Iy a

private theorem ec57982_3315_1_343 :
    ∀ (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3315_1_205 q M Ix Iy a) (Nat.add k l) (Bool.or s t) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_210 q M Ix Iy a

private theorem ec57982_3315_1_344 :
    ∀ (q M : Real) (Ix Iy Iw : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector), OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple q M Ix Iy Iw → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) q → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) q) M → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3315_1_100 q) (ec57982_3315_1_46 Ix Iy)) :=
  fun (q M : Real) (Ix Iy Iw : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (t : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple q M Ix Iy Iw) (hq : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) q) (hM : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) q) M) ↦ ec57982_3315_1_220 q M Ix Iy Iw t hq hM

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem gap (t : ClockTriple q M Ix Iy Iw)
    (hq : 1 ≤ q) (hM : 1000 * q ≤ M)
    {a : ℝ} (ha : a ∈ Set.Icc Iw.lo Iw.hi) :
    500 ≤ M ^ 2 * (Iy.lo - a) := by
  have mp : 0 < M := by linarith
  have gp : 0 < Iy.lo - Ix.hi := lt_of_lt_of_le (by positivity) t.mg
  have h : (1 / (2 * q)) * (Iy.lo - Ix.hi) ≤ Iy.lo - a := by
    linarith [(div_le_iff₀ gp).mp (t.fw a ha).2]
  exact (@Classical.byContradiction (@LE.le Real Real.instLE ec57982_3315_1_61 (ec57982_3315_1_85 M Iy a)) fun (h_1 : Not (@LE.le Real Real.instLE ec57982_3315_1_61 (ec57982_3315_1_85 M Iy a))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 84) ec57982_3315_1_87 (ec57982_3315_1_200 q M Ix Iy a) (Nat.add ec57982_3315_1_214 ec57982_3315_1_215) (ec57982_3315_1_338 q M Ix Iy Iw t hq hM a (ec57982_3315_1_336 q M Ix Iy hq hM a (ec57982_3315_1_343 q M Ix Iy a ec57982_3315_1_178 ec57982_3315_1_185 Bool.false Bool.true (ec57982_3315_1_343 q M Ix Iy a ec57982_3315_1_152 ec57982_3315_1_168 Bool.false Bool.false (ec57982_3315_1_298 q M Ix Iy a (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec57982_3315_1_342 q Ix Iy) (ec57982_3315_1_339 Iy a) h (ec57982_3315_1_344 q M Ix Iy Iw t hq hM))) (ec57982_3315_1_323 q M Ix Iy Iw t hq hM a)) (ec57982_3315_1_343 q M Ix Iy a ec57982_3315_1_154 ec57982_3315_1_174 Bool.true Bool.false (ec57982_3315_1_292 q M Ix Iy a (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec57982_3315_1_341 M Iy a) ec57982_3315_1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe ec57982_3315_1_61 (ec57982_3315_1_341 M Iy a) h_1) ((ec57982_3315_1_340 M Iy a).1 ((ec57982_3315_1_48 M).1 (ec57982_3315_1_217 q M hq hM)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_3315_1_342 q Ix Iy) (ec57982_3315_1_339 Iy a) (ec57982_3315_1_344 q M Ix Iy Iw t hq hM) h)))) (ec57982_3315_1_301 q M Ix Iy a ((ec57982_3315_1_340 M Iy a).2.2.2.2.2.2.2.2.2.2.1 ((ec57982_3315_1_340 M Iy a).1 ((ec57982_3315_1_48 M).1 (ec57982_3315_1_217 q M hq hM)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_3315_1_342 q Ix Iy) (ec57982_3315_1_339 Iy a) (ec57982_3315_1_344 q M Ix Iy Iw t hq hM) h)))))))) ((by decide +kernel)))

private theorem ec57982_3632_1_10 :
    ∀ (sy : Bool) (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn sy y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.true Bool.false

private theorem ec57982_3632_1_16 :
    ∀ (M : Real) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) M → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) M n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) M → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) M n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) M n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true M))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) M → @LE.le Real Real.instLE M (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) M n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true M

private theorem ec57982_3632_1_24 :
    ∀ (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@abs Real Real.lattice Real.instAddGroup (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy))) (And (@LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy) (@abs Real Real.lattice Real.instAddGroup (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy))) (And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy)) (@abs Real Real.lattice Real.instAddGroup (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy) → @Eq Real (@abs Real Real.lattice Real.instAddGroup (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy)) (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy)) (And (@LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@abs Real Real.lattice Real.instAddGroup (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@abs Real Real.lattice Real.instAddGroup (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy))))))) :=
  fun (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.abs_rules Bool.true (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy)

private theorem ec57982_3632_1_62 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec57982_3632_1_40) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_3632_1_40 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_3632_1_40 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec57982_3632_1_40

private theorem ec57982_3632_1_64 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) ec57982_3632_1_32) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec57982_3632_1_32 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec57982_3632_1_32 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_32 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8) ec57982_3632_1_32

private theorem ec57982_3632_1_67 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) ec57982_3632_1_32) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec57982_3632_1_32 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec57982_3632_1_32 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3632_1_32 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8) ec57982_3632_1_32

private theorem ec57982_3632_1_68 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec57982_3632_1_40) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_3632_1_40 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec57982_3632_1_40 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3632_1_40 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec57982_3632_1_40

private theorem ec57982_3632_1_69 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec57982_3632_1_40) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_3632_1_40 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec57982_3632_1_40 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_40 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec57982_3632_1_40

private theorem ec57982_3632_1_70 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) ec57982_3632_1_32), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec57982_3632_1_32 s ec57982_3632_1_32 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8) ec57982_3632_1_32

private theorem ec57982_3632_1_71 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) ec57982_3632_1_32) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec57982_3632_1_32 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec57982_3632_1_32 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 8) ec57982_3632_1_32 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec57982_3632_1_32 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 8) ec57982_3632_1_32

private theorem ec57982_3632_1_74 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec57982_3632_1_40), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_3632_1_40 s ec57982_3632_1_40 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec57982_3632_1_40

private theorem ec57982_3632_1_86 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) ec57982_3632_1_32) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec57982_3632_1_32 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec57982_3632_1_32 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8) ec57982_3632_1_32

private theorem ec57982_3632_1_87 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec57982_3632_1_40) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec57982_3632_1_40 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec57982_3632_1_40 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec57982_3632_1_40 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec57982_3632_1_40 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec57982_3632_1_40

private theorem ec57982_3632_1_92 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 125) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 125) (nat_lit 3) (nat_lit 5) ((by decide +kernel))

private theorem ec57982_3632_1_121 :
    ∀ (M : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) M ec57982_3632_1_42) :=
  fun (M : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules M ec57982_3632_1_42 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 1))).1

private theorem ec57982_3632_1_138 :
    ∀ (M : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) M → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) M ec57982_3632_1_34)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) M ec57982_3632_1_34)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec57982_3632_1_34 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true M))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) M → @LE.le Real Real.instLE M (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) M ec57982_3632_1_34) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (M : Real) ↦ (ec57982_3632_1_16 M ec57982_3632_1_34 ((by decide +kernel))).2

private theorem ec57982_3632_1_139 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 125) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 1000) (nat_lit 3) (nat_lit 2) (nat_lit 125) ((by decide +kernel)) ((by decide +kernel))

private theorem ec57982_3632_1_147 :
    ∀ (M : Real), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) M ec57982_3632_1_34)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec57982_3632_1_34 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true M)) :=
  fun (M : Real) ↦ (ec57982_3632_1_138 M).2.1

private theorem ec57982_3632_1_148 :
    ∀ (M : Real), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) M ec57982_3632_1_42)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec57982_3632_1_42 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true M)) :=
  fun (M : Real) ↦ (ec57982_3632_1_16 M ec57982_3632_1_42 ((by decide +kernel))).2.2.1

private theorem ec57982_3632_1_149 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec57982_3632_1_189 :
    ∀ (M y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_174 M) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_174 M) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec57982_3632_1_174 M) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec57982_3632_1_174 M) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_174 M) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_174 M) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57982_3632_1_174 M) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57982_3632_1_174 M) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_174 M) → @LE.le Real Real.instLE (ec57982_3632_1_174 M) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_174 M)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_174 M)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true y))))))))))))) :=
  fun (M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec57982_3632_1_174 M)

private theorem ec57982_3632_1_212 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec57982_3632_1_30 ec57982_3632_1_175 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec57982_3632_1_30 ec57982_3632_1_175) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3632_1_30 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec57982_3632_1_30 ec57982_3632_1_175

private theorem ec57982_3632_1_213 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec57982_3632_1_30 ec57982_3632_1_175 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec57982_3632_1_30 ec57982_3632_1_175) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_30 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec57982_3632_1_30 ec57982_3632_1_175

private theorem ec57982_3632_1_216 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec57982_3632_1_30 ec57982_3632_1_175 ec57982_3632_1_30 ec57982_3632_1_175 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec57982_3632_1_30 ec57982_3632_1_175

private theorem ec57982_3632_1_219 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec57982_3632_1_185) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec57982_3632_1_185 Bool.false (nat_lit 1000) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000))

private theorem ec57982_3632_1_232 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec57982_3632_1_199) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec57982_3632_1_49)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec57982_3632_1_199 ec57982_3632_1_49 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo

private theorem ec57982_3632_1_249 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec57982_3632_1_85 ec57982_3632_1_228 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec57982_3632_1_85 ec57982_3632_1_228) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_85 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20) ec57982_3632_1_85 ec57982_3632_1_228

private theorem ec57982_3632_1_251 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec57982_3632_1_85 ec57982_3632_1_228 ec57982_3632_1_85 ec57982_3632_1_228 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) ec57982_3632_1_85 ec57982_3632_1_228

private theorem ec57982_3632_1_252 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec57982_3632_1_85 ec57982_3632_1_228 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec57982_3632_1_85 ec57982_3632_1_228) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3632_1_85 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20) ec57982_3632_1_85 ec57982_3632_1_228

private theorem ec57982_3632_1_253 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec57982_3632_1_85 ec57982_3632_1_228 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec57982_3632_1_85 ec57982_3632_1_228 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20) ec57982_3632_1_85 ec57982_3632_1_228

private theorem ec57982_3632_1_255 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57982_3632_1_250 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec57982_3632_1_250

private theorem ec57982_3632_1_259 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec57982_3632_1_250 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec57982_3632_1_250 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec57982_3632_1_250 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec57982_3632_1_250

private theorem ec57982_3632_1_267 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec57982_3632_1_45 ec57982_3632_1_238 ec57982_3632_1_45 ec57982_3632_1_238 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3400) ec57982_3632_1_45 ec57982_3632_1_238

private theorem ec57982_3632_1_268 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec57982_3632_1_45 ec57982_3632_1_238 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec57982_3632_1_45 ec57982_3632_1_238) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_45 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3400) ec57982_3632_1_45 ec57982_3632_1_238

private theorem ec57982_3632_1_271 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec57982_3632_1_45 ec57982_3632_1_238 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec57982_3632_1_45 ec57982_3632_1_238) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3632_1_45 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3400) ec57982_3632_1_45 ec57982_3632_1_238

private theorem ec57982_3632_1_273 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec57982_3632_1_38 ec57982_3632_1_237 ec57982_3632_1_38 ec57982_3632_1_237 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4004) ec57982_3632_1_38 ec57982_3632_1_237

private theorem ec57982_3632_1_276 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec57982_3632_1_38 ec57982_3632_1_237 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec57982_3632_1_38 ec57982_3632_1_237) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_38 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4004) ec57982_3632_1_38 ec57982_3632_1_237

private theorem ec57982_3632_1_277 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec57982_3632_1_38 ec57982_3632_1_237 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec57982_3632_1_38 ec57982_3632_1_237) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3632_1_38 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4004) ec57982_3632_1_38 ec57982_3632_1_237

private theorem ec57982_3632_1_288 :
    ∀ (A : OAI.NumberTheory.Transcendence.Tensor.Plane), And (@LE.le Real Real.instLE (ec57982_3632_1_279 A) (@abs Real Real.lattice Real.instAddGroup (ec57982_3632_1_279 A))) (And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec57982_3632_1_279 A)) (@abs Real Real.lattice Real.instAddGroup (ec57982_3632_1_279 A))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_279 A) → @Eq Real (@abs Real Real.lattice Real.instAddGroup (ec57982_3632_1_279 A)) (ec57982_3632_1_279 A)) (And (@LE.le Real Real.instLE (ec57982_3632_1_279 A) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@abs Real Real.lattice Real.instAddGroup (ec57982_3632_1_279 A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec57982_3632_1_279 A))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@abs Real Real.lattice Real.instAddGroup (ec57982_3632_1_279 A))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_279 A)))))) :=
  fun (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.abs_rules Bool.true (ec57982_3632_1_279 A)).2

private theorem ec57982_3632_1_290 :
    ∀ (A : OAI.NumberTheory.Transcendence.Tensor.Plane), And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec57982_3632_1_279 A)) (@abs Real Real.lattice Real.instAddGroup (ec57982_3632_1_279 A))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_279 A) → @Eq Real (@abs Real Real.lattice Real.instAddGroup (ec57982_3632_1_279 A)) (ec57982_3632_1_279 A)) (And (@LE.le Real Real.instLE (ec57982_3632_1_279 A) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@abs Real Real.lattice Real.instAddGroup (ec57982_3632_1_279 A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec57982_3632_1_279 A))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@abs Real Real.lattice Real.instAddGroup (ec57982_3632_1_279 A))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_279 A))))) :=
  fun (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ (ec57982_3632_1_288 A).2

private theorem ec57982_3632_1_291 :
    ∀ (A : OAI.NumberTheory.Transcendence.Tensor.Plane), And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec57982_3632_1_275 A)) (@abs Real Real.lattice Real.instAddGroup (ec57982_3632_1_275 A))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_275 A) → @Eq Real (@abs Real Real.lattice Real.instAddGroup (ec57982_3632_1_275 A)) (ec57982_3632_1_275 A)) (And (@LE.le Real Real.instLE (ec57982_3632_1_275 A) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@abs Real Real.lattice Real.instAddGroup (ec57982_3632_1_275 A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec57982_3632_1_275 A))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@abs Real Real.lattice Real.instAddGroup (ec57982_3632_1_275 A))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_275 A))))) :=
  fun (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.abs_rules Bool.true (ec57982_3632_1_275 A)).2.2

private theorem ec57982_3632_1_307 :
    ∀ (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy) → @LE.le Real Real.instLE (ec57982_3632_1_279 A) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy) (ec57982_3632_1_279 A)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_279 A) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy) (ec57982_3632_1_279 A)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec57982_3632_1_279 A) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy) (ec57982_3632_1_279 A))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy) → @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy) (ec57982_3632_1_279 A)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_279 A) → @LE.le Real Real.instLE (ec57982_3632_1_279 A) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy) (ec57982_3632_1_279 A)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy) (ec57982_3632_1_279 A)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy) (ec57982_3632_1_279 A))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_279 A)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy) (ec57982_3632_1_279 A)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy) (ec57982_3632_1_279 A))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_279 A))))))))) :=
  fun (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy) (ec57982_3632_1_279 A)).2.2.2.2.2

private theorem ec57982_3632_1_312 :
    ∀ (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), And (@LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_279 A) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy) (ec57982_3632_1_279 A)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec57982_3632_1_279 A) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy) (ec57982_3632_1_279 A))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy) → @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy) (ec57982_3632_1_279 A)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_279 A) → @LE.le Real Real.instLE (ec57982_3632_1_279 A) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy) (ec57982_3632_1_279 A)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy) (ec57982_3632_1_279 A)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy) (ec57982_3632_1_279 A))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_279 A)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy) (ec57982_3632_1_279 A)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy) (ec57982_3632_1_279 A))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_279 A)))))))) :=
  fun (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ (ec57982_3632_1_307 Iy A).2

private theorem ec57982_3632_1_352 :
    ∀ (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_173 M) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_278 A) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_173 M) (ec57982_3632_1_278 A))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_173 M) → @LT.lt Real Real.instLT (ec57982_3632_1_278 A) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_173 M) (ec57982_3632_1_278 A)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec57982_3632_1_173 M) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_278 A) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_173 M) (ec57982_3632_1_278 A)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec57982_3632_1_173 M) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec57982_3632_1_278 A) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_173 M) (ec57982_3632_1_278 A))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_173 M) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_278 A) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_173 M) (ec57982_3632_1_278 A))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_173 M) → @LE.le Real Real.instLE (ec57982_3632_1_278 A) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_173 M) (ec57982_3632_1_278 A)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57982_3632_1_173 M) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_278 A) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_173 M) (ec57982_3632_1_278 A)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57982_3632_1_173 M) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec57982_3632_1_278 A) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_173 M) (ec57982_3632_1_278 A))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_173 M) → @LE.le Real Real.instLE (ec57982_3632_1_173 M) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_173 M) (ec57982_3632_1_278 A)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_278 A) → @LE.le Real Real.instLE (ec57982_3632_1_278 A) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_173 M) (ec57982_3632_1_278 A)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_173 M) (ec57982_3632_1_278 A)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_173 M) (ec57982_3632_1_278 A))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_173 M)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_278 A)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_173 M) (ec57982_3632_1_278 A)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_173 M) (ec57982_3632_1_278 A))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_173 M)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_278 A)))))))))))))) :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec57982_3632_1_173 M) (ec57982_3632_1_278 A)

private theorem ec57982_3632_1_359 :
    ∀ (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_174 M) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_275 A) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) (ec57982_3632_1_275 A))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_174 M) → @LE.le Real Real.instLE (ec57982_3632_1_275 A) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) (ec57982_3632_1_275 A)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57982_3632_1_174 M) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_275 A) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) (ec57982_3632_1_275 A)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57982_3632_1_174 M) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec57982_3632_1_275 A) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) (ec57982_3632_1_275 A))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_174 M) → @LE.le Real Real.instLE (ec57982_3632_1_174 M) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) (ec57982_3632_1_275 A)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_275 A) → @LE.le Real Real.instLE (ec57982_3632_1_275 A) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) (ec57982_3632_1_275 A)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) (ec57982_3632_1_275 A)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) (ec57982_3632_1_275 A))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_174 M)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_275 A)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) (ec57982_3632_1_275 A)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) (ec57982_3632_1_275 A))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_174 M)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_275 A)))))))))) :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ (ec57982_3632_1_189 M (ec57982_3632_1_275 A)).2.2.2.2

private theorem ec57982_3632_1_360 :
    ∀ (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_173 M) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_278 A) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_173 M) (ec57982_3632_1_278 A))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_173 M) → @LE.le Real Real.instLE (ec57982_3632_1_278 A) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_173 M) (ec57982_3632_1_278 A)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57982_3632_1_173 M) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_278 A) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_173 M) (ec57982_3632_1_278 A)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57982_3632_1_173 M) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec57982_3632_1_278 A) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_173 M) (ec57982_3632_1_278 A))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_173 M) → @LE.le Real Real.instLE (ec57982_3632_1_173 M) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_173 M) (ec57982_3632_1_278 A)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_278 A) → @LE.le Real Real.instLE (ec57982_3632_1_278 A) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_173 M) (ec57982_3632_1_278 A)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_173 M) (ec57982_3632_1_278 A)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_173 M) (ec57982_3632_1_278 A))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_173 M)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_278 A)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_173 M) (ec57982_3632_1_278 A)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_173 M) (ec57982_3632_1_278 A))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_173 M)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_278 A)))))))))) :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ (ec57982_3632_1_352 M A).2.2.2.2

private theorem ec57982_3632_1_365 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec57982_3632_1_30 ec57982_3632_1_175 ec57982_3632_1_8 ec57982_3632_1_109 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec57982_3632_1_30 ec57982_3632_1_175 ec57982_3632_1_8 ec57982_3632_1_28 ec57982_3632_1_109 ec57982_3632_1_216

private theorem ec57982_3632_1_372 :
    ∀ (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_173 M) (ec57982_3632_1_278 A)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_173 M) (ec57982_3632_1_278 A))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_173 M)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_278 A))) :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ (ec57982_3632_1_360 M A).2.2.2.2.2.2.1

private theorem ec57982_3632_1_389 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_174 M) → @LE.le Real Real.instLE (ec57982_3632_1_319 Iy A) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) (ec57982_3632_1_319 Iy A)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57982_3632_1_174 M) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_319 Iy A) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) (ec57982_3632_1_319 Iy A)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57982_3632_1_174 M) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec57982_3632_1_319 Iy A) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) (ec57982_3632_1_319 Iy A))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_174 M) → @LE.le Real Real.instLE (ec57982_3632_1_174 M) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) (ec57982_3632_1_319 Iy A)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_319 Iy A) → @LE.le Real Real.instLE (ec57982_3632_1_319 Iy A) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) (ec57982_3632_1_319 Iy A)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) (ec57982_3632_1_319 Iy A)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) (ec57982_3632_1_319 Iy A))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_174 M)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_319 Iy A)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) (ec57982_3632_1_319 Iy A)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) (ec57982_3632_1_319 Iy A))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_174 M)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_319 Iy A))))))))) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ (ec57982_3632_1_189 M (ec57982_3632_1_319 Iy A)).2.2.2.2.2

private theorem ec57982_3632_1_413 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_3632_1_199 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_3632_1_49 ec57982_3632_1_199 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec57982_3632_1_199 ec57982_3632_1_49 ec57982_3632_1_232)

private theorem ec57982_3632_1_417 :
    ∀ (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec57982_3632_1_187 (ec57982_3632_1_370 M A)) (ec57982_3632_1_370 M A) Bool.false (nat_lit 2) (nat_lit 1) :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec57982_3632_1_187 (ec57982_3632_1_370 M A) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))

private theorem ec57982_3632_1_429 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec57982_3632_1_85 ec57982_3632_1_228 ec57982_3632_1_29 ec57982_3632_1_176 :=
  ec57982_3632_1_253 ec57982_3632_1_29 ec57982_3632_1_25 ec57982_3632_1_176 ec57982_3632_1_251

private theorem ec57982_3632_1_430 :
    ∀ (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_3632_1_297 A) → @LE.le Real Real.instLE (ec57982_3632_1_297 A) (ec57982_3632_1_331 A) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_3632_1_331 A) :=
  fun (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_3632_1_297 A) (ec57982_3632_1_331 A)

private theorem ec57982_3632_1_432 :
    ∀ (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec57982_3632_1_32 (ec57982_3632_1_425 A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec57982_3632_1_32 (ec57982_3632_1_425 A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3632_1_32 d) :=
  fun (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_67 (ec57982_3632_1_425 A)

private theorem ec57982_3632_1_434 :
    ∀ (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec57982_3632_1_32 (ec57982_3632_1_425 A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec57982_3632_1_32 (ec57982_3632_1_425 A)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_32 d) :=
  fun (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_64 (ec57982_3632_1_425 A)

private theorem ec57982_3632_1_436 :
    ∀ (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec57982_3632_1_32 (ec57982_3632_1_425 A) ec57982_3632_1_32 (ec57982_3632_1_425 A) :=
  fun (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_70 (ec57982_3632_1_425 A)

private theorem ec57982_3632_1_439 :
    ∀ (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec57982_3632_1_32 (ec57982_3632_1_424 A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec57982_3632_1_32 (ec57982_3632_1_424 A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3632_1_32 d) :=
  fun (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_67 (ec57982_3632_1_424 A)

private theorem ec57982_3632_1_440 :
    ∀ (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec57982_3632_1_32 (ec57982_3632_1_424 A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec57982_3632_1_32 (ec57982_3632_1_424 A)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_32 d) :=
  fun (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_64 (ec57982_3632_1_424 A)

private theorem ec57982_3632_1_441 :
    ∀ (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec57982_3632_1_32 (ec57982_3632_1_424 A) ec57982_3632_1_32 (ec57982_3632_1_424 A) :=
  fun (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_70 (ec57982_3632_1_424 A)

private theorem ec57982_3632_1_442 :
    ∀ (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_438 A) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec57982_3632_1_438 A)

private theorem ec57982_3632_1_443 :
    ∀ (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_435 A) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec57982_3632_1_435 A)

private theorem ec57982_3632_1_459 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec57982_3632_1_38 ec57982_3632_1_237 ec57982_3632_1_20 ec57982_3632_1_134 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4004) ec57982_3632_1_38 ec57982_3632_1_237 ec57982_3632_1_20 ec57982_3632_1_185 ec57982_3632_1_134 ec57982_3632_1_273

private theorem ec57982_3632_1_460 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec57982_3632_1_45 ec57982_3632_1_238 ec57982_3632_1_6 ec57982_3632_1_220 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3400) ec57982_3632_1_45 ec57982_3632_1_238 ec57982_3632_1_6 ec57982_3632_1_28 ec57982_3632_1_220 ec57982_3632_1_267

private theorem ec57982_3632_1_472 :
    ∀ (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_173 M) (ec57982_3632_1_278 A)) :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ (ec57982_3632_1_360 M A).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules M ec57982_3632_1_34 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 5))).1 (@norm_nonneg OAI.NumberTheory.Transcendence.Tensor.Plane ec57982_3632_1_315 A)

private theorem ec57982_3632_1_501 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec57982_3632_1_85 ec57982_3632_1_228 ec57982_3632_1_12 ec57982_3632_1_104 :=
  ec57982_3632_1_253 ec57982_3632_1_12 ec57982_3632_1_26 ec57982_3632_1_104 ec57982_3632_1_429

private theorem ec57982_3632_1_517 :
    ∀ (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_3632_1_40 (ec57982_3632_1_511 M A) ec57982_3632_1_40 (ec57982_3632_1_511 M A) :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_74 (ec57982_3632_1_511 M A)

private theorem ec57982_3632_1_518 :
    ∀ (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_3632_1_40 (ec57982_3632_1_511 M A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec57982_3632_1_40 (ec57982_3632_1_511 M A)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_40 d) :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_69 (ec57982_3632_1_511 M A)

private theorem ec57982_3632_1_520 :
    ∀ (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_3632_1_40 (ec57982_3632_1_511 M A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec57982_3632_1_40 (ec57982_3632_1_511 M A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3632_1_40 d) :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_68 (ec57982_3632_1_511 M A)

private theorem ec57982_3632_1_521 :
    ∀ (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_519 M A) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec57982_3632_1_519 M A)

private theorem ec57982_3632_1_522 :
    ∀ (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_519 M A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec57982_3632_1_519 M A)

private theorem ec57982_3632_1_528 :
    ∀ (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_519 M A) ec57982_3632_1_103 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_519 M A) (Nat.mul (Nat.succ n) ec57982_3632_1_103) s :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec57982_3632_1_519 M A) ec57982_3632_1_103

private theorem ec57982_3632_1_529 :
    ∀ (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_519 M A) ec57982_3632_1_103 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_519 M A) (Nat.mul (Nat.succ (nat_lit 1)) ec57982_3632_1_103) Bool.true :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_528 M A Bool.true (nat_lit 1)

private theorem ec57982_3632_1_535 :
    ∀ (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_519 M A) ec57982_3632_1_144 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_519 M A) ec57982_3632_1_180 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_519 M A) (Nat.add ec57982_3632_1_144 ec57982_3632_1_180) (Bool.or s t) :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57982_3632_1_519 M A) ec57982_3632_1_144 ec57982_3632_1_180

private theorem ec57982_3632_1_536 :
    ∀ (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_519 M A) ec57982_3632_1_144 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_519 M A) ec57982_3632_1_180 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_519 M A) (Nat.add ec57982_3632_1_144 ec57982_3632_1_180) (Bool.or Bool.true Bool.false) :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_535 M A Bool.true Bool.false

private theorem ec57982_3632_1_540 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_3632_1_40 (ec57982_3632_1_537 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec57982_3632_1_40 (ec57982_3632_1_537 M Iy A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3632_1_40 d) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_68 (ec57982_3632_1_537 M Iy A)

private theorem ec57982_3632_1_541 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_3632_1_40 (ec57982_3632_1_537 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec57982_3632_1_40 (ec57982_3632_1_537 M Iy A)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_40 d) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_69 (ec57982_3632_1_537 M Iy A)

private theorem ec57982_3632_1_543 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_3632_1_40 (ec57982_3632_1_537 M Iy A) ec57982_3632_1_40 (ec57982_3632_1_537 M Iy A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_74 (ec57982_3632_1_537 M Iy A)

private theorem ec57982_3632_1_544 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), Not (@LE.le Real Real.instLE (ec57982_3632_1_467 M Iy A) (ec57982_3632_1_418 M A)) → @LT.lt Real Real.instLT (ec57982_3632_1_418 M A) (ec57982_3632_1_467 M Iy A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec57982_3632_1_467 M Iy A) (ec57982_3632_1_418 M A)

private theorem ec57982_3632_1_545 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT (ec57982_3632_1_418 M A) (ec57982_3632_1_467 M Iy A) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_418 M A) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_418 M A)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_467 M Iy A)) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec57982_3632_1_418 M A) (ec57982_3632_1_467 M Iy A)

private theorem ec57982_3632_1_552 :
    ∀ (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec57982_3632_1_418 M A)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) (ec57982_3632_1_370 M A))) :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec57982_3632_1_418 M A) (ec57982_3632_1_370 M A) Bool.false (nat_lit 2) (nat_lit 0) (ec57982_3632_1_417 M A)

private theorem ec57982_3632_1_553 :
    ∀ (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_370 M A) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_418 M A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_370 M A)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1))) :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec57982_3632_1_418 M A) (ec57982_3632_1_370 M A) Bool.false (nat_lit 2) (nat_lit 1) (ec57982_3632_1_417 M A) ((by decide +kernel))).1

private theorem ec57982_3632_1_560 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec57982_3632_1_78 (ec57982_3632_1_558 M Iy A) ec57982_3632_1_78 (ec57982_3632_1_558 M Iy A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 24) ec57982_3632_1_78 (ec57982_3632_1_558 M Iy A)

private theorem ec57982_3632_1_561 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec57982_3632_1_78 (ec57982_3632_1_558 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec57982_3632_1_78 (ec57982_3632_1_558 M Iy A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3632_1_78 d) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 24) ec57982_3632_1_78 (ec57982_3632_1_558 M Iy A)

private theorem ec57982_3632_1_563 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec57982_3632_1_78 (ec57982_3632_1_558 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec57982_3632_1_78 (ec57982_3632_1_558 M Iy A)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_78 d) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 24) ec57982_3632_1_78 (ec57982_3632_1_558 M Iy A)

private theorem ec57982_3632_1_564 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec57982_3632_1_78 (ec57982_3632_1_558 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec57982_3632_1_78 (ec57982_3632_1_558 M Iy A) d t :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 24) ec57982_3632_1_78 (ec57982_3632_1_558 M Iy A)

private theorem ec57982_3632_1_565 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_562 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_562 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec57982_3632_1_562 M Iy A)

private theorem ec57982_3632_1_566 :
    ∀ (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec57982_3632_1_32 (ec57982_3632_1_424 A) ec57982_3632_1_5 (ec57982_3632_1_299 A) :=
  fun (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_86 (ec57982_3632_1_424 A) ec57982_3632_1_5 (ec57982_3632_1_297 A) (ec57982_3632_1_299 A) (ec57982_3632_1_441 A)

private theorem ec57982_3632_1_568 :
    ∀ (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec57982_3632_1_32 (ec57982_3632_1_425 A) ec57982_3632_1_5 (ec57982_3632_1_300 A) :=
  fun (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_86 (ec57982_3632_1_425 A) ec57982_3632_1_5 (ec57982_3632_1_296 A) (ec57982_3632_1_300 A) (ec57982_3632_1_436 A)

private theorem ec57982_3632_1_592 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec57982_3632_1_122 (ec57982_3632_1_589 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec57982_3632_1_122 (ec57982_3632_1_589 M Iy A)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_122 d) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 36) ec57982_3632_1_122 (ec57982_3632_1_589 M Iy A)

private theorem ec57982_3632_1_594 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec57982_3632_1_122 (ec57982_3632_1_589 M Iy A) ec57982_3632_1_122 (ec57982_3632_1_589 M Iy A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 36) ec57982_3632_1_122 (ec57982_3632_1_589 M Iy A)

private theorem ec57982_3632_1_595 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec57982_3632_1_122 (ec57982_3632_1_589 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec57982_3632_1_122 (ec57982_3632_1_589 M Iy A) d t :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 36) ec57982_3632_1_122 (ec57982_3632_1_589 M Iy A)

private theorem ec57982_3632_1_596 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec57982_3632_1_122 (ec57982_3632_1_589 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec57982_3632_1_122 (ec57982_3632_1_589 M Iy A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3632_1_122 d) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 36) ec57982_3632_1_122 (ec57982_3632_1_589 M Iy A)

private theorem ec57982_3632_1_597 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_593 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_593 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec57982_3632_1_593 M Iy A)

private theorem ec57982_3632_1_598 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_593 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_593 M Iy A) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_593 M Iy A) (Nat.add k l) Bool.true :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec57982_3632_1_593 M Iy A)

private theorem ec57982_3632_1_599 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_593 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec57982_3632_1_593 M Iy A)

private theorem ec57982_3632_1_600 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_593 M Iy A) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_593 M Iy A) (Nat.mul (Nat.succ n) k) s :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec57982_3632_1_593 M Iy A)

private theorem ec57982_3632_1_601 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_593 M Iy A) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_593 M Iy A) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_593 M Iy A) (Nat.add k l) (Bool.or s t) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57982_3632_1_593 M Iy A)

private theorem ec57982_3632_1_603 :
    ∀ (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec57982_3632_1_40 (ec57982_3632_1_511 M A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec57982_3632_1_418 M A)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3632_1_40 ec57982_3632_1_19) :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_520 M A ec57982_3632_1_19 (ec57982_3632_1_418 M A) (ec57982_3632_1_386 M A) (ec57982_3632_1_517 M A)

private theorem ec57982_3632_1_604 :
    ∀ (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_3632_1_40 (ec57982_3632_1_511 M A) ec57982_3632_1_19 (ec57982_3632_1_386 M A) :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_62 (ec57982_3632_1_511 M A) ec57982_3632_1_19 (ec57982_3632_1_418 M A) (ec57982_3632_1_386 M A) (ec57982_3632_1_517 M A)

private theorem ec57982_3632_1_611 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_3632_1_40 (ec57982_3632_1_537 M Iy A) ec57982_3632_1_19 (ec57982_3632_1_403 M Iy A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_62 (ec57982_3632_1_537 M Iy A) ec57982_3632_1_19 (ec57982_3632_1_467 M Iy A) (ec57982_3632_1_403 M Iy A) (ec57982_3632_1_543 M Iy A)

private theorem ec57982_3632_1_616 :
    ∀ (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec57982_3632_1_40 (ec57982_3632_1_511 M A)) (ec57982_3632_1_370 M A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_40 (nat_lit 1)) :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_518 M A (nat_lit 1) (ec57982_3632_1_370 M A) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec57982_3632_1_604 M A)

private theorem ec57982_3632_1_621 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec57982_3632_1_78 (ec57982_3632_1_558 M Iy A)) (ec57982_3632_1_467 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_78 ec57982_3632_1_33) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_563 M Iy A ec57982_3632_1_33 (ec57982_3632_1_467 M Iy A) (ec57982_3632_1_498 M Iy A) (ec57982_3632_1_560 M Iy A)

private theorem ec57982_3632_1_622 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec57982_3632_1_78 (ec57982_3632_1_558 M Iy A) ec57982_3632_1_33 (ec57982_3632_1_498 M Iy A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_564 M Iy A ec57982_3632_1_33 (ec57982_3632_1_467 M Iy A) (ec57982_3632_1_498 M Iy A) (ec57982_3632_1_560 M Iy A)

private theorem ec57982_3632_1_628 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32304) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32304) ec57982_3632_1_235 (ec57982_3632_1_627 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32304) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32304) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32304) ec57982_3632_1_235 (ec57982_3632_1_627 M Iy A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3632_1_235 d) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 32304) ec57982_3632_1_235 (ec57982_3632_1_627 M Iy A)

private theorem ec57982_3632_1_629 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32304) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32304) ec57982_3632_1_235 (ec57982_3632_1_627 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32304) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32304) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32304) ec57982_3632_1_235 (ec57982_3632_1_627 M Iy A) d t :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 32304) ec57982_3632_1_235 (ec57982_3632_1_627 M Iy A)

private theorem ec57982_3632_1_630 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32304) ec57982_3632_1_235 (ec57982_3632_1_627 M Iy A) ec57982_3632_1_235 (ec57982_3632_1_627 M Iy A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 32304) ec57982_3632_1_235 (ec57982_3632_1_627 M Iy A)

private theorem ec57982_3632_1_631 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32304) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32304) ec57982_3632_1_235 (ec57982_3632_1_627 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32304) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32304) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32304) ec57982_3632_1_235 (ec57982_3632_1_627 M Iy A)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_235 d) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 32304) ec57982_3632_1_235 (ec57982_3632_1_627 M Iy A)

private theorem ec57982_3632_1_633 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_632 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_632 M Iy A) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add k l) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec57982_3632_1_632 M Iy A)

private theorem ec57982_3632_1_634 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_632 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_632 M Iy A) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add k l) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec57982_3632_1_632 M Iy A)

private theorem ec57982_3632_1_635 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add k l) (Bool.or s t) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57982_3632_1_632 M Iy A)

private theorem ec57982_3632_1_636 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_632 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_632 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_632 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec57982_3632_1_632 M Iy A)

private theorem ec57982_3632_1_637 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_632 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_632 M Iy A) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add k l) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec57982_3632_1_632 M Iy A)

private theorem ec57982_3632_1_638 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_632 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_632 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec57982_3632_1_632 M Iy A)

private theorem ec57982_3632_1_639 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_632 M Iy A) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_632 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec57982_3632_1_632 M Iy A)

private theorem ec57982_3632_1_640 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_632 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_632 M Iy A) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add k l) Bool.true :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec57982_3632_1_632 M Iy A)

private theorem ec57982_3632_1_641 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.mul (Nat.succ n) k) s :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec57982_3632_1_632 M Iy A)

private theorem ec57982_3632_1_642 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_632 M Iy A) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_632 M Iy A) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_632 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec57982_3632_1_632 M Iy A)

private theorem ec57982_3632_1_644 :
    ∀ (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec57982_3632_1_40 (ec57982_3632_1_511 M A)) ec57982_3632_1_231 Bool.true → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_3632_1_418 M A) :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_87 (ec57982_3632_1_511 M A) ec57982_3632_1_231 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_3632_1_418 M A) (nat_lit 0) ec57982_3632_1_98 (ec57982_3632_1_521 M A) (ec57982_3632_1_603 M A) (nat_lit 0) ((by decide +kernel))

private theorem ec57982_3632_1_646 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_3632_1_185 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4004) ec57982_3632_1_38 ec57982_3632_1_237 (Nat.add ec57982_3632_1_140 ec57982_3632_1_179) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_3632_1_185 (nat_lit 0) (ec57982_3632_1_56 ec57982_3632_1_20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec57982_3632_1_274) (ec57982_3632_1_277 ec57982_3632_1_20 ec57982_3632_1_185 ec57982_3632_1_134 ec57982_3632_1_273) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec57982_3632_1_274 ec57982_3632_1_140 ec57982_3632_1_179 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec57982_3632_1_274 ec57982_3632_1_115 Bool.true (nat_lit 999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec57982_3632_1_274 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_3632_1_49 (nat_lit 0) ec57982_3632_1_75 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec57982_3632_1_274) (ec57982_3632_1_276 (nat_lit 1) ec57982_3632_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4004)) ec57982_3632_1_459) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec57982_3632_1_274 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) ec57982_3632_1_49) ec57982_3632_1_185 ec57982_3632_1_118 ec57982_3632_1_99 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec57982_3632_1_274 ec57982_3632_1_49 ec57982_3632_1_65 (nat_lit 1000) (ec57982_3632_1_277 (nat_lit 1) ec57982_3632_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4004)) ec57982_3632_1_459)) (ec57982_3632_1_276 ec57982_3632_1_20 ec57982_3632_1_185 ec57982_3632_1_134 ec57982_3632_1_273) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec57982_3632_1_185 ec57982_3632_1_49 Bool.false (nat_lit 1000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000)))))

private theorem ec57982_3632_1_648 :
    ∀ (M : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) M → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec57982_3632_1_185) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true M) :=
  fun (M : Real) (hm : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) M) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec57982_3632_1_185 M hm ec57982_3632_1_646

private theorem ec57982_3632_1_649 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 231888) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231888) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 231888) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A) d t :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A)

private theorem ec57982_3632_1_650 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A)

private theorem ec57982_3632_1_652 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 231888) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231888) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 231888) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3632_1_266 d) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A)

private theorem ec57982_3632_1_653 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 231888) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231888) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 231888) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_266 d) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A)

private theorem ec57982_3632_1_654 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_651 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_651 M Iy A) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add k l) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec57982_3632_1_651 M Iy A)

private theorem ec57982_3632_1_655 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add k l) (Bool.or s t) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57982_3632_1_651 M Iy A)

private theorem ec57982_3632_1_656 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_651 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_651 M Iy A) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add k l) Bool.true :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec57982_3632_1_651 M Iy A)

private theorem ec57982_3632_1_657 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.mul (Nat.succ n) k) s :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec57982_3632_1_651 M Iy A)

private theorem ec57982_3632_1_658 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_651 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_651 M Iy A) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add k l) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec57982_3632_1_651 M Iy A)

private theorem ec57982_3632_1_659 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_651 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_651 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_651 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec57982_3632_1_651 M Iy A)

private theorem ec57982_3632_1_660 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_651 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_651 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec57982_3632_1_651 M Iy A)

private theorem ec57982_3632_1_661 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_651 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_651 M Iy A) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add k l) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec57982_3632_1_651 M Iy A)

private theorem ec57982_3632_1_662 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_651 M Iy A) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_651 M Iy A) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_651 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec57982_3632_1_651 M Iy A)

private theorem ec57982_3632_1_663 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_651 M Iy A) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_651 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec57982_3632_1_651 M Iy A)

private theorem ec57982_3632_1_664 :
    ∀ (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_3632_1_370 M A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_519 M A) (Nat.add (nat_lit 0) ec57982_3632_1_88) Bool.true :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec57982_3632_1_519 M A) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_3632_1_370 M A) (nat_lit 0) ec57982_3632_1_88 (ec57982_3632_1_522 M A) (ec57982_3632_1_616 M A)

private theorem ec57982_3632_1_666 :
    ∀ (M : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) M → ∀ (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_278 A) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_173 M) (ec57982_3632_1_278 A)) :=
  fun (M : Real) (hm : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) M) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ (ec57982_3632_1_352 M A).1 ((ec57982_3632_1_138 M).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_3632_1_185 M ec57982_3632_1_646 hm))

private theorem ec57982_3632_1_667 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec57982_3632_1_467 M Iy A) (ec57982_3632_1_490 M Iy A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec57982_3632_1_174 M) (ec57982_3632_1_428 Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_3632_1_319 Iy A) (ec57982_3632_1_283 A)) (ec57982_3632_1_467 M Iy A) (ec57982_3632_1_490 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec57982_3632_1_467 M Iy A)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.add (ec57982_3632_1_174 M) (ec57982_3632_1_319 Iy A) (ec57982_3632_1_283 A) (ec57982_3632_1_393 M Iy A) (ec57982_3632_1_373 M A) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec57982_3632_1_393 M Iy A)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.neg (ec57982_3632_1_174 M) (ec57982_3632_1_275 A) (ec57982_3632_1_371 M A) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec57982_3632_1_371 M A)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sub_rule (ec57982_3632_1_319 Iy A) (ec57982_3632_1_275 A))

private theorem ec57982_3632_1_669 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) ec57982_3632_1_468 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.mul (Nat.succ (nat_lit 255)) ec57982_3632_1_468) Bool.true :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_657 M Iy A ec57982_3632_1_468 Bool.true (nat_lit 255)

private theorem ec57982_3632_1_670 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec57982_3632_1_78 (ec57982_3632_1_558 M Iy A) ec57982_3632_1_13 (ec57982_3632_1_405 M Iy A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_564 M Iy A ec57982_3632_1_13 (ec57982_3632_1_371 M A) (ec57982_3632_1_405 M Iy A) (ec57982_3632_1_622 M Iy A)

private theorem ec57982_3632_1_671 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) ec57982_3632_1_492 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.mul (Nat.succ (nat_lit 255)) ec57982_3632_1_492) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_657 M Iy A ec57982_3632_1_492 Bool.false (nat_lit 255)

private theorem ec57982_3632_1_672 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) ec57982_3632_1_473 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) ec57982_3632_1_306 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_473 ec57982_3632_1_306) (Bool.or Bool.true Bool.true) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_655 M Iy A ec57982_3632_1_473 ec57982_3632_1_306 Bool.true Bool.true

private theorem ec57982_3632_1_673 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) ec57982_3632_1_527 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.mul (Nat.succ (nat_lit 255)) ec57982_3632_1_527) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_657 M Iy A ec57982_3632_1_527 Bool.false (nat_lit 255)

private theorem ec57982_3632_1_674 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) ec57982_3632_1_547 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.mul (Nat.succ (nat_lit 255)) ec57982_3632_1_547) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_657 M Iy A ec57982_3632_1_547 Bool.false (nat_lit 255)

private theorem ec57982_3632_1_675 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec57982_3632_1_122 (ec57982_3632_1_589 M Iy A)) (ec57982_3632_1_467 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_122 ec57982_3632_1_116) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_592 M Iy A ec57982_3632_1_116 (ec57982_3632_1_467 M Iy A) (ec57982_3632_1_573 M Iy A) (ec57982_3632_1_594 M Iy A)

private theorem ec57982_3632_1_676 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec57982_3632_1_122 (ec57982_3632_1_589 M Iy A) ec57982_3632_1_116 (ec57982_3632_1_573 M Iy A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_595 M Iy A ec57982_3632_1_116 (ec57982_3632_1_467 M Iy A) (ec57982_3632_1_573 M Iy A) (ec57982_3632_1_594 M Iy A)

private theorem ec57982_3632_1_677 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) ec57982_3632_1_548 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) ec57982_3632_1_530 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_548 ec57982_3632_1_530) (Bool.or Bool.false Bool.false) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_655 M Iy A ec57982_3632_1_548 ec57982_3632_1_530 Bool.false Bool.false

private theorem ec57982_3632_1_679 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) ec57982_3632_1_516 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) ec57982_3632_1_580 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_516 ec57982_3632_1_580) (Bool.or Bool.true Bool.false) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_655 M Iy A ec57982_3632_1_516 ec57982_3632_1_580 Bool.true Bool.false

private theorem ec57982_3632_1_680 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) ec57982_3632_1_494 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) ec57982_3632_1_586 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_494 ec57982_3632_1_586) (Bool.or Bool.false Bool.false) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_655 M Iy A ec57982_3632_1_494 ec57982_3632_1_586 Bool.false Bool.false

private theorem ec57982_3632_1_681 :
    ∀ (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_519 M A) (Nat.add ec57982_3632_1_106 ec57982_3632_1_110) Bool.false :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec57982_3632_1_519 M A) (ec57982_3632_1_379 M A) (ec57982_3632_1_418 M A) ec57982_3632_1_106 ec57982_3632_1_110 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec57982_3632_1_519 M A) (ec57982_3632_1_370 M A) ec57982_3632_1_76 (nat_lit 2) (ec57982_3632_1_520 M A (nat_lit 1) (ec57982_3632_1_370 M A) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec57982_3632_1_604 M A))) (ec57982_3632_1_518 M A ec57982_3632_1_19 (ec57982_3632_1_418 M A) (ec57982_3632_1_386 M A) (ec57982_3632_1_517 M A)) (ec57982_3632_1_552 M A)

private theorem ec57982_3632_1_682 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec57982_3632_1_122 (ec57982_3632_1_589 M Iy A) ec57982_3632_1_90 (ec57982_3632_1_546 M Iy A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_595 M Iy A ec57982_3632_1_90 (ec57982_3632_1_418 M A) (ec57982_3632_1_546 M Iy A) (ec57982_3632_1_676 M Iy A)

private theorem ec57982_3632_1_683 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) ec57982_3632_1_606 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) ec57982_3632_1_614 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_606 ec57982_3632_1_614) (Bool.or Bool.true Bool.false) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_655 M Iy A ec57982_3632_1_606 ec57982_3632_1_614 Bool.true Bool.false

private theorem ec57982_3632_1_684 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32304) ec57982_3632_1_235 (ec57982_3632_1_627 M Iy A)) (ec57982_3632_1_9 M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_235 ec57982_3632_1_233) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_631 M Iy A ec57982_3632_1_233 (ec57982_3632_1_9 M) (ec57982_3632_1_624 M Iy A) (ec57982_3632_1_630 M Iy A)

private theorem ec57982_3632_1_685 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32304) ec57982_3632_1_235 (ec57982_3632_1_627 M Iy A) ec57982_3632_1_233 (ec57982_3632_1_624 M Iy A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_629 M Iy A ec57982_3632_1_233 (ec57982_3632_1_9 M) (ec57982_3632_1_624 M Iy A) (ec57982_3632_1_630 M Iy A)

private theorem ec57982_3632_1_686 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec57982_3632_1_122 (ec57982_3632_1_589 M Iy A) ec57982_3632_1_44 (ec57982_3632_1_497 M Iy A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_595 M Iy A ec57982_3632_1_44 (ec57982_3632_1_370 M A) (ec57982_3632_1_497 M Iy A) (ec57982_3632_1_682 M Iy A)

private theorem ec57982_3632_1_687 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A)) (ec57982_3632_1_9 M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_266 ec57982_3632_1_258) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_653 M Iy A ec57982_3632_1_258 (ec57982_3632_1_9 M) (ec57982_3632_1_645 M Iy A) (ec57982_3632_1_650 M Iy A)

private theorem ec57982_3632_1_688 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A) ec57982_3632_1_258 (ec57982_3632_1_645 M Iy A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_649 M Iy A ec57982_3632_1_258 (ec57982_3632_1_9 M) (ec57982_3632_1_645 M Iy A) (ec57982_3632_1_650 M Iy A)

private theorem ec57982_3632_1_689 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec57982_3632_1_122 (ec57982_3632_1_589 M Iy A) ec57982_3632_1_2 (ec57982_3632_1_406 M Iy A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_595 M Iy A ec57982_3632_1_2 (ec57982_3632_1_371 M A) (ec57982_3632_1_406 M Iy A) (ec57982_3632_1_686 M Iy A)

private theorem ec57982_3632_1_690 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A)) (Nat.add ec57982_3632_1_668 ec57982_3632_1_678) Bool.true → @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 231888) ec57982_3632_1_266 (Nat.add ec57982_3632_1_668 ec57982_3632_1_678)) Bool.true → False :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A) (Nat.add ec57982_3632_1_668 ec57982_3632_1_678)

private theorem ec57982_3632_1_691 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) ec57982_3632_1_668 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) ec57982_3632_1_678 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_668 ec57982_3632_1_678) (Bool.or Bool.true Bool.false) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_655 M Iy A ec57982_3632_1_668 ec57982_3632_1_678 Bool.true Bool.false

private theorem ec57982_3632_1_692 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32304) ec57982_3632_1_235 (ec57982_3632_1_627 M Iy A) ec57982_3632_1_230 (ec57982_3632_1_619 M Iy A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_629 M Iy A ec57982_3632_1_230 (ec57982_3632_1_340 A) (ec57982_3632_1_619 M Iy A) (ec57982_3632_1_685 M Iy A)

private theorem ec57982_3632_1_693 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT (ec57982_3632_1_418 M A) (ec57982_3632_1_467 M Iy A) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_3632_1_467 M Iy A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_3632_1_418 M A) (ec57982_3632_1_467 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12) ec57982_3632_1_40 (ec57982_3632_1_511 M A) ec57982_3632_1_231 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_3632_1_418 M A) (nat_lit 0) ec57982_3632_1_98 (ec57982_3632_1_521 M A) (ec57982_3632_1_603 M A) (nat_lit 0) ((by decide +kernel)) Bool.false (ec57982_3632_1_535 M A Bool.false Bool.false (ec57982_3632_1_528 M A Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec57982_3632_1_519 M A) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_3632_1_370 M A) (nat_lit 0) ec57982_3632_1_88 (ec57982_3632_1_522 M A) (ec57982_3632_1_616 M A) (ec57982_3632_1_472 M A))) (ec57982_3632_1_681 M A)))

private theorem ec57982_3632_1_694 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A) ec57982_3632_1_245 (ec57982_3632_1_643 M Iy A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_649 M Iy A ec57982_3632_1_245 (ec57982_3632_1_340 A) (ec57982_3632_1_643 M Iy A) (ec57982_3632_1_688 M Iy A)

private theorem ec57982_3632_1_695 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32304) ec57982_3632_1_235 (ec57982_3632_1_627 M Iy A) ec57982_3632_1_225 (ec57982_3632_1_615 M Iy A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_629 M Iy A ec57982_3632_1_225 (ec57982_3632_1_191 M) (ec57982_3632_1_615 M Iy A) (ec57982_3632_1_692 M Iy A)

private theorem ec57982_3632_1_696 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A) ec57982_3632_1_236 (ec57982_3632_1_625 M Iy A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_649 M Iy A ec57982_3632_1_236 (ec57982_3632_1_191 M) (ec57982_3632_1_625 M Iy A) (ec57982_3632_1_694 M Iy A)

private theorem ec57982_3632_1_697 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32304) ec57982_3632_1_235 (ec57982_3632_1_627 M Iy A) ec57982_3632_1_224 (ec57982_3632_1_612 M Iy A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_629 M Iy A ec57982_3632_1_224 (ec57982_3632_1_381 M A) (ec57982_3632_1_612 M Iy A) (ec57982_3632_1_695 M Iy A)

private theorem ec57982_3632_1_698 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32304) ec57982_3632_1_235 (ec57982_3632_1_627 M Iy A) ec57982_3632_1_214 (ec57982_3632_1_609 M Iy A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_629 M Iy A ec57982_3632_1_214 (ec57982_3632_1_190 M) (ec57982_3632_1_609 M Iy A) (ec57982_3632_1_697 M Iy A)

private theorem ec57982_3632_1_699 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A)) (ec57982_3632_1_381 M A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_266 ec57982_3632_1_234) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_653 M Iy A ec57982_3632_1_234 (ec57982_3632_1_381 M A) (ec57982_3632_1_620 M Iy A) (ec57982_3632_1_696 M Iy A)

private theorem ec57982_3632_1_700 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec57982_3632_1_381 M A)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3632_1_266 ec57982_3632_1_234) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_652 M Iy A ec57982_3632_1_234 (ec57982_3632_1_381 M A) (ec57982_3632_1_620 M Iy A) (ec57982_3632_1_696 M Iy A)

private theorem ec57982_3632_1_701 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A) ec57982_3632_1_234 (ec57982_3632_1_620 M Iy A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_649 M Iy A ec57982_3632_1_234 (ec57982_3632_1_381 M A) (ec57982_3632_1_620 M Iy A) (ec57982_3632_1_696 M Iy A)

private theorem ec57982_3632_1_702 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec57982_3632_1_467 M Iy A) (ec57982_3632_1_490 M Iy A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_593 M Iy A) (Nat.add ec57982_3632_1_202 ec57982_3632_1_226) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec57982_3632_1_593 M Iy A) (ec57982_3632_1_467 M Iy A) (ec57982_3632_1_490 M Iy A) ec57982_3632_1_202 ec57982_3632_1_226 (ec57982_3632_1_596 M Iy A ec57982_3632_1_116 (ec57982_3632_1_467 M Iy A) (ec57982_3632_1_573 M Iy A) (ec57982_3632_1_594 M Iy A)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec57982_3632_1_593 M Iy A) (ec57982_3632_1_393 M Iy A) (ec57982_3632_1_373 M A) ec57982_3632_1_153 ec57982_3632_1_163 (ec57982_3632_1_592 M Iy A (nat_lit 1) (ec57982_3632_1_393 M Iy A) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36)) (ec57982_3632_1_689 M Iy A)) (ec57982_3632_1_596 M Iy A ec57982_3632_1_2 (ec57982_3632_1_371 M A) (ec57982_3632_1_406 M Iy A) (ec57982_3632_1_686 M Iy A)))

private theorem ec57982_3632_1_703 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_632 M Iy A) (ec57982_3632_1_31 M) ec57982_3632_1_383 → @Eq Real (ec57982_3632_1_190 M) (ec57982_3632_1_31 M) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add ec57982_3632_1_349 ec57982_3632_1_383) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_633 M Iy A (ec57982_3632_1_190 M) (ec57982_3632_1_31 M) ec57982_3632_1_349 ec57982_3632_1_383 (ec57982_3632_1_628 M Iy A ec57982_3632_1_214 (ec57982_3632_1_190 M) (ec57982_3632_1_609 M Iy A) (ec57982_3632_1_697 M Iy A))

private theorem ec57982_3632_1_704 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_632 M Iy A) (ec57982_3632_1_287 A) ec57982_3632_1_339 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_632 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_3632_1_190 M) (ec57982_3632_1_287 A)) (Nat.add ec57982_3632_1_348 ec57982_3632_1_339) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_642 M Iy A (ec57982_3632_1_190 M) (ec57982_3632_1_287 A) ec57982_3632_1_348 ec57982_3632_1_339 (ec57982_3632_1_631 M Iy A ec57982_3632_1_214 (ec57982_3632_1_190 M) (ec57982_3632_1_609 M Iy A) (ec57982_3632_1_697 M Iy A))

private theorem ec57982_3632_1_705 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_651 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec57982_3632_1_26) ec57982_3632_1_338 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_651 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_3632_1_381 M A) ec57982_3632_1_26)) (Nat.add ec57982_3632_1_392 ec57982_3632_1_338) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_659 M Iy A (ec57982_3632_1_381 M A) ec57982_3632_1_26 ec57982_3632_1_392 ec57982_3632_1_338 (ec57982_3632_1_700 M Iy A)

private theorem ec57982_3632_1_706 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32304) ec57982_3632_1_235 (ec57982_3632_1_627 M Iy A)) (ec57982_3632_1_471 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_235 ec57982_3632_1_207) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_631 M Iy A ec57982_3632_1_207 (ec57982_3632_1_471 M Iy A) (ec57982_3632_1_590 M A) (ec57982_3632_1_698 M Iy A)

private theorem ec57982_3632_1_707 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32304) ec57982_3632_1_235 (ec57982_3632_1_627 M Iy A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec57982_3632_1_471 M Iy A)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3632_1_235 ec57982_3632_1_207) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_628 M Iy A ec57982_3632_1_207 (ec57982_3632_1_471 M Iy A) (ec57982_3632_1_590 M A) (ec57982_3632_1_698 M Iy A)

private theorem ec57982_3632_1_708 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32304) ec57982_3632_1_235 (ec57982_3632_1_627 M Iy A) ec57982_3632_1_207 (ec57982_3632_1_590 M A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_629 M Iy A ec57982_3632_1_207 (ec57982_3632_1_471 M Iy A) (ec57982_3632_1_590 M A) (ec57982_3632_1_698 M Iy A)

private theorem ec57982_3632_1_709 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec57982_3632_1_191 M) (ec57982_3632_1_39 M) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add ec57982_3632_1_382 ec57982_3632_1_364) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_637 M Iy A (ec57982_3632_1_39 M) (ec57982_3632_1_191 M) ec57982_3632_1_382 ec57982_3632_1_364 (ec57982_3632_1_638 M Iy A (ec57982_3632_1_9 M) ec57982_3632_1_380 (nat_lit 10) (ec57982_3632_1_628 M Iy A ec57982_3632_1_233 (ec57982_3632_1_9 M) (ec57982_3632_1_624 M Iy A) (ec57982_3632_1_630 M Iy A))) (ec57982_3632_1_631 M Iy A ec57982_3632_1_225 (ec57982_3632_1_191 M) (ec57982_3632_1_615 M Iy A) (ec57982_3632_1_692 M Iy A))

private theorem ec57982_3632_1_710 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add ec57982_3632_1_382 ec57982_3632_1_364) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_709 M Iy A (ec57982_3632_1_147 M)

private theorem ec57982_3632_1_711 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_593 M Iy A) (Nat.add ec57982_3632_1_202 ec57982_3632_1_226) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_702 M Iy A (ec57982_3632_1_667 M Iy A)

private theorem ec57982_3632_1_712 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A) ec57982_3632_1_229 (ec57982_3632_1_617 M Iy A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_649 M Iy A ec57982_3632_1_229 (ec57982_3632_1_190 M) (ec57982_3632_1_617 M Iy A) (ec57982_3632_1_701 M Iy A)

private theorem ec57982_3632_1_713 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A)) (ec57982_3632_1_190 M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_266 ec57982_3632_1_229) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_653 M Iy A ec57982_3632_1_229 (ec57982_3632_1_190 M) (ec57982_3632_1_617 M Iy A) (ec57982_3632_1_701 M Iy A)

private theorem ec57982_3632_1_714 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec57982_3632_1_190 M)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3632_1_266 ec57982_3632_1_229) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_652 M Iy A ec57982_3632_1_229 (ec57982_3632_1_190 M) (ec57982_3632_1_617 M Iy A) (ec57982_3632_1_701 M Iy A)

private theorem ec57982_3632_1_715 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_593 M Iy A) (Nat.mul (Nat.succ (nat_lit 1)) ec57982_3632_1_320) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_600 M Iy A ec57982_3632_1_320 Bool.false (nat_lit 1) (ec57982_3632_1_711 M Iy A)

private theorem ec57982_3632_1_716 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_632 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_3632_1_191 M) (ec57982_3632_1_340 A))) (Nat.add ec57982_3632_1_362 ec57982_3632_1_369) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_636 M Iy A (ec57982_3632_1_191 M) (ec57982_3632_1_340 A) ec57982_3632_1_362 ec57982_3632_1_369 (ec57982_3632_1_628 M Iy A ec57982_3632_1_225 (ec57982_3632_1_191 M) (ec57982_3632_1_615 M Iy A) (ec57982_3632_1_692 M Iy A)) (ec57982_3632_1_628 M Iy A ec57982_3632_1_230 (ec57982_3632_1_340 A) (ec57982_3632_1_619 M Iy A) (ec57982_3632_1_685 M Iy A))

private theorem ec57982_3632_1_717 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.mul (Nat.succ (nat_lit 31)) ec57982_3632_1_483) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_641 M Iy A ec57982_3632_1_483 Bool.false (nat_lit 31) (ec57982_3632_1_710 M Iy A)

private theorem ec57982_3632_1_718 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_632 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_3632_1_376 M A) ec57982_3632_1_208) ec57982_3632_1_411 → @LE.le Real Real.instLE (ec57982_3632_1_471 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_3632_1_376 M A) ec57982_3632_1_208) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add ec57982_3632_1_342 ec57982_3632_1_411) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_634 M Iy A (ec57982_3632_1_471 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_3632_1_376 M A) ec57982_3632_1_208) ec57982_3632_1_342 ec57982_3632_1_411 (ec57982_3632_1_707 M Iy A)

private theorem ec57982_3632_1_719 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_593 M Iy A) ec57982_3632_1_347 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_593 M Iy A) (Nat.add ec57982_3632_1_329 ec57982_3632_1_347) (Bool.or Bool.false Bool.true) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_601 M Iy A ec57982_3632_1_329 ec57982_3632_1_347 Bool.false Bool.true (ec57982_3632_1_715 M Iy A)

private theorem ec57982_3632_1_720 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32304) ec57982_3632_1_235 (ec57982_3632_1_627 M Iy A)) (ec57982_3632_1_287 A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_235 ec57982_3632_1_197) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_631 M Iy A ec57982_3632_1_197 (ec57982_3632_1_287 A) (ec57982_3632_1_583 M A) (ec57982_3632_1_708 M Iy A)

private theorem ec57982_3632_1_721 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32304) ec57982_3632_1_235 (ec57982_3632_1_627 M Iy A) ec57982_3632_1_197 (ec57982_3632_1_583 M A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_629 M Iy A ec57982_3632_1_197 (ec57982_3632_1_287 A) (ec57982_3632_1_583 M A) (ec57982_3632_1_708 M Iy A)

private theorem ec57982_3632_1_722 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32304) ec57982_3632_1_235 (ec57982_3632_1_627 M Iy A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec57982_3632_1_287 A)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3632_1_235 ec57982_3632_1_197) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_628 M Iy A ec57982_3632_1_197 (ec57982_3632_1_287 A) (ec57982_3632_1_583 M A) (ec57982_3632_1_708 M Iy A)

private theorem ec57982_3632_1_723 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_651 M Iy A) (ec57982_3632_1_31 M) ec57982_3632_1_409 → @Eq Real (ec57982_3632_1_190 M) (ec57982_3632_1_31 M) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_387 ec57982_3632_1_409) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_658 M Iy A (ec57982_3632_1_190 M) (ec57982_3632_1_31 M) ec57982_3632_1_387 ec57982_3632_1_409 (ec57982_3632_1_714 M Iy A)

private theorem ec57982_3632_1_724 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_651 M Iy A) (ec57982_3632_1_327 Iy A) ec57982_3632_1_294 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_651 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_3632_1_190 M) (ec57982_3632_1_327 Iy A)) (Nat.add ec57982_3632_1_388 ec57982_3632_1_294) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_662 M Iy A (ec57982_3632_1_190 M) (ec57982_3632_1_327 Iy A) ec57982_3632_1_388 ec57982_3632_1_294 (ec57982_3632_1_713 M Iy A)

private theorem ec57982_3632_1_725 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_632 M Iy A) (ec57982_3632_1_381 M A) ec57982_3632_1_358 → @Eq Real (ec57982_3632_1_381 M A) (ec57982_3632_1_397 M A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add ec57982_3632_1_479 ec57982_3632_1_358) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_637 M Iy A (ec57982_3632_1_397 M A) (ec57982_3632_1_381 M A) ec57982_3632_1_479 ec57982_3632_1_358 (ec57982_3632_1_716 M Iy A)

private theorem ec57982_3632_1_726 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec57982_3632_1_471 M Iy A)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3632_1_266 ec57982_3632_1_227) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_652 M Iy A ec57982_3632_1_227 (ec57982_3632_1_471 M Iy A) (ec57982_3632_1_610 M Iy A) (ec57982_3632_1_712 M Iy A)

private theorem ec57982_3632_1_727 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A)) (ec57982_3632_1_471 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_266 ec57982_3632_1_227) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_653 M Iy A ec57982_3632_1_227 (ec57982_3632_1_471 M Iy A) (ec57982_3632_1_610 M Iy A) (ec57982_3632_1_712 M Iy A)

private theorem ec57982_3632_1_728 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A) ec57982_3632_1_227 (ec57982_3632_1_610 M Iy A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_649 M Iy A ec57982_3632_1_227 (ec57982_3632_1_471 M Iy A) (ec57982_3632_1_610 M Iy A) (ec57982_3632_1_712 M Iy A)

private theorem ec57982_3632_1_729 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec57982_3632_1_191 M) (ec57982_3632_1_39 M) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_410 ec57982_3632_1_395) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_661 M Iy A (ec57982_3632_1_39 M) (ec57982_3632_1_191 M) ec57982_3632_1_410 ec57982_3632_1_395 (ec57982_3632_1_660 M Iy A (ec57982_3632_1_9 M) ec57982_3632_1_404 (nat_lit 10) (ec57982_3632_1_652 M Iy A ec57982_3632_1_258 (ec57982_3632_1_9 M) (ec57982_3632_1_645 M Iy A) (ec57982_3632_1_650 M Iy A))) (ec57982_3632_1_653 M Iy A ec57982_3632_1_236 (ec57982_3632_1_191 M) (ec57982_3632_1_625 M Iy A) (ec57982_3632_1_694 M Iy A))

private theorem ec57982_3632_1_730 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_410 ec57982_3632_1_395) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_729 M Iy A (ec57982_3632_1_147 M)

private theorem ec57982_3632_1_731 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_632 M Iy A) (ec57982_3632_1_304 A) ec57982_3632_1_330 → @Eq Real (ec57982_3632_1_304 A) (ec57982_3632_1_287 A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add ec57982_3632_1_341 ec57982_3632_1_330) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_637 M Iy A (ec57982_3632_1_287 A) (ec57982_3632_1_304 A) ec57982_3632_1_341 ec57982_3632_1_330 (ec57982_3632_1_722 M Iy A)

private theorem ec57982_3632_1_732 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32304) ec57982_3632_1_235 (ec57982_3632_1_627 M Iy A) ec57982_3632_1_188 (ec57982_3632_1_574 M A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_629 M Iy A ec57982_3632_1_188 (ec57982_3632_1_304 A) (ec57982_3632_1_574 M A) (ec57982_3632_1_721 M Iy A)

private theorem ec57982_3632_1_733 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32304) ec57982_3632_1_235 (ec57982_3632_1_627 M Iy A)) (ec57982_3632_1_304 A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_235 ec57982_3632_1_188) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_631 M Iy A ec57982_3632_1_188 (ec57982_3632_1_304 A) (ec57982_3632_1_574 M A) (ec57982_3632_1_721 M Iy A)

private theorem ec57982_3632_1_734 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32304) ec57982_3632_1_235 (ec57982_3632_1_627 M Iy A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec57982_3632_1_304 A)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3632_1_235 ec57982_3632_1_188) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_628 M Iy A ec57982_3632_1_188 (ec57982_3632_1_304 A) (ec57982_3632_1_574 M A) (ec57982_3632_1_721 M Iy A)

private theorem ec57982_3632_1_735 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec57982_3632_1_190 M) (ec57982_3632_1_31 M) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add ec57982_3632_1_349 ec57982_3632_1_383) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_703 M Iy A (ec57982_3632_1_639 M Iy A (ec57982_3632_1_9 M) ec57982_3632_1_374 (nat_lit 2) (ec57982_3632_1_684 M Iy A))

private theorem ec57982_3632_1_736 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add ec57982_3632_1_349 ec57982_3632_1_383) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_735 M Iy A (ec57982_3632_1_148 M)

private theorem ec57982_3632_1_737 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_651 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_3632_1_191 M) (ec57982_3632_1_340 A))) (Nat.add ec57982_3632_1_394 ec57982_3632_1_401) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_659 M Iy A (ec57982_3632_1_191 M) (ec57982_3632_1_340 A) ec57982_3632_1_394 ec57982_3632_1_401 (ec57982_3632_1_652 M Iy A ec57982_3632_1_236 (ec57982_3632_1_191 M) (ec57982_3632_1_625 M Iy A) (ec57982_3632_1_694 M Iy A)) (ec57982_3632_1_652 M Iy A ec57982_3632_1_245 (ec57982_3632_1_340 A) (ec57982_3632_1_643 M Iy A) (ec57982_3632_1_688 M Iy A))

private theorem ec57982_3632_1_738 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.mul (Nat.succ (nat_lit 255)) ec57982_3632_1_505) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_657 M Iy A ec57982_3632_1_505 Bool.false (nat_lit 255) (ec57982_3632_1_730 M Iy A)

private theorem ec57982_3632_1_739 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_651 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_3632_1_398 M Iy A) ec57982_3632_1_208) ec57982_3632_1_426 → @LE.le Real Real.instLE (ec57982_3632_1_471 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_3632_1_398 M Iy A) ec57982_3632_1_208) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_385 ec57982_3632_1_426) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_654 M Iy A (ec57982_3632_1_471 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_3632_1_398 M Iy A) ec57982_3632_1_208) ec57982_3632_1_385 ec57982_3632_1_426 (ec57982_3632_1_726 M Iy A)

private theorem ec57982_3632_1_740 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_632 M Iy A) (ec57982_3632_1_340 A) ec57982_3632_1_366 → @LE.le Real Real.instLE (ec57982_3632_1_304 A) (ec57982_3632_1_340 A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add ec57982_3632_1_333 ec57982_3632_1_366) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_634 M Iy A (ec57982_3632_1_304 A) (ec57982_3632_1_340 A) ec57982_3632_1_333 ec57982_3632_1_366 (ec57982_3632_1_734 M Iy A)

private theorem ec57982_3632_1_741 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32304) ec57982_3632_1_235 (ec57982_3632_1_627 M Iy A)) ec57982_3632_1_28 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_235 ec57982_3632_1_171) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_631 M Iy A ec57982_3632_1_171 ec57982_3632_1_28 (ec57982_3632_1_567 M A) (ec57982_3632_1_732 M Iy A)

private theorem ec57982_3632_1_742 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32304) ec57982_3632_1_235 (ec57982_3632_1_627 M Iy A) ec57982_3632_1_171 (ec57982_3632_1_567 M A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_629 M Iy A ec57982_3632_1_171 ec57982_3632_1_28 (ec57982_3632_1_567 M A) (ec57982_3632_1_732 M Iy A)

private theorem ec57982_3632_1_743 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32304) ec57982_3632_1_235 (ec57982_3632_1_627 M Iy A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec57982_3632_1_28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3632_1_235 ec57982_3632_1_171) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_628 M Iy A ec57982_3632_1_171 ec57982_3632_1_28 (ec57982_3632_1_567 M A) (ec57982_3632_1_732 M Iy A)

private theorem ec57982_3632_1_744 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec57982_3632_1_286 A)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3632_1_266 ec57982_3632_1_222) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_652 M Iy A ec57982_3632_1_222 (ec57982_3632_1_286 A) (ec57982_3632_1_607 M Iy A) (ec57982_3632_1_728 M Iy A)

private theorem ec57982_3632_1_745 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A)) (ec57982_3632_1_286 A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_266 ec57982_3632_1_222) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_653 M Iy A ec57982_3632_1_222 (ec57982_3632_1_286 A) (ec57982_3632_1_607 M Iy A) (ec57982_3632_1_728 M Iy A)

private theorem ec57982_3632_1_746 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A) ec57982_3632_1_222 (ec57982_3632_1_607 M Iy A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_649 M Iy A ec57982_3632_1_222 (ec57982_3632_1_286 A) (ec57982_3632_1_607 M Iy A) (ec57982_3632_1_728 M Iy A)

private theorem ec57982_3632_1_747 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.mul (Nat.succ (nat_lit 31)) ec57982_3632_1_478) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_641 M Iy A ec57982_3632_1_478 Bool.false (nat_lit 31) (ec57982_3632_1_736 M Iy A)

private theorem ec57982_3632_1_748 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_651 M Iy A) (ec57982_3632_1_381 M A) ec57982_3632_1_391 → @Eq Real (ec57982_3632_1_381 M A) (ec57982_3632_1_397 M A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_500 ec57982_3632_1_391) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_661 M Iy A (ec57982_3632_1_397 M A) (ec57982_3632_1_381 M A) ec57982_3632_1_500 ec57982_3632_1_391 (ec57982_3632_1_737 M Iy A)

private theorem ec57982_3632_1_749 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_632 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec57982_3632_1_28)) (Nat.mul (nat_lit 3) ec57982_3632_1_328) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_638 M Iy A ec57982_3632_1_28 ec57982_3632_1_328 (nat_lit 3) (ec57982_3632_1_743 M Iy A)

private theorem ec57982_3632_1_750 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_632 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec57982_3632_1_28) (Nat.mul (nat_lit 256) ec57982_3632_1_324) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_639 M Iy A ec57982_3632_1_28 ec57982_3632_1_324 (nat_lit 256) (ec57982_3632_1_741 M Iy A)

private theorem ec57982_3632_1_751 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32304) ec57982_3632_1_235 (ec57982_3632_1_627 M Iy A) ec57982_3632_1_166 (ec57982_3632_1_557 M A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_629 M Iy A ec57982_3632_1_166 ec57982_3632_1_25 (ec57982_3632_1_557 M A) (ec57982_3632_1_742 M Iy A)

private theorem ec57982_3632_1_752 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32304) ec57982_3632_1_235 (ec57982_3632_1_627 M Iy A)) ec57982_3632_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_235 ec57982_3632_1_166) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_631 M Iy A ec57982_3632_1_166 ec57982_3632_1_25 (ec57982_3632_1_557 M A) (ec57982_3632_1_742 M Iy A)

private theorem ec57982_3632_1_753 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32304) ec57982_3632_1_235 (ec57982_3632_1_627 M Iy A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec57982_3632_1_25) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3632_1_235 ec57982_3632_1_166) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_628 M Iy A ec57982_3632_1_166 ec57982_3632_1_25 (ec57982_3632_1_557 M A) (ec57982_3632_1_742 M Iy A)

private theorem ec57982_3632_1_754 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_651 M Iy A) (ec57982_3632_1_305 A) ec57982_3632_1_367 → @Eq Real (ec57982_3632_1_305 A) (ec57982_3632_1_286 A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_375 ec57982_3632_1_367) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_661 M Iy A (ec57982_3632_1_286 A) (ec57982_3632_1_305 A) ec57982_3632_1_375 ec57982_3632_1_367 (ec57982_3632_1_744 M Iy A)

private theorem ec57982_3632_1_755 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) ec57982_3632_1_486 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add ec57982_3632_1_481 ec57982_3632_1_486) (Bool.or Bool.false Bool.false) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_635 M Iy A ec57982_3632_1_481 ec57982_3632_1_486 Bool.false Bool.false (ec57982_3632_1_747 M Iy A)

private theorem ec57982_3632_1_756 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec57982_3632_1_305 A)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3632_1_266 ec57982_3632_1_215) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_652 M Iy A ec57982_3632_1_215 (ec57982_3632_1_305 A) (ec57982_3632_1_591 M Iy A) (ec57982_3632_1_746 M Iy A)

private theorem ec57982_3632_1_757 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A) ec57982_3632_1_215 (ec57982_3632_1_591 M Iy A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_649 M Iy A ec57982_3632_1_215 (ec57982_3632_1_305 A) (ec57982_3632_1_591 M Iy A) (ec57982_3632_1_746 M Iy A)

private theorem ec57982_3632_1_758 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A)) (ec57982_3632_1_305 A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_266 ec57982_3632_1_215) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_653 M Iy A ec57982_3632_1_215 (ec57982_3632_1_305 A) (ec57982_3632_1_591 M Iy A) (ec57982_3632_1_746 M Iy A)

private theorem ec57982_3632_1_759 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_632 M Iy A) ec57982_3632_1_25 ec57982_3632_1_317 → @Eq Real ec57982_3632_1_25 ec57982_3632_1_47 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add ec57982_3632_1_335 ec57982_3632_1_317) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_637 M Iy A ec57982_3632_1_47 ec57982_3632_1_25 ec57982_3632_1_335 ec57982_3632_1_317 (ec57982_3632_1_749 M Iy A)

private theorem ec57982_3632_1_760 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec57982_3632_1_190 M) (ec57982_3632_1_31 M) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_387 ec57982_3632_1_409) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_723 M Iy A (ec57982_3632_1_663 M Iy A (ec57982_3632_1_9 M) ec57982_3632_1_408 (nat_lit 2) (ec57982_3632_1_687 M Iy A))

private theorem ec57982_3632_1_761 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_387 ec57982_3632_1_409) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_760 M Iy A (ec57982_3632_1_148 M)

private theorem ec57982_3632_1_762 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32304) ec57982_3632_1_235 (ec57982_3632_1_627 M Iy A) ec57982_3632_1_154 (ec57982_3632_1_554 M A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_629 M Iy A ec57982_3632_1_154 ec57982_3632_1_26 (ec57982_3632_1_554 M A) (ec57982_3632_1_751 M Iy A)

private theorem ec57982_3632_1_763 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32304) ec57982_3632_1_235 (ec57982_3632_1_627 M Iy A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec57982_3632_1_26) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3632_1_235 ec57982_3632_1_154) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_628 M Iy A ec57982_3632_1_154 ec57982_3632_1_26 (ec57982_3632_1_554 M A) (ec57982_3632_1_751 M Iy A)

private theorem ec57982_3632_1_764 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32304) ec57982_3632_1_235 (ec57982_3632_1_627 M Iy A)) ec57982_3632_1_26 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_235 ec57982_3632_1_154) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_631 M Iy A ec57982_3632_1_154 ec57982_3632_1_26 (ec57982_3632_1_554 M A) (ec57982_3632_1_751 M Iy A)

private theorem ec57982_3632_1_765 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_651 M Iy A) (ec57982_3632_1_340 A) ec57982_3632_1_400 → @LE.le Real Real.instLE (ec57982_3632_1_305 A) (ec57982_3632_1_340 A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_368 ec57982_3632_1_400) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_654 M Iy A (ec57982_3632_1_305 A) (ec57982_3632_1_340 A) ec57982_3632_1_368 ec57982_3632_1_400 (ec57982_3632_1_756 M Iy A)

private theorem ec57982_3632_1_766 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A)) (ec57982_3632_1_27 Iy) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_266 ec57982_3632_1_209) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_653 M Iy A ec57982_3632_1_209 (ec57982_3632_1_27 Iy) (ec57982_3632_1_587 M Iy A) (ec57982_3632_1_757 M Iy A)

private theorem ec57982_3632_1_767 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec57982_3632_1_27 Iy)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3632_1_266 ec57982_3632_1_209) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_652 M Iy A ec57982_3632_1_209 (ec57982_3632_1_27 Iy) (ec57982_3632_1_587 M Iy A) (ec57982_3632_1_757 M Iy A)

private theorem ec57982_3632_1_768 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A) ec57982_3632_1_209 (ec57982_3632_1_587 M Iy A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_649 M Iy A ec57982_3632_1_209 (ec57982_3632_1_27 Iy) (ec57982_3632_1_587 M Iy A) (ec57982_3632_1_757 M Iy A)

private theorem ec57982_3632_1_769 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_632 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec57982_3632_1_26)) (Nat.mul (nat_lit 3) ec57982_3632_1_310) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_638 M Iy A ec57982_3632_1_26 ec57982_3632_1_310 (nat_lit 3) (ec57982_3632_1_763 M Iy A)

private theorem ec57982_3632_1_770 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32304) ec57982_3632_1_235 (ec57982_3632_1_627 M Iy A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec57982_3632_1_22) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3632_1_235 ec57982_3632_1_130) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_628 M Iy A ec57982_3632_1_130 ec57982_3632_1_22 (ec57982_3632_1_551 M A) (ec57982_3632_1_762 M Iy A)

private theorem ec57982_3632_1_771 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32304) ec57982_3632_1_235 (ec57982_3632_1_627 M Iy A) ec57982_3632_1_130 (ec57982_3632_1_551 M A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_629 M Iy A ec57982_3632_1_130 ec57982_3632_1_22 (ec57982_3632_1_551 M A) (ec57982_3632_1_762 M Iy A)

private theorem ec57982_3632_1_772 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32304) ec57982_3632_1_235 (ec57982_3632_1_627 M Iy A)) ec57982_3632_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_235 ec57982_3632_1_130) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_631 M Iy A ec57982_3632_1_130 ec57982_3632_1_22 (ec57982_3632_1_551 M A) (ec57982_3632_1_762 M Iy A)

private theorem ec57982_3632_1_773 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.mul (Nat.succ (nat_lit 255)) ec57982_3632_1_502) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_657 M Iy A ec57982_3632_1_502 Bool.false (nat_lit 255) (ec57982_3632_1_761 M Iy A)

private theorem ec57982_3632_1_774 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_632 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec57982_3632_1_25) ec57982_3632_1_321 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_632 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec57982_3632_1_48 ec57982_3632_1_25)) (Nat.add ec57982_3632_1_316 ec57982_3632_1_321) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_636 M Iy A ec57982_3632_1_48 ec57982_3632_1_25 ec57982_3632_1_316 ec57982_3632_1_321 (ec57982_3632_1_769 M Iy A)

private theorem ec57982_3632_1_775 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (ec57982_3632_1_304 A) (ec57982_3632_1_340 A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add ec57982_3632_1_333 ec57982_3632_1_366) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_740 M Iy A (ec57982_3632_1_631 M Iy A ec57982_3632_1_230 (ec57982_3632_1_340 A) (ec57982_3632_1_619 M Iy A) (ec57982_3632_1_685 M Iy A))

private theorem ec57982_3632_1_776 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_651 M Iy A) (ec57982_3632_1_93 Iy) ec57982_3632_1_353 → @Eq Real (ec57982_3632_1_93 Iy) (ec57982_3632_1_27 Iy) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_363 ec57982_3632_1_353) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_661 M Iy A (ec57982_3632_1_27 Iy) (ec57982_3632_1_93 Iy) ec57982_3632_1_363 ec57982_3632_1_353 (ec57982_3632_1_767 M Iy A)

private theorem ec57982_3632_1_777 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_651 M Iy A) (ec57982_3632_1_286 A) ec57982_3632_1_378 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_651 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_3632_1_27 Iy) (ec57982_3632_1_286 A)) (Nat.add ec57982_3632_1_361 ec57982_3632_1_378) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_662 M Iy A (ec57982_3632_1_27 Iy) (ec57982_3632_1_286 A) ec57982_3632_1_361 ec57982_3632_1_378 (ec57982_3632_1_766 M Iy A)

private theorem ec57982_3632_1_778 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_632 M Iy A) ec57982_3632_1_194 ec57982_3632_1_285 → @Eq Real ec57982_3632_1_194 ec57982_3632_1_22 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add ec57982_3632_1_303 ec57982_3632_1_285) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_637 M Iy A ec57982_3632_1_22 ec57982_3632_1_194 ec57982_3632_1_303 ec57982_3632_1_285 (ec57982_3632_1_770 M Iy A)

private theorem ec57982_3632_1_779 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32304) ec57982_3632_1_235 (ec57982_3632_1_627 M Iy A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec57982_3632_1_421 M A)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3632_1_235 ec57982_3632_1_117) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_628 M Iy A ec57982_3632_1_117 (ec57982_3632_1_421 M A) (ec57982_3632_1_488 M A) (ec57982_3632_1_771 M Iy A)

private theorem ec57982_3632_1_780 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32304) ec57982_3632_1_235 (ec57982_3632_1_627 M Iy A)) (ec57982_3632_1_421 M A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_235 ec57982_3632_1_117) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_631 M Iy A ec57982_3632_1_117 (ec57982_3632_1_421 M A) (ec57982_3632_1_488 M A) (ec57982_3632_1_771 M Iy A)

private theorem ec57982_3632_1_781 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32304) ec57982_3632_1_235 (ec57982_3632_1_627 M Iy A) ec57982_3632_1_117 (ec57982_3632_1_488 M A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_629 M Iy A ec57982_3632_1_117 (ec57982_3632_1_421 M A) (ec57982_3632_1_488 M A) (ec57982_3632_1_771 M Iy A)

private theorem ec57982_3632_1_782 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A)) (ec57982_3632_1_93 Iy) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_266 ec57982_3632_1_196) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_653 M Iy A ec57982_3632_1_196 (ec57982_3632_1_93 Iy) (ec57982_3632_1_584 M Iy A) (ec57982_3632_1_768 M Iy A)

private theorem ec57982_3632_1_783 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A) ec57982_3632_1_196 (ec57982_3632_1_584 M Iy A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_649 M Iy A ec57982_3632_1_196 (ec57982_3632_1_93 Iy) (ec57982_3632_1_584 M Iy A) (ec57982_3632_1_768 M Iy A)

private theorem ec57982_3632_1_784 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec57982_3632_1_93 Iy)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3632_1_266 ec57982_3632_1_196) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_652 M Iy A ec57982_3632_1_196 (ec57982_3632_1_93 Iy) (ec57982_3632_1_584 M Iy A) (ec57982_3632_1_768 M Iy A)

private theorem ec57982_3632_1_785 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) ec57982_3632_1_508 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_504 ec57982_3632_1_508) (Bool.or Bool.false Bool.false) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_655 M Iy A ec57982_3632_1_504 ec57982_3632_1_508 Bool.false Bool.false (ec57982_3632_1_773 M Iy A)

private theorem ec57982_3632_1_786 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32304) ec57982_3632_1_235 (ec57982_3632_1_627 M Iy A) ec57982_3632_1_66 (ec57982_3632_1_454 M A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_629 M Iy A ec57982_3632_1_66 ec57982_3632_1_194 (ec57982_3632_1_454 M A) (ec57982_3632_1_781 M Iy A)

private theorem ec57982_3632_1_787 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32304) ec57982_3632_1_235 (ec57982_3632_1_627 M Iy A)) ec57982_3632_1_194 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_235 ec57982_3632_1_66) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_631 M Iy A ec57982_3632_1_66 ec57982_3632_1_194 (ec57982_3632_1_454 M A) (ec57982_3632_1_781 M Iy A)

private theorem ec57982_3632_1_788 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32304) ec57982_3632_1_235 (ec57982_3632_1_627 M Iy A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec57982_3632_1_194) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3632_1_235 ec57982_3632_1_66) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_628 M Iy A ec57982_3632_1_66 ec57982_3632_1_194 (ec57982_3632_1_454 M A) (ec57982_3632_1_781 M Iy A)

private theorem ec57982_3632_1_789 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_632 M Iy A) (ec57982_3632_1_471 M Iy A) ec57982_3632_1_344 → @LT.lt Real Real.instLT (ec57982_3632_1_421 M A) (ec57982_3632_1_471 M Iy A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add ec57982_3632_1_292 ec57982_3632_1_344) Bool.true :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_640 M Iy A (ec57982_3632_1_421 M A) (ec57982_3632_1_471 M Iy A) ec57982_3632_1_292 ec57982_3632_1_344 (ec57982_3632_1_779 M Iy A)

private theorem ec57982_3632_1_790 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_651 M Iy A) (ec57982_3632_1_9 M) ec57982_3632_1_408 → @LE.le Real Real.instLE (ec57982_3632_1_93 Iy) (ec57982_3632_1_9 M) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_355 ec57982_3632_1_408) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_654 M Iy A (ec57982_3632_1_93 Iy) (ec57982_3632_1_9 M) ec57982_3632_1_355 ec57982_3632_1_408 (ec57982_3632_1_784 M Iy A)

private theorem ec57982_3632_1_791 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec57982_3632_1_381 M A) (ec57982_3632_1_397 M A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add ec57982_3632_1_479 ec57982_3632_1_358) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_725 M Iy A (ec57982_3632_1_631 M Iy A ec57982_3632_1_224 (ec57982_3632_1_381 M A) (ec57982_3632_1_612 M Iy A) (ec57982_3632_1_695 M Iy A))

private theorem ec57982_3632_1_792 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A) ec57982_3632_1_177 (ec57982_3632_1_581 M Iy A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_649 M Iy A ec57982_3632_1_177 ec57982_3632_1_28 (ec57982_3632_1_581 M Iy A) (ec57982_3632_1_783 M Iy A)

private theorem ec57982_3632_1_793 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec57982_3632_1_28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3632_1_266 ec57982_3632_1_177) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_652 M Iy A ec57982_3632_1_177 ec57982_3632_1_28 (ec57982_3632_1_581 M Iy A) (ec57982_3632_1_783 M Iy A)

private theorem ec57982_3632_1_794 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A)) ec57982_3632_1_28 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_266 ec57982_3632_1_177) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_653 M Iy A ec57982_3632_1_177 ec57982_3632_1_28 (ec57982_3632_1_581 M Iy A) (ec57982_3632_1_783 M Iy A)

private theorem ec57982_3632_1_795 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32304) ec57982_3632_1_235 (ec57982_3632_1_627 M Iy A) ec57982_3632_1_35 ec57982_3632_1_243 :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_629 M Iy A ec57982_3632_1_35 (ec57982_3632_1_376 M A) ec57982_3632_1_243 (ec57982_3632_1_786 M Iy A)

private theorem ec57982_3632_1_796 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32304) ec57982_3632_1_235 (ec57982_3632_1_627 M Iy A)) (ec57982_3632_1_376 M A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_235 ec57982_3632_1_35) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_631 M Iy A ec57982_3632_1_35 (ec57982_3632_1_376 M A) ec57982_3632_1_243 (ec57982_3632_1_786 M Iy A)

private theorem ec57982_3632_1_797 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32304) ec57982_3632_1_235 (ec57982_3632_1_627 M Iy A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec57982_3632_1_376 M A)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3632_1_235 ec57982_3632_1_35) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_628 M Iy A ec57982_3632_1_35 (ec57982_3632_1_376 M A) ec57982_3632_1_243 (ec57982_3632_1_786 M Iy A)

private theorem ec57982_3632_1_798 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_632 M Iy A) (ec57982_3632_1_9 M) ec57982_3632_1_374 → @LE.le Real Real.instLE ec57982_3632_1_194 (ec57982_3632_1_9 M) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add ec57982_3632_1_281 ec57982_3632_1_374) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_634 M Iy A ec57982_3632_1_194 (ec57982_3632_1_9 M) ec57982_3632_1_281 ec57982_3632_1_374 (ec57982_3632_1_788 M Iy A)

private theorem ec57982_3632_1_799 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_651 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec57982_3632_1_28)) (Nat.mul (nat_lit 3) ec57982_3632_1_350) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_660 M Iy A ec57982_3632_1_28 ec57982_3632_1_350 (nat_lit 3) (ec57982_3632_1_793 M Iy A)

private theorem ec57982_3632_1_800 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_651 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec57982_3632_1_28) (Nat.mul (nat_lit 256) ec57982_3632_1_351) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_663 M Iy A ec57982_3632_1_28 ec57982_3632_1_351 (nat_lit 256) (ec57982_3632_1_794 M Iy A)

private theorem ec57982_3632_1_801 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32304) ec57982_3632_1_235 (ec57982_3632_1_627 M Iy A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec57982_3632_1_199) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3632_1_235 ec57982_3632_1_15) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_628 M Iy A ec57982_3632_1_15 ec57982_3632_1_199 ec57982_3632_1_133 (ec57982_3632_1_795 M Iy A)

private theorem ec57982_3632_1_802 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32304) ec57982_3632_1_235 (ec57982_3632_1_627 M Iy A)) ec57982_3632_1_199 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_235 ec57982_3632_1_15) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_631 M Iy A ec57982_3632_1_15 ec57982_3632_1_199 ec57982_3632_1_133 (ec57982_3632_1_795 M Iy A)

private theorem ec57982_3632_1_803 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32304) ec57982_3632_1_235 (ec57982_3632_1_627 M Iy A) ec57982_3632_1_15 ec57982_3632_1_133 :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_629 M Iy A ec57982_3632_1_15 ec57982_3632_1_199 ec57982_3632_1_133 (ec57982_3632_1_795 M Iy A)

private theorem ec57982_3632_1_804 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A)) ec57982_3632_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_266 ec57982_3632_1_170) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_653 M Iy A ec57982_3632_1_170 ec57982_3632_1_25 (ec57982_3632_1_579 M Iy A) (ec57982_3632_1_792 M Iy A)

private theorem ec57982_3632_1_805 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A) ec57982_3632_1_170 (ec57982_3632_1_579 M Iy A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_649 M Iy A ec57982_3632_1_170 ec57982_3632_1_25 (ec57982_3632_1_579 M Iy A) (ec57982_3632_1_792 M Iy A)

private theorem ec57982_3632_1_806 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec57982_3632_1_25) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3632_1_266 ec57982_3632_1_170) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_652 M Iy A ec57982_3632_1_170 ec57982_3632_1_25 (ec57982_3632_1_579 M Iy A) (ec57982_3632_1_792 M Iy A)

private theorem ec57982_3632_1_807 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_632 M Iy A) ec57982_3632_1_208 ec57982_3632_1_262 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_632 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_3632_1_376 M A) ec57982_3632_1_208) (Nat.add ec57982_3632_1_263 ec57982_3632_1_262) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_642 M Iy A (ec57982_3632_1_376 M A) ec57982_3632_1_208 ec57982_3632_1_263 ec57982_3632_1_262 (ec57982_3632_1_796 M Iy A)

private theorem ec57982_3632_1_808 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_632 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_3632_1_190 M) (ec57982_3632_1_287 A)) (Nat.add ec57982_3632_1_348 ec57982_3632_1_339) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_704 M Iy A (ec57982_3632_1_720 M Iy A)

private theorem ec57982_3632_1_809 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_632 M Iy A) (ec57982_3632_1_192 M (ec57982_3632_1_287 A)) ec57982_3632_1_461 → @Eq Real (ec57982_3632_1_376 M A) (ec57982_3632_1_192 M (ec57982_3632_1_287 A)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add ec57982_3632_1_265 ec57982_3632_1_461) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_633 M Iy A (ec57982_3632_1_376 M A) (ec57982_3632_1_192 M (ec57982_3632_1_287 A)) ec57982_3632_1_265 ec57982_3632_1_461 (ec57982_3632_1_797 M Iy A)

private theorem ec57982_3632_1_810 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (ec57982_3632_1_305 A) (ec57982_3632_1_340 A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_368 ec57982_3632_1_400) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_765 M Iy A (ec57982_3632_1_653 M Iy A ec57982_3632_1_245 (ec57982_3632_1_340 A) (ec57982_3632_1_643 M Iy A) (ec57982_3632_1_688 M Iy A))

private theorem ec57982_3632_1_811 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32304) ec57982_3632_1_235 (ec57982_3632_1_627 M Iy A)) ec57982_3632_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_235 (nat_lit 1)) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_631 M Iy A (nat_lit 1) ec57982_3632_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32304)) (ec57982_3632_1_803 M Iy A)

private theorem ec57982_3632_1_812 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32304) ec57982_3632_1_235 (ec57982_3632_1_627 M Iy A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec57982_3632_1_49) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3632_1_235 (nat_lit 1)) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_628 M Iy A (nat_lit 1) ec57982_3632_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32304)) (ec57982_3632_1_803 M Iy A)

private theorem ec57982_3632_1_813 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_651 M Iy A) ec57982_3632_1_25 ec57982_3632_1_346 → @Eq Real ec57982_3632_1_25 ec57982_3632_1_47 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_356 ec57982_3632_1_346) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_661 M Iy A ec57982_3632_1_47 ec57982_3632_1_25 ec57982_3632_1_356 ec57982_3632_1_346 (ec57982_3632_1_799 M Iy A)

private theorem ec57982_3632_1_814 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_632 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec57982_3632_1_199) (Nat.mul (nat_lit 1) ec57982_3632_1_260) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_639 M Iy A ec57982_3632_1_199 ec57982_3632_1_260 (nat_lit 1) (ec57982_3632_1_802 M Iy A)

private theorem ec57982_3632_1_815 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_632 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec57982_3632_1_199)) (Nat.mul (nat_lit 594) ec57982_3632_1_256) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_638 M Iy A ec57982_3632_1_199 ec57982_3632_1_256 (nat_lit 594) (ec57982_3632_1_801 M Iy A)

private theorem ec57982_3632_1_816 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_632 M Iy A) ec57982_3632_1_26 ec57982_3632_1_313 → @Eq Real ec57982_3632_1_26 ec57982_3632_1_199 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add ec57982_3632_1_256 ec57982_3632_1_313) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_637 M Iy A ec57982_3632_1_199 ec57982_3632_1_26 ec57982_3632_1_256 ec57982_3632_1_313 (ec57982_3632_1_801 M Iy A)

private theorem ec57982_3632_1_817 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A)) ec57982_3632_1_26 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_266 ec57982_3632_1_162) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_653 M Iy A ec57982_3632_1_162 ec57982_3632_1_26 (ec57982_3632_1_575 M Iy A) (ec57982_3632_1_805 M Iy A)

private theorem ec57982_3632_1_818 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A) ec57982_3632_1_162 (ec57982_3632_1_575 M Iy A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_649 M Iy A ec57982_3632_1_162 ec57982_3632_1_26 (ec57982_3632_1_575 M Iy A) (ec57982_3632_1_805 M Iy A)

private theorem ec57982_3632_1_819 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec57982_3632_1_26) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3632_1_266 ec57982_3632_1_162) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_652 M Iy A ec57982_3632_1_162 ec57982_3632_1_26 (ec57982_3632_1_575 M Iy A) (ec57982_3632_1_805 M Iy A)

private theorem ec57982_3632_1_820 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (ec57982_3632_1_93 Iy) (ec57982_3632_1_9 M) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_355 ec57982_3632_1_408) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_790 M Iy A (ec57982_3632_1_687 M Iy A)

private theorem ec57982_3632_1_821 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE ec57982_3632_1_194 (ec57982_3632_1_9 M) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add ec57982_3632_1_281 ec57982_3632_1_374) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_798 M Iy A (ec57982_3632_1_684 M Iy A)

private theorem ec57982_3632_1_822 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_632 M Iy A) ec57982_3632_1_199 ec57982_3632_1_260 → @Eq Real ec57982_3632_1_199 ec57982_3632_1_49 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add ec57982_3632_1_242 ec57982_3632_1_260) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_637 M Iy A ec57982_3632_1_49 ec57982_3632_1_199 ec57982_3632_1_242 ec57982_3632_1_260 (ec57982_3632_1_812 M Iy A)

private theorem ec57982_3632_1_823 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_632 M Iy A) ec57982_3632_1_46 ec57982_3632_1_332 → @LE.le Real Real.instLE ec57982_3632_1_210 ec57982_3632_1_46 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add ec57982_3632_1_261 ec57982_3632_1_332) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_634 M Iy A ec57982_3632_1_210 ec57982_3632_1_46 ec57982_3632_1_261 ec57982_3632_1_332 (ec57982_3632_1_815 M Iy A)

private theorem ec57982_3632_1_824 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec57982_3632_1_381 M A) (ec57982_3632_1_397 M A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_500 ec57982_3632_1_391) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_748 M Iy A (ec57982_3632_1_699 M Iy A)

private theorem ec57982_3632_1_825 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_651 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec57982_3632_1_26)) (Nat.mul (nat_lit 3) ec57982_3632_1_338) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_660 M Iy A ec57982_3632_1_26 ec57982_3632_1_338 (nat_lit 3) (ec57982_3632_1_819 M Iy A)

private theorem ec57982_3632_1_826 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_3632_1_49 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add (nat_lit 0) ec57982_3632_1_247) Bool.true :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_640 M Iy A OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_3632_1_49 (nat_lit 0) ec57982_3632_1_247 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec57982_3632_1_632 M Iy A)) (ec57982_3632_1_811 M Iy A)

private theorem ec57982_3632_1_827 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add (nat_lit 0) ec57982_3632_1_247) Bool.true :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_826 M Iy A OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec57982_3632_1_828 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A) ec57982_3632_1_152 (ec57982_3632_1_571 M Iy A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_649 M Iy A ec57982_3632_1_152 ec57982_3632_1_22 (ec57982_3632_1_571 M Iy A) (ec57982_3632_1_818 M Iy A)

private theorem ec57982_3632_1_829 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A)) ec57982_3632_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_266 ec57982_3632_1_152) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_653 M Iy A ec57982_3632_1_152 ec57982_3632_1_22 (ec57982_3632_1_571 M Iy A) (ec57982_3632_1_818 M Iy A)

private theorem ec57982_3632_1_830 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec57982_3632_1_22) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3632_1_266 ec57982_3632_1_152) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_652 M Iy A ec57982_3632_1_152 ec57982_3632_1_22 (ec57982_3632_1_571 M Iy A) (ec57982_3632_1_818 M Iy A)

private theorem ec57982_3632_1_831 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) M → ∀ (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add ec57982_3632_1_281 ec57982_3632_1_374) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (hm : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) M) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_821 M Iy A (ec57982_3632_1_648 M hm)

private theorem ec57982_3632_1_832 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_632 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_3632_1_381 M A) ec57982_3632_1_26)) (Nat.add ec57982_3632_1_357 ec57982_3632_1_310) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_636 M Iy A (ec57982_3632_1_381 M A) ec57982_3632_1_26 ec57982_3632_1_357 ec57982_3632_1_310 (ec57982_3632_1_628 M Iy A ec57982_3632_1_224 (ec57982_3632_1_381 M A) (ec57982_3632_1_612 M Iy A) (ec57982_3632_1_695 M Iy A)) (ec57982_3632_1_763 M Iy A)

private theorem ec57982_3632_1_833 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.mul (Nat.succ (nat_lit 2549)) ec57982_3632_1_254) Bool.true :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_641 M Iy A ec57982_3632_1_254 Bool.true (nat_lit 2549) (ec57982_3632_1_827 M Iy A)

private theorem ec57982_3632_1_834 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_651 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec57982_3632_1_25) ec57982_3632_1_345 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_651 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec57982_3632_1_48 ec57982_3632_1_25)) (Nat.add ec57982_3632_1_343 ec57982_3632_1_345) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_659 M Iy A ec57982_3632_1_48 ec57982_3632_1_25 ec57982_3632_1_343 ec57982_3632_1_345 (ec57982_3632_1_825 M Iy A)

private theorem ec57982_3632_1_835 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) M → ∀ (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.mul (Nat.succ (nat_lit 255)) ec57982_3632_1_450) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (hm : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) M) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_641 M Iy A ec57982_3632_1_450 Bool.false (nat_lit 255) (ec57982_3632_1_831 M Iy hm A)

private theorem ec57982_3632_1_836 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_651 M Iy A) ec57982_3632_1_194 ec57982_3632_1_318 → @Eq Real ec57982_3632_1_194 ec57982_3632_1_22 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_336 ec57982_3632_1_318) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_661 M Iy A ec57982_3632_1_22 ec57982_3632_1_194 ec57982_3632_1_336 ec57982_3632_1_318 (ec57982_3632_1_830 M Iy A)

private theorem ec57982_3632_1_837 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A) ec57982_3632_1_128 (ec57982_3632_1_538 M Iy A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_649 M Iy A ec57982_3632_1_128 (ec57982_3632_1_421 M A) (ec57982_3632_1_538 M Iy A) (ec57982_3632_1_828 M Iy A)

private theorem ec57982_3632_1_838 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec57982_3632_1_421 M A)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3632_1_266 ec57982_3632_1_128) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_652 M Iy A ec57982_3632_1_128 (ec57982_3632_1_421 M A) (ec57982_3632_1_538 M Iy A) (ec57982_3632_1_828 M Iy A)

private theorem ec57982_3632_1_839 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A)) (ec57982_3632_1_421 M A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_266 ec57982_3632_1_128) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_653 M Iy A ec57982_3632_1_128 (ec57982_3632_1_421 M A) (ec57982_3632_1_538 M Iy A) (ec57982_3632_1_828 M Iy A)

private theorem ec57982_3632_1_840 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec57982_3632_1_304 A) (ec57982_3632_1_287 A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add ec57982_3632_1_341 ec57982_3632_1_330) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_731 M Iy A (ec57982_3632_1_733 M Iy A)

private theorem ec57982_3632_1_841 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add ec57982_3632_1_341 ec57982_3632_1_330) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_840 M Iy A (ec57982_3632_1_291 A).2.2.2

private theorem ec57982_3632_1_842 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_632 M Iy A) (ec57982_3632_1_421 M A) ec57982_3632_1_289 → @Eq Real (ec57982_3632_1_421 M A) (ec57982_3632_1_390 M A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add ec57982_3632_1_453 ec57982_3632_1_289) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_637 M Iy A (ec57982_3632_1_390 M A) (ec57982_3632_1_421 M A) ec57982_3632_1_453 ec57982_3632_1_289 (ec57982_3632_1_832 M Iy A)

private theorem ec57982_3632_1_843 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.mul (Nat.succ (nat_lit 31)) ec57982_3632_1_451) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_641 M Iy A ec57982_3632_1_451 Bool.false (nat_lit 31) (ec57982_3632_1_841 M Iy A)

private theorem ec57982_3632_1_844 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec57982_3632_1_194) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3632_1_266 ec57982_3632_1_120) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_652 M Iy A ec57982_3632_1_120 ec57982_3632_1_194 (ec57982_3632_1_526 M Iy A) (ec57982_3632_1_837 M Iy A)

private theorem ec57982_3632_1_845 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A) ec57982_3632_1_120 (ec57982_3632_1_526 M Iy A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_649 M Iy A ec57982_3632_1_120 ec57982_3632_1_194 (ec57982_3632_1_526 M Iy A) (ec57982_3632_1_837 M Iy A)

private theorem ec57982_3632_1_846 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A)) ec57982_3632_1_194 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_266 ec57982_3632_1_120) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_653 M Iy A ec57982_3632_1_120 ec57982_3632_1_194 (ec57982_3632_1_526 M Iy A) (ec57982_3632_1_837 M Iy A)

private theorem ec57982_3632_1_847 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_651 M Iy A) (ec57982_3632_1_471 M Iy A) ec57982_3632_1_384 → @LT.lt Real Real.instLT (ec57982_3632_1_421 M A) (ec57982_3632_1_471 M Iy A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_325 ec57982_3632_1_384) Bool.true :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_656 M Iy A (ec57982_3632_1_421 M A) (ec57982_3632_1_471 M Iy A) ec57982_3632_1_325 ec57982_3632_1_384 (ec57982_3632_1_838 M Iy A)

private theorem ec57982_3632_1_848 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add ec57982_3632_1_481 ec57982_3632_1_486) (Bool.or Bool.false Bool.false) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_755 M Iy A (ec57982_3632_1_717 M Iy A)

private theorem ec57982_3632_1_850 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_651 M Iy A) (ec57982_3632_1_9 M) ec57982_3632_1_408 → @LE.le Real Real.instLE ec57982_3632_1_194 (ec57982_3632_1_9 M) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_322 ec57982_3632_1_408) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_654 M Iy A ec57982_3632_1_194 (ec57982_3632_1_9 M) ec57982_3632_1_322 ec57982_3632_1_408 (ec57982_3632_1_844 M Iy A)

private theorem ec57982_3632_1_851 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A) ec57982_3632_1_89 (ec57982_3632_1_423 Iy A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_649 M Iy A ec57982_3632_1_89 (ec57982_3632_1_398 M Iy A) (ec57982_3632_1_423 Iy A) (ec57982_3632_1_845 M Iy A)

private theorem ec57982_3632_1_852 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec57982_3632_1_398 M Iy A)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3632_1_266 ec57982_3632_1_89) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_652 M Iy A ec57982_3632_1_89 (ec57982_3632_1_398 M Iy A) (ec57982_3632_1_423 Iy A) (ec57982_3632_1_845 M Iy A)

private theorem ec57982_3632_1_853 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A)) (ec57982_3632_1_398 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_266 ec57982_3632_1_89) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_653 M Iy A ec57982_3632_1_89 (ec57982_3632_1_398 M Iy A) (ec57982_3632_1_423 Iy A) (ec57982_3632_1_845 M Iy A)

private theorem ec57982_3632_1_854 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) ec57982_3632_1_550 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add ec57982_3632_1_556 ec57982_3632_1_550) (Bool.or Bool.false Bool.false) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_635 M Iy A ec57982_3632_1_556 ec57982_3632_1_550 Bool.false Bool.false (ec57982_3632_1_848 M Iy A)

private theorem ec57982_3632_1_856 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A)) ec57982_3632_1_199 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_266 ec57982_3632_1_36) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_653 M Iy A ec57982_3632_1_36 ec57982_3632_1_199 (ec57982_3632_1_377 Iy A) (ec57982_3632_1_851 M Iy A)

private theorem ec57982_3632_1_857 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A) ec57982_3632_1_36 (ec57982_3632_1_377 Iy A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_649 M Iy A ec57982_3632_1_36 ec57982_3632_1_199 (ec57982_3632_1_377 Iy A) (ec57982_3632_1_851 M Iy A)

private theorem ec57982_3632_1_858 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec57982_3632_1_199) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3632_1_266 ec57982_3632_1_36) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_652 M Iy A ec57982_3632_1_36 ec57982_3632_1_199 (ec57982_3632_1_377 Iy A) (ec57982_3632_1_851 M Iy A)

private theorem ec57982_3632_1_859 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_651 M Iy A) ec57982_3632_1_208 ec57982_3632_1_308 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_651 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_3632_1_398 M Iy A) ec57982_3632_1_208) (Nat.add ec57982_3632_1_311 ec57982_3632_1_308) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_662 M Iy A (ec57982_3632_1_398 M Iy A) ec57982_3632_1_208 ec57982_3632_1_311 ec57982_3632_1_308 (ec57982_3632_1_853 M Iy A)

private theorem ec57982_3632_1_860 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_651 M Iy A) (ec57982_3632_1_192 M (ec57982_3632_1_327 Iy A)) ec57982_3632_1_462 → @Eq Real (ec57982_3632_1_398 M Iy A) (ec57982_3632_1_192 M (ec57982_3632_1_327 Iy A)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_314 ec57982_3632_1_462) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_658 M Iy A (ec57982_3632_1_398 M Iy A) (ec57982_3632_1_192 M (ec57982_3632_1_327 Iy A)) ec57982_3632_1_314 ec57982_3632_1_462 (ec57982_3632_1_852 M Iy A)

private theorem ec57982_3632_1_861 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT (ec57982_3632_1_421 M A) (ec57982_3632_1_471 M Iy A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add ec57982_3632_1_292 ec57982_3632_1_344) Bool.true :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_789 M Iy A (ec57982_3632_1_706 M Iy A)

private theorem ec57982_3632_1_863 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A)) (ec57982_3632_1_327 Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_266 ec57982_3632_1_0) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_653 M Iy A ec57982_3632_1_0 (ec57982_3632_1_327 Iy A) ec57982_3632_1_123 (ec57982_3632_1_857 M Iy A)

private theorem ec57982_3632_1_864 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A) ec57982_3632_1_0 ec57982_3632_1_123 :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_649 M Iy A ec57982_3632_1_0 (ec57982_3632_1_327 Iy A) ec57982_3632_1_123 (ec57982_3632_1_857 M Iy A)

private theorem ec57982_3632_1_865 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec57982_3632_1_327 Iy A)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3632_1_266 ec57982_3632_1_0) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_652 M Iy A ec57982_3632_1_0 (ec57982_3632_1_327 Iy A) ec57982_3632_1_123 (ec57982_3632_1_857 M Iy A)

private theorem ec57982_3632_1_866 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_651 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec57982_3632_1_199) (Nat.mul (nat_lit 1) ec57982_3632_1_298) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_663 M Iy A ec57982_3632_1_199 ec57982_3632_1_298 (nat_lit 1) (ec57982_3632_1_856 M Iy A)

private theorem ec57982_3632_1_867 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_651 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec57982_3632_1_199)) (Nat.mul (nat_lit 594) ec57982_3632_1_301) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_660 M Iy A ec57982_3632_1_199 ec57982_3632_1_301 (nat_lit 594) (ec57982_3632_1_858 M Iy A)

private theorem ec57982_3632_1_868 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_651 M Iy A) ec57982_3632_1_26 ec57982_3632_1_337 → @Eq Real ec57982_3632_1_26 ec57982_3632_1_199 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_301 ec57982_3632_1_337) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_661 M Iy A ec57982_3632_1_199 ec57982_3632_1_26 ec57982_3632_1_301 ec57982_3632_1_337 (ec57982_3632_1_858 M Iy A)

private theorem ec57982_3632_1_869 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE ec57982_3632_1_194 (ec57982_3632_1_9 M) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_322 ec57982_3632_1_408) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_850 M Iy A (ec57982_3632_1_687 M Iy A)

private theorem ec57982_3632_1_870 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec57982_3632_1_305 A) (ec57982_3632_1_286 A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_375 ec57982_3632_1_367) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_754 M Iy A (ec57982_3632_1_758 M Iy A)

private theorem ec57982_3632_1_871 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_375 ec57982_3632_1_367) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_870 M Iy A (ec57982_3632_1_290 A).2.2.2

private theorem ec57982_3632_1_872 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec57982_3632_1_25 ec57982_3632_1_47 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add ec57982_3632_1_335 ec57982_3632_1_317) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_759 M Iy A (ec57982_3632_1_752 M Iy A)

private theorem ec57982_3632_1_873 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add ec57982_3632_1_335 ec57982_3632_1_317) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_872 M Iy A ec57982_3632_1_92

private theorem ec57982_3632_1_874 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A)) ec57982_3632_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_266 (nat_lit 1)) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_653 M Iy A (nat_lit 1) ec57982_3632_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 231888)) (ec57982_3632_1_864 M Iy A)

private theorem ec57982_3632_1_875 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec57982_3632_1_49) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3632_1_266 (nat_lit 1)) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_652 M Iy A (nat_lit 1) ec57982_3632_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 231888)) (ec57982_3632_1_864 M Iy A)

private theorem ec57982_3632_1_876 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_651 M Iy A) ec57982_3632_1_46 ec57982_3632_1_354 → @LE.le Real Real.instLE ec57982_3632_1_210 ec57982_3632_1_46 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_309 ec57982_3632_1_354) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_654 M Iy A ec57982_3632_1_210 ec57982_3632_1_46 ec57982_3632_1_309 ec57982_3632_1_354 (ec57982_3632_1_867 M Iy A)

private theorem ec57982_3632_1_877 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_651 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_3632_1_27 Iy) (ec57982_3632_1_286 A)) ec57982_3632_1_480 → @Eq Real (ec57982_3632_1_327 Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_3632_1_27 Iy) (ec57982_3632_1_286 A)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_295 ec57982_3632_1_480) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_658 M Iy A (ec57982_3632_1_327 Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_3632_1_27 Iy) (ec57982_3632_1_286 A)) ec57982_3632_1_295 ec57982_3632_1_480 (ec57982_3632_1_865 M Iy A)

private theorem ec57982_3632_1_878 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) M → ∀ (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_322 ec57982_3632_1_408) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (hm : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) M) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_869 M Iy A (ec57982_3632_1_648 M hm)

private theorem ec57982_3632_1_879 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.mul (Nat.succ (nat_lit 255)) ec57982_3632_1_445) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_641 M Iy A ec57982_3632_1_445 Bool.false (nat_lit 255) (ec57982_3632_1_873 M Iy A)

private theorem ec57982_3632_1_880 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.mul (Nat.succ (nat_lit 255)) ec57982_3632_1_484) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_657 M Iy A ec57982_3632_1_484 Bool.false (nat_lit 255) (ec57982_3632_1_871 M Iy A)

private theorem ec57982_3632_1_881 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_651 M Iy A) ec57982_3632_1_199 ec57982_3632_1_298 → @Eq Real ec57982_3632_1_199 ec57982_3632_1_49 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_284 ec57982_3632_1_298) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_661 M Iy A ec57982_3632_1_49 ec57982_3632_1_199 ec57982_3632_1_284 ec57982_3632_1_298 (ec57982_3632_1_875 M Iy A)

private theorem ec57982_3632_1_882 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_651 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_3632_1_27 Iy) (ec57982_3632_1_286 A)) (Nat.add ec57982_3632_1_361 ec57982_3632_1_378) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_777 M Iy A (ec57982_3632_1_745 M Iy A)

private theorem ec57982_3632_1_883 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_504 ec57982_3632_1_508) (Bool.or Bool.false Bool.false) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_785 M Iy A (ec57982_3632_1_738 M Iy A)

private theorem ec57982_3632_1_884 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_651 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_3632_1_381 M A) ec57982_3632_1_26)) (Nat.add ec57982_3632_1_392 ec57982_3632_1_338) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_705 M Iy A (ec57982_3632_1_819 M Iy A)

private theorem ec57982_3632_1_885 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) M → ∀ (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.mul (Nat.succ (nat_lit 1791)) ec57982_3632_1_476) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (hm : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) M) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_657 M Iy A ec57982_3632_1_476 Bool.false (nat_lit 1791) (ec57982_3632_1_878 M Iy hm A)

private theorem ec57982_3632_1_886 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_632 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec57982_3632_1_48 ec57982_3632_1_25)) (Nat.add ec57982_3632_1_316 ec57982_3632_1_321) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_774 M Iy A (ec57982_3632_1_753 M Iy A)

private theorem ec57982_3632_1_887 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_3632_1_49 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add (nat_lit 0) ec57982_3632_1_282) Bool.true :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_656 M Iy A OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_3632_1_49 (nat_lit 0) ec57982_3632_1_282 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec57982_3632_1_651 M Iy A)) (ec57982_3632_1_874 M Iy A)

private theorem ec57982_3632_1_888 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add (nat_lit 0) ec57982_3632_1_282) Bool.true :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_887 M Iy A OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec57982_3632_1_889 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) ec57982_3632_1_582 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_572 ec57982_3632_1_582) (Bool.or Bool.false Bool.false) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_655 M Iy A ec57982_3632_1_572 ec57982_3632_1_582 Bool.false Bool.false (ec57982_3632_1_883 M Iy A)

private theorem ec57982_3632_1_890 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_651 M Iy A) (ec57982_3632_1_421 M A) ec57982_3632_1_323 → @Eq Real (ec57982_3632_1_421 M A) (ec57982_3632_1_390 M A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_477 ec57982_3632_1_323) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_661 M Iy A (ec57982_3632_1_390 M A) (ec57982_3632_1_421 M A) ec57982_3632_1_477 ec57982_3632_1_323 (ec57982_3632_1_884 M Iy A)

private theorem ec57982_3632_1_891 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_632 M Iy A) ec57982_3632_1_22 ec57982_3632_1_302 → @Eq Real ec57982_3632_1_22 ec57982_3632_1_125 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add ec57982_3632_1_431 ec57982_3632_1_302) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_637 M Iy A ec57982_3632_1_125 ec57982_3632_1_22 ec57982_3632_1_431 ec57982_3632_1_302 (ec57982_3632_1_886 M Iy A)

private theorem ec57982_3632_1_892 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.mul (Nat.succ (nat_lit 17849)) ec57982_3632_1_293) Bool.true :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_657 M Iy A ec57982_3632_1_293 Bool.true (nat_lit 17849) (ec57982_3632_1_888 M Iy A)

private theorem ec57982_3632_1_893 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) M → ∀ (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) ec57982_3632_1_570 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_482 ec57982_3632_1_570) (Bool.or Bool.false Bool.false) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (hm : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) M) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_655 M Iy A ec57982_3632_1_482 ec57982_3632_1_570 Bool.false Bool.false (ec57982_3632_1_885 M Iy hm A)

private theorem ec57982_3632_1_894 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec57982_3632_1_93 Iy) (ec57982_3632_1_27 Iy) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_363 ec57982_3632_1_353) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_776 M Iy A (ec57982_3632_1_782 M Iy A)

private theorem ec57982_3632_1_895 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_363 ec57982_3632_1_353) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_894 M Iy A (ec57982_3632_1_24 Iy).2.2.2.2.2

private theorem ec57982_3632_1_896 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec57982_3632_1_194 ec57982_3632_1_22 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add ec57982_3632_1_303 ec57982_3632_1_285) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_778 M Iy A (ec57982_3632_1_787 M Iy A)

private theorem ec57982_3632_1_897 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add ec57982_3632_1_303 ec57982_3632_1_285) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_896 M Iy A ec57982_3632_1_219

private theorem ec57982_3632_1_898 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.mul (Nat.succ (nat_lit 255)) ec57982_3632_1_474) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_657 M Iy A ec57982_3632_1_474 Bool.false (nat_lit 255) (ec57982_3632_1_895 M Iy A)

private theorem ec57982_3632_1_899 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE ec57982_3632_1_210 ec57982_3632_1_46 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add ec57982_3632_1_261 ec57982_3632_1_332) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_823 M Iy A (ec57982_3632_1_750 M Iy A)

private theorem ec57982_3632_1_900 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add ec57982_3632_1_261 ec57982_3632_1_332) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_899 M Iy A ec57982_3632_1_149

private theorem ec57982_3632_1_901 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec57982_3632_1_26 ec57982_3632_1_199 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add ec57982_3632_1_256 ec57982_3632_1_313) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_816 M Iy A (ec57982_3632_1_764 M Iy A)

private theorem ec57982_3632_1_902 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add ec57982_3632_1_256 ec57982_3632_1_313) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_901 M Iy A (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

private theorem ec57982_3632_1_903 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.mul (Nat.succ (nat_lit 255)) ec57982_3632_1_415) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_641 M Iy A ec57982_3632_1_415 Bool.false (nat_lit 255) (ec57982_3632_1_897 M Iy A)

private theorem ec57982_3632_1_904 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.mul (Nat.succ (nat_lit 2)) ec57982_3632_1_422) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_641 M Iy A ec57982_3632_1_422 Bool.false (nat_lit 2) (ec57982_3632_1_900 M Iy A)

private theorem ec57982_3632_1_905 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT (ec57982_3632_1_421 M A) (ec57982_3632_1_471 M Iy A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_325 ec57982_3632_1_384) Bool.true :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_847 M Iy A (ec57982_3632_1_727 M Iy A)

private theorem ec57982_3632_1_906 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) ec57982_3632_1_485 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_475 ec57982_3632_1_485) (Bool.or Bool.false Bool.false) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_655 M Iy A ec57982_3632_1_475 ec57982_3632_1_485 Bool.false Bool.false (ec57982_3632_1_898 M Iy A)

private theorem ec57982_3632_1_907 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.mul (Nat.succ (nat_lit 799)) ec57982_3632_1_412) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_641 M Iy A ec57982_3632_1_412 Bool.false (nat_lit 799) (ec57982_3632_1_902 M Iy A)

private theorem ec57982_3632_1_908 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) ec57982_3632_1_499 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add ec57982_3632_1_420 ec57982_3632_1_499) (Bool.or Bool.false Bool.false) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_635 M Iy A ec57982_3632_1_420 ec57982_3632_1_499 Bool.false Bool.false (ec57982_3632_1_903 M Iy A)

private theorem ec57982_3632_1_909 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) ec57982_3632_1_456 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add ec57982_3632_1_427 ec57982_3632_1_456) (Bool.or Bool.false Bool.false) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_635 M Iy A ec57982_3632_1_427 ec57982_3632_1_456 Bool.false Bool.false (ec57982_3632_1_904 M Iy A)

private theorem ec57982_3632_1_910 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) ec57982_3632_1_448 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add ec57982_3632_1_416 ec57982_3632_1_448) (Bool.or Bool.false Bool.false) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_635 M Iy A ec57982_3632_1_416 ec57982_3632_1_448 Bool.false Bool.false (ec57982_3632_1_907 M Iy A)

private theorem ec57982_3632_1_911 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_651 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_3632_1_190 M) (ec57982_3632_1_327 Iy A)) (Nat.add ec57982_3632_1_388 ec57982_3632_1_294) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_724 M Iy A (ec57982_3632_1_863 M Iy A)

private theorem ec57982_3632_1_912 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec57982_3632_1_376 M A) (ec57982_3632_1_192 M (ec57982_3632_1_287 A)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add ec57982_3632_1_265 ec57982_3632_1_461) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_809 M Iy A (ec57982_3632_1_808 M Iy A)

private theorem ec57982_3632_1_913 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec57982_3632_1_25 ec57982_3632_1_47 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_356 ec57982_3632_1_346) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_813 M Iy A (ec57982_3632_1_804 M Iy A)

private theorem ec57982_3632_1_914 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_356 ec57982_3632_1_346) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_913 M Iy A ec57982_3632_1_92

private theorem ec57982_3632_1_915 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_632 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_3632_1_376 M A) ec57982_3632_1_208) (Nat.add ec57982_3632_1_263 ec57982_3632_1_262) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_807 M Iy A (ec57982_3632_1_814 M Iy A)

private theorem ec57982_3632_1_916 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec57982_3632_1_421 M A) (ec57982_3632_1_390 M A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add ec57982_3632_1_453 ec57982_3632_1_289) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_842 M Iy A (ec57982_3632_1_780 M Iy A)

private theorem ec57982_3632_1_917 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec57982_3632_1_199 ec57982_3632_1_49 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add ec57982_3632_1_242 ec57982_3632_1_260) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_822 M Iy A (ec57982_3632_1_802 M Iy A)

private theorem ec57982_3632_1_918 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add ec57982_3632_1_242 ec57982_3632_1_260) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_917 M Iy A ec57982_3632_1_232

private theorem ec57982_3632_1_919 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.mul (Nat.succ (nat_lit 1791)) ec57982_3632_1_464) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_657 M Iy A ec57982_3632_1_464 Bool.false (nat_lit 1791) (ec57982_3632_1_914 M Iy A)

private theorem ec57982_3632_1_920 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.mul (Nat.succ (nat_lit 2549)) ec57982_3632_1_396) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_641 M Iy A ec57982_3632_1_396 Bool.false (nat_lit 2549) (ec57982_3632_1_918 M Iy A)

private theorem ec57982_3632_1_921 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) ec57982_3632_1_458 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_470 ec57982_3632_1_458) (Bool.or Bool.false Bool.false) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_655 M Iy A ec57982_3632_1_470 ec57982_3632_1_458 Bool.false Bool.false (ec57982_3632_1_919 M Iy A)

private theorem ec57982_3632_1_922 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_651 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec57982_3632_1_48 ec57982_3632_1_25)) (Nat.add ec57982_3632_1_343 ec57982_3632_1_345) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_834 M Iy A (ec57982_3632_1_806 M Iy A)

private theorem ec57982_3632_1_923 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) ec57982_3632_1_457 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add ec57982_3632_1_402 ec57982_3632_1_457) (Bool.or Bool.false Bool.false) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_635 M Iy A ec57982_3632_1_402 ec57982_3632_1_457 Bool.false Bool.false (ec57982_3632_1_920 M Iy A)

private theorem ec57982_3632_1_924 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_651 M Iy A) ec57982_3632_1_22 ec57982_3632_1_334 → @Eq Real ec57982_3632_1_22 ec57982_3632_1_125 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_463 ec57982_3632_1_334) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_661 M Iy A ec57982_3632_1_125 ec57982_3632_1_22 ec57982_3632_1_463 ec57982_3632_1_334 (ec57982_3632_1_922 M Iy A)

private theorem ec57982_3632_1_925 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec57982_3632_1_22 ec57982_3632_1_125 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add ec57982_3632_1_431 ec57982_3632_1_302) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_891 M Iy A (ec57982_3632_1_772 M Iy A)

private theorem ec57982_3632_1_926 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add ec57982_3632_1_431 ec57982_3632_1_302) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_925 M Iy A ec57982_3632_1_139

private theorem ec57982_3632_1_927 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec57982_3632_1_194 ec57982_3632_1_22 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_336 ec57982_3632_1_318) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_836 M Iy A (ec57982_3632_1_846 M Iy A)

private theorem ec57982_3632_1_928 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_336 ec57982_3632_1_318) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_927 M Iy A ec57982_3632_1_219

private theorem ec57982_3632_1_929 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE ec57982_3632_1_210 ec57982_3632_1_46 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_309 ec57982_3632_1_354) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_876 M Iy A (ec57982_3632_1_800 M Iy A)

private theorem ec57982_3632_1_930 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_309 ec57982_3632_1_354) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_929 M Iy A ec57982_3632_1_149

private theorem ec57982_3632_1_931 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.mul (Nat.succ (nat_lit 255)) ec57982_3632_1_495) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_641 M Iy A ec57982_3632_1_495 Bool.false (nat_lit 255) (ec57982_3632_1_926 M Iy A)

private theorem ec57982_3632_1_932 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec57982_3632_1_26 ec57982_3632_1_199 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_301 ec57982_3632_1_337) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_868 M Iy A (ec57982_3632_1_817 M Iy A)

private theorem ec57982_3632_1_933 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_301 ec57982_3632_1_337) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_932 M Iy A (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

private theorem ec57982_3632_1_934 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.mul (Nat.succ (nat_lit 1791)) ec57982_3632_1_444) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_657 M Iy A ec57982_3632_1_444 Bool.false (nat_lit 1791) (ec57982_3632_1_928 M Iy A)

private theorem ec57982_3632_1_935 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.mul (Nat.succ (nat_lit 20)) ec57982_3632_1_452) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_657 M Iy A ec57982_3632_1_452 Bool.false (nat_lit 20) (ec57982_3632_1_930 M Iy A)

private theorem ec57982_3632_1_936 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.mul (Nat.succ (nat_lit 5631)) ec57982_3632_1_437) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_657 M Iy A ec57982_3632_1_437 Bool.false (nat_lit 5631) (ec57982_3632_1_933 M Iy A)

private theorem ec57982_3632_1_937 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) ec57982_3632_1_559 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_449 ec57982_3632_1_559) (Bool.or Bool.false Bool.false) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_655 M Iy A ec57982_3632_1_449 ec57982_3632_1_559 Bool.false Bool.false (ec57982_3632_1_934 M Iy A)

private theorem ec57982_3632_1_938 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (ec57982_3632_1_471 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_3632_1_376 M A) ec57982_3632_1_208) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add ec57982_3632_1_342 ec57982_3632_1_411) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_718 M Iy A (ec57982_3632_1_915 M Iy A)

private theorem ec57982_3632_1_939 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_651 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_3632_1_398 M Iy A) ec57982_3632_1_208) (Nat.add ec57982_3632_1_311 ec57982_3632_1_308) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_859 M Iy A (ec57982_3632_1_866 M Iy A)

private theorem ec57982_3632_1_940 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec57982_3632_1_421 M A) (ec57982_3632_1_390 M A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_477 ec57982_3632_1_323) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_890 M Iy A (ec57982_3632_1_839 M Iy A)

private theorem ec57982_3632_1_941 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec57982_3632_1_199 ec57982_3632_1_49 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_284 ec57982_3632_1_298) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_881 M Iy A (ec57982_3632_1_856 M Iy A)

private theorem ec57982_3632_1_942 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_284 ec57982_3632_1_298) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_941 M Iy A ec57982_3632_1_232

private theorem ec57982_3632_1_943 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.mul (Nat.succ (nat_lit 17849)) ec57982_3632_1_414) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_657 M Iy A ec57982_3632_1_414 Bool.false (nat_lit 17849) (ec57982_3632_1_942 M Iy A)

private theorem ec57982_3632_1_944 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec57982_3632_1_327 Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_3632_1_27 Iy) (ec57982_3632_1_286 A)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_295 ec57982_3632_1_480) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_877 M Iy A (ec57982_3632_1_882 M Iy A)

private theorem ec57982_3632_1_945 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) ec57982_3632_1_555 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_419 ec57982_3632_1_555) (Bool.or Bool.false Bool.false) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_655 M Iy A ec57982_3632_1_419 ec57982_3632_1_555 Bool.false Bool.false (ec57982_3632_1_943 M Iy A)

private theorem ec57982_3632_1_946 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) M → ∀ (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add ec57982_3632_1_427 ec57982_3632_1_456) (Bool.or Bool.false Bool.false) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (hm : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) M) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_909 M Iy A (ec57982_3632_1_835 M Iy hm A)

private theorem ec57982_3632_1_947 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec57982_3632_1_398 M Iy A) (ec57982_3632_1_192 M (ec57982_3632_1_327 Iy A)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_314 ec57982_3632_1_462) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_860 M Iy A (ec57982_3632_1_911 M Iy A)

private theorem ec57982_3632_1_948 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_475 ec57982_3632_1_485) (Bool.or Bool.false Bool.false) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_906 M Iy A (ec57982_3632_1_880 M Iy A)

private theorem ec57982_3632_1_949 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec57982_3632_1_22 ec57982_3632_1_125 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_463 ec57982_3632_1_334) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_924 M Iy A (ec57982_3632_1_829 M Iy A)

private theorem ec57982_3632_1_950 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_463 ec57982_3632_1_334) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_949 M Iy A ec57982_3632_1_139

private theorem ec57982_3632_1_951 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add ec57982_3632_1_416 ec57982_3632_1_448) (Bool.or Bool.false Bool.false) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_910 M Iy A (ec57982_3632_1_879 M Iy A)

private theorem ec57982_3632_1_952 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.mul (Nat.succ (nat_lit 1791)) ec57982_3632_1_515) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_657 M Iy A ec57982_3632_1_515 Bool.false (nat_lit 1791) (ec57982_3632_1_950 M Iy A)

private theorem ec57982_3632_1_953 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add ec57982_3632_1_402 ec57982_3632_1_457) (Bool.or Bool.false Bool.false) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_923 M Iy A (ec57982_3632_1_843 M Iy A)

private theorem ec57982_3632_1_954 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (ec57982_3632_1_471 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_3632_1_398 M Iy A) ec57982_3632_1_208) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_385 ec57982_3632_1_426) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_739 M Iy A (ec57982_3632_1_939 M Iy A)

private theorem ec57982_3632_1_955 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) ec57982_3632_1_539 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add ec57982_3632_1_534 ec57982_3632_1_539) (Bool.or Bool.false Bool.false) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_635 M Iy A ec57982_3632_1_534 ec57982_3632_1_539 Bool.false Bool.false (ec57982_3632_1_951 M Iy A)

private theorem ec57982_3632_1_956 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) ec57982_3632_1_447 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_523 ec57982_3632_1_447) (Bool.or Bool.false Bool.false) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_655 M Iy A ec57982_3632_1_523 ec57982_3632_1_447 Bool.false Bool.false (ec57982_3632_1_952 M Iy A)

private theorem ec57982_3632_1_957 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add ec57982_3632_1_420 ec57982_3632_1_499) (Bool.or Bool.false Bool.false) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_908 M Iy A (ec57982_3632_1_931 M Iy A)

private theorem ec57982_3632_1_958 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_470 ec57982_3632_1_458) (Bool.or Bool.false Bool.false) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_921 M Iy A (ec57982_3632_1_935 M Iy A)

private theorem ec57982_3632_1_959 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) ec57982_3632_1_588 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_549 ec57982_3632_1_588) (Bool.or Bool.false Bool.false) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_655 M Iy A ec57982_3632_1_549 ec57982_3632_1_588 Bool.false Bool.false (ec57982_3632_1_958 M Iy A)

private theorem ec57982_3632_1_960 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add ec57982_3632_1_556 ec57982_3632_1_550) (Bool.or Bool.false Bool.false) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_854 M Iy A (ec57982_3632_1_957 M Iy A)

private theorem ec57982_3632_1_961 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_523 ec57982_3632_1_447) (Bool.or Bool.false Bool.false) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_956 M Iy A (ec57982_3632_1_936 M Iy A)

private theorem ec57982_3632_1_962 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_419 ec57982_3632_1_555) (Bool.or Bool.false Bool.false) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_945 M Iy A (ec57982_3632_1_948 M Iy A)

private theorem ec57982_3632_1_963 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) M → ∀ (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add ec57982_3632_1_534 ec57982_3632_1_539) (Bool.or Bool.false Bool.false) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (hm : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) M) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_955 M Iy A (ec57982_3632_1_946 M Iy hm A)

private theorem ec57982_3632_1_964 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) M → ∀ (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) ec57982_3632_1_618 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add ec57982_3632_1_585 ec57982_3632_1_618) (Bool.or Bool.false Bool.false) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (hm : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) M) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_635 M Iy A ec57982_3632_1_585 ec57982_3632_1_618 Bool.false Bool.false (ec57982_3632_1_963 M Iy hm A)

private theorem ec57982_3632_1_965 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_449 ec57982_3632_1_559) (Bool.or Bool.false Bool.false) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_937 M Iy A (ec57982_3632_1_961 M Iy A)

private theorem ec57982_3632_1_966 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_572 ec57982_3632_1_582) (Bool.or Bool.false Bool.false) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_889 M Iy A (ec57982_3632_1_965 M Iy A)

private theorem ec57982_3632_1_967 :
    ∀ (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_370 M A) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_418 M A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_370 M A)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1))) :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_553 M A

private theorem ec57982_3632_1_969 :
    ∀ (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_519 M A) ec57982_3632_1_103 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_519 M A) (Nat.mul (Nat.succ (nat_lit 1)) ec57982_3632_1_103) Bool.true :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_529 M A

private theorem ec57982_3632_1_970 :
    ∀ (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), And (@LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_279 A) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy) (ec57982_3632_1_279 A)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec57982_3632_1_279 A) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy) (ec57982_3632_1_279 A))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy) → @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy) (ec57982_3632_1_279 A)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_279 A) → @LE.le Real Real.instLE (ec57982_3632_1_279 A) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy) (ec57982_3632_1_279 A)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy) (ec57982_3632_1_279 A)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy) (ec57982_3632_1_279 A))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_279 A)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy) (ec57982_3632_1_279 A)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy) (ec57982_3632_1_279 A))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_279 A)))))))) :=
  fun (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_312 Iy A

private theorem ec57982_3632_1_971 :
    ∀ (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_519 M A) (Nat.add ec57982_3632_1_106 ec57982_3632_1_110) Bool.false :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_681 M A

private theorem ec57982_3632_1_973 :
    ∀ (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_3632_1_370 M A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_519 M A) (Nat.add (nat_lit 0) ec57982_3632_1_88) Bool.true :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_664 M A

private theorem ec57982_3632_1_975 :
    ∀ (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_173 M) (ec57982_3632_1_278 A)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_173 M) (ec57982_3632_1_278 A))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_173 M)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_278 A))) :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_372 M A

private theorem ec57982_3632_1_978 :
    ∀ (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec57982_3632_1_40 (ec57982_3632_1_511 M A)) ec57982_3632_1_231 Bool.true → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_3632_1_418 M A) :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_644 M A

private theorem ec57982_3632_1_979 :
    ∀ (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_519 M A) ec57982_3632_1_144 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_519 M A) ec57982_3632_1_180 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_519 M A) (Nat.add ec57982_3632_1_144 ec57982_3632_1_180) (Bool.or Bool.true Bool.false) :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_536 M A

private theorem ec57982_3632_1_980 :
    ∀ (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_174 M) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_275 A) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) (ec57982_3632_1_275 A))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_174 M) → @LE.le Real Real.instLE (ec57982_3632_1_275 A) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) (ec57982_3632_1_275 A)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57982_3632_1_174 M) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_275 A) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) (ec57982_3632_1_275 A)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57982_3632_1_174 M) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec57982_3632_1_275 A) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) (ec57982_3632_1_275 A))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_174 M) → @LE.le Real Real.instLE (ec57982_3632_1_174 M) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) (ec57982_3632_1_275 A)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_275 A) → @LE.le Real Real.instLE (ec57982_3632_1_275 A) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) (ec57982_3632_1_275 A)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) (ec57982_3632_1_275 A)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) (ec57982_3632_1_275 A))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_174 M)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_275 A)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) (ec57982_3632_1_275 A)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) (ec57982_3632_1_275 A))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_174 M)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_275 A)))))))))) :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_359 M A

private theorem ec57982_3632_1_981 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec57982_3632_1_78 (ec57982_3632_1_558 M Iy A) ec57982_3632_1_33 (ec57982_3632_1_498 M Iy A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_622 M Iy A

private theorem ec57982_3632_1_982 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_593 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_593 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_597 M Iy A

private theorem ec57982_3632_1_983 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add k l) (Bool.or s t) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_635 M Iy A

private theorem ec57982_3632_1_984 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (ec57982_3632_1_305 A) (ec57982_3632_1_340 A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_368 ec57982_3632_1_400) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_810 M Iy A

private theorem ec57982_3632_1_985 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) ec57982_3632_1_668 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) ec57982_3632_1_678 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_668 ec57982_3632_1_678) (Bool.or Bool.true Bool.false) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_691 M Iy A

private theorem ec57982_3632_1_987 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_174 M) → @LE.le Real Real.instLE (ec57982_3632_1_319 Iy A) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) (ec57982_3632_1_319 Iy A)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57982_3632_1_174 M) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_319 Iy A) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) (ec57982_3632_1_319 Iy A)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57982_3632_1_174 M) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec57982_3632_1_319 Iy A) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) (ec57982_3632_1_319 Iy A))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_174 M) → @LE.le Real Real.instLE (ec57982_3632_1_174 M) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) (ec57982_3632_1_319 Iy A)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_319 Iy A) → @LE.le Real Real.instLE (ec57982_3632_1_319 Iy A) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) (ec57982_3632_1_319 Iy A)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) (ec57982_3632_1_319 Iy A)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) (ec57982_3632_1_319 Iy A))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_174 M)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_319 Iy A)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) (ec57982_3632_1_319 Iy A)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) (ec57982_3632_1_319 Iy A))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_174 M)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_319 Iy A))))))))) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_389 M Iy A

private theorem ec57982_3632_1_993 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) ec57982_3632_1_527 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.mul (Nat.succ (nat_lit 255)) ec57982_3632_1_527) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_673 M Iy A

private theorem ec57982_3632_1_994 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_593 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_593 M Iy A) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_593 M Iy A) (Nat.add k l) Bool.true :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_598 M Iy A

private theorem ec57982_3632_1_995 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_419 ec57982_3632_1_555) (Bool.or Bool.false Bool.false) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_962 M Iy A

private theorem ec57982_3632_1_996 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec57982_3632_1_421 M A) (ec57982_3632_1_390 M A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_477 ec57982_3632_1_323) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_940 M Iy A

private theorem ec57982_3632_1_997 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) ec57982_3632_1_516 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) ec57982_3632_1_580 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_516 ec57982_3632_1_580) (Bool.or Bool.true Bool.false) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_679 M Iy A

private theorem ec57982_3632_1_998 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.mul (Nat.succ n) k) s :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_641 M Iy A

private theorem ec57982_3632_1_999 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) ec57982_3632_1_468 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.mul (Nat.succ (nat_lit 255)) ec57982_3632_1_468) Bool.true :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_669 M Iy A

private theorem ec57982_3632_1_1000 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec57982_3632_1_78 (ec57982_3632_1_558 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec57982_3632_1_78 (ec57982_3632_1_558 M Iy A)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_78 d) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_563 M Iy A

private theorem ec57982_3632_1_1001 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec57982_3632_1_381 M A) (ec57982_3632_1_397 M A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_500 ec57982_3632_1_391) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_824 M Iy A

private theorem ec57982_3632_1_1002 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) ec57982_3632_1_547 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.mul (Nat.succ (nat_lit 255)) ec57982_3632_1_547) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_674 M Iy A

private theorem ec57982_3632_1_1003 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec57982_3632_1_78 (ec57982_3632_1_558 M Iy A)) (ec57982_3632_1_467 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_78 ec57982_3632_1_33) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_621 M Iy A

private theorem ec57982_3632_1_1004 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_3632_1_40 (ec57982_3632_1_537 M Iy A) ec57982_3632_1_19 (ec57982_3632_1_403 M Iy A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_611 M Iy A

private theorem ec57982_3632_1_1005 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_3632_1_40 (ec57982_3632_1_537 M Iy A) ec57982_3632_1_40 (ec57982_3632_1_537 M Iy A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_543 M Iy A

private theorem ec57982_3632_1_1006 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A)) (Nat.add ec57982_3632_1_668 ec57982_3632_1_678) Bool.true → @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 231888) ec57982_3632_1_266 (Nat.add ec57982_3632_1_668 ec57982_3632_1_678)) Bool.true → False :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_690 M Iy A

private theorem ec57982_3632_1_1007 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_572 ec57982_3632_1_582) (Bool.or Bool.false Bool.false) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_966 M Iy A

private theorem ec57982_3632_1_1008 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.mul (Nat.succ (nat_lit 17849)) ec57982_3632_1_293) Bool.true :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_892 M Iy A

private theorem ec57982_3632_1_1009 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) ec57982_3632_1_606 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) ec57982_3632_1_614 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_606 ec57982_3632_1_614) (Bool.or Bool.true Bool.false) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_683 M Iy A

private theorem ec57982_3632_1_1010 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec57982_3632_1_78 (ec57982_3632_1_558 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec57982_3632_1_78 (ec57982_3632_1_558 M Iy A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3632_1_78 d) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_561 M Iy A

private theorem ec57982_3632_1_1011 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec57982_3632_1_122 (ec57982_3632_1_589 M Iy A) ec57982_3632_1_116 (ec57982_3632_1_573 M Iy A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_676 M Iy A

private theorem ec57982_3632_1_1012 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec57982_3632_1_122 (ec57982_3632_1_589 M Iy A) ec57982_3632_1_90 (ec57982_3632_1_546 M Iy A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_682 M Iy A

private theorem ec57982_3632_1_1013 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) ec57982_3632_1_494 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) ec57982_3632_1_586 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_494 ec57982_3632_1_586) (Bool.or Bool.false Bool.false) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_680 M Iy A

private theorem ec57982_3632_1_1015 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) ec57982_3632_1_492 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.mul (Nat.succ (nat_lit 255)) ec57982_3632_1_492) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_671 M Iy A

private theorem ec57982_3632_1_1016 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_562 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_562 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_565 M Iy A

private theorem ec57982_3632_1_1017 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add k l) (Bool.or s t) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_655 M Iy A

private theorem ec57982_3632_1_1018 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec57982_3632_1_122 (ec57982_3632_1_589 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec57982_3632_1_122 (ec57982_3632_1_589 M Iy A)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_122 d) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_592 M Iy A

private theorem ec57982_3632_1_1019 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_3632_1_40 (ec57982_3632_1_537 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec57982_3632_1_40 (ec57982_3632_1_537 M Iy A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3632_1_40 d) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_540 M Iy A

private theorem ec57982_3632_1_1020 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec57982_3632_1_122 (ec57982_3632_1_589 M Iy A)) (ec57982_3632_1_467 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_122 ec57982_3632_1_116) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_675 M Iy A

private theorem ec57982_3632_1_1021 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_593 M Iy A) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_593 M Iy A) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_593 M Iy A) (Nat.add k l) (Bool.or s t) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_601 M Iy A

private theorem ec57982_3632_1_1023 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec57982_3632_1_122 (ec57982_3632_1_589 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec57982_3632_1_122 (ec57982_3632_1_589 M Iy A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3632_1_122 d) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_596 M Iy A

private theorem ec57982_3632_1_1024 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.mul (Nat.succ n) k) s :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_657 M Iy A

private theorem ec57982_3632_1_1025 :
    ∀ (M : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) M → ∀ (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_278 A) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_173 M) (ec57982_3632_1_278 A)) :=
  fun (M : Real) (hm : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) M) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_666 M hm A

private theorem ec57982_3632_1_1026 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_3632_1_40 (ec57982_3632_1_537 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec57982_3632_1_40 (ec57982_3632_1_537 M Iy A)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_40 d) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_541 M Iy A

private theorem ec57982_3632_1_1027 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_593 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_599 M Iy A

private theorem ec57982_3632_1_1029 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) ec57982_3632_1_548 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) ec57982_3632_1_530 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_548 ec57982_3632_1_530) (Bool.or Bool.false Bool.false) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_677 M Iy A

private theorem ec57982_3632_1_1030 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT (ec57982_3632_1_421 M A) (ec57982_3632_1_471 M Iy A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_325 ec57982_3632_1_384) Bool.true :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_905 M Iy A

private theorem ec57982_3632_1_1032 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec57982_3632_1_78 (ec57982_3632_1_558 M Iy A) ec57982_3632_1_13 (ec57982_3632_1_405 M Iy A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_670 M Iy A

private theorem ec57982_3632_1_1033 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) ec57982_3632_1_473 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) ec57982_3632_1_306 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_473 ec57982_3632_1_306) (Bool.or Bool.true Bool.true) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_672 M Iy A

private theorem ec57982_3632_1_1034 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), Not (@LE.le Real Real.instLE (ec57982_3632_1_467 M Iy A) (ec57982_3632_1_418 M A)) → @LT.lt Real Real.instLT (ec57982_3632_1_418 M A) (ec57982_3632_1_467 M Iy A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : Not (@LE.le Real Real.instLE (ec57982_3632_1_467 M Iy A) (ec57982_3632_1_418 M A))) ↦ ec57982_3632_1_544 M Iy A h

private theorem ec57982_3632_1_1036 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), Not (@LE.le Real Real.instLE (ec57982_3632_1_467 M Iy A) (ec57982_3632_1_418 M A)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_3632_1_467 M Iy A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : Not (@LE.le Real Real.instLE (ec57982_3632_1_467 M Iy A) (ec57982_3632_1_418 M A))) ↦ ec57982_3632_1_693 M Iy A (ec57982_3632_1_1034 M Iy A h)

private theorem ec57982_3632_1_1037 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), Not (@LE.le Real Real.instLE (ec57982_3632_1_467 M Iy A) (ec57982_3632_1_418 M A)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_418 M A) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_418 M A)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_467 M Iy A)) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : Not (@LE.le Real Real.instLE (ec57982_3632_1_467 M Iy A) (ec57982_3632_1_418 M A))) ↦ ec57982_3632_1_545 M Iy A (ec57982_3632_1_1034 M Iy A h)

private theorem ec57982_3632_1_1038 :
    ∀ (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_3632_1_370 M A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_519 M A) (Nat.add (nat_lit 0) ec57982_3632_1_88) Bool.true :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_973 M A

private theorem ec57982_3632_1_1040 :
    ∀ (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_519 M A) ec57982_3632_1_144 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_519 M A) ec57982_3632_1_180 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_519 M A) (Nat.add ec57982_3632_1_144 ec57982_3632_1_180) (Bool.or Bool.true Bool.false) :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_979 M A

private theorem ec57982_3632_1_1041 :
    ∀ (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec57982_3632_1_40 (ec57982_3632_1_511 M A)) ec57982_3632_1_231 Bool.true → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_3632_1_418 M A) :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_978 M A

private theorem ec57982_3632_1_1042 :
    ∀ (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_370 M A) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_418 M A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_370 M A)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1))) :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_967 M A

private theorem ec57982_3632_1_1043 :
    ∀ (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_519 M A) (Nat.add ec57982_3632_1_106 ec57982_3632_1_110) Bool.false :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_971 M A

private theorem ec57982_3632_1_1044 :
    ∀ (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_519 M A) ec57982_3632_1_103 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_519 M A) (Nat.mul (Nat.succ (nat_lit 1)) ec57982_3632_1_103) Bool.true :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_969 M A

private theorem ec57982_3632_1_1045 :
    ∀ (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), And (@LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_279 A) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy) (ec57982_3632_1_279 A)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec57982_3632_1_279 A) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy) (ec57982_3632_1_279 A))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy) → @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy) (ec57982_3632_1_279 A)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_279 A) → @LE.le Real Real.instLE (ec57982_3632_1_279 A) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy) (ec57982_3632_1_279 A)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy) (ec57982_3632_1_279 A)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy) (ec57982_3632_1_279 A))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_279 A)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy) (ec57982_3632_1_279 A)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy) (ec57982_3632_1_279 A))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_279 A)))))))) :=
  fun (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_970 Iy A

private theorem ec57982_3632_1_1046 :
    ∀ (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_173 M) (ec57982_3632_1_278 A)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_173 M) (ec57982_3632_1_278 A))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_173 M)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_278 A))) :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_975 M A

private theorem ec57982_3632_1_1047 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_3632_1_40 (ec57982_3632_1_537 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec57982_3632_1_40 (ec57982_3632_1_537 M Iy A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3632_1_40 d) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_1019 M Iy A

private theorem ec57982_3632_1_1048 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.mul (Nat.succ n) k) s :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_1024 M Iy A

private theorem ec57982_3632_1_1049 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) ec57982_3632_1_606 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) ec57982_3632_1_614 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_606 ec57982_3632_1_614) (Bool.or Bool.true Bool.false) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_1009 M Iy A

private theorem ec57982_3632_1_1050 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) ec57982_3632_1_527 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.mul (Nat.succ (nat_lit 255)) ec57982_3632_1_527) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_993 M Iy A

private theorem ec57982_3632_1_1052 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) ec57982_3632_1_494 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) ec57982_3632_1_586 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_494 ec57982_3632_1_586) (Bool.or Bool.false Bool.false) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_1013 M Iy A

private theorem ec57982_3632_1_1053 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) ec57982_3632_1_468 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.mul (Nat.succ (nat_lit 255)) ec57982_3632_1_468) Bool.true :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_999 M Iy A

private theorem ec57982_3632_1_1054 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (ec57982_3632_1_305 A) (ec57982_3632_1_340 A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_368 ec57982_3632_1_400) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_984 M Iy A

private theorem ec57982_3632_1_1055 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_572 ec57982_3632_1_582) (Bool.or Bool.false Bool.false) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_1007 M Iy A

private theorem ec57982_3632_1_1056 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) ec57982_3632_1_668 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) ec57982_3632_1_678 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_668 ec57982_3632_1_678) (Bool.or Bool.true Bool.false) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_985 M Iy A

private theorem ec57982_3632_1_1057 :
    ∀ (M : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) M → ∀ (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_278 A) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_173 M) (ec57982_3632_1_278 A)) :=
  fun (M : Real) (hm : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) M) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_1025 M hm A

private theorem ec57982_3632_1_1059 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) ec57982_3632_1_473 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) ec57982_3632_1_306 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_473 ec57982_3632_1_306) (Bool.or Bool.true Bool.true) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_1033 M Iy A

private theorem ec57982_3632_1_1060 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.mul (Nat.succ (nat_lit 17849)) ec57982_3632_1_293) Bool.true :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_1008 M Iy A

private theorem ec57982_3632_1_1062 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add k l) (Bool.or s t) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_1017 M Iy A

private theorem ec57982_3632_1_1063 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_3632_1_40 (ec57982_3632_1_537 M Iy A) ec57982_3632_1_19 (ec57982_3632_1_403 M Iy A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_1004 M Iy A

private theorem ec57982_3632_1_1064 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT (ec57982_3632_1_421 M A) (ec57982_3632_1_471 M Iy A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_325 ec57982_3632_1_384) Bool.true :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_1030 M Iy A

private theorem ec57982_3632_1_1065 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A)) (Nat.add ec57982_3632_1_668 ec57982_3632_1_678) Bool.true → @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 231888) ec57982_3632_1_266 (Nat.add ec57982_3632_1_668 ec57982_3632_1_678)) Bool.true → False :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_1006 M Iy A

private theorem ec57982_3632_1_1067 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec57982_3632_1_381 M A) (ec57982_3632_1_397 M A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_500 ec57982_3632_1_391) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_1001 M Iy A

private theorem ec57982_3632_1_1068 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec57982_3632_1_421 M A) (ec57982_3632_1_390 M A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_477 ec57982_3632_1_323) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_996 M Iy A

private theorem ec57982_3632_1_1069 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_3632_1_40 (ec57982_3632_1_537 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec57982_3632_1_40 (ec57982_3632_1_537 M Iy A)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_40 d) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_1026 M Iy A

private theorem ec57982_3632_1_1070 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) ec57982_3632_1_492 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.mul (Nat.succ (nat_lit 255)) ec57982_3632_1_492) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_1015 M Iy A

private theorem ec57982_3632_1_1071 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) ec57982_3632_1_547 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.mul (Nat.succ (nat_lit 255)) ec57982_3632_1_547) Bool.false :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_1002 M Iy A

private theorem ec57982_3632_1_1072 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) ec57982_3632_1_548 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) ec57982_3632_1_530 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_548 ec57982_3632_1_530) (Bool.or Bool.false Bool.false) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_1029 M Iy A

private theorem ec57982_3632_1_1073 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_3632_1_40 (ec57982_3632_1_537 M Iy A) ec57982_3632_1_40 (ec57982_3632_1_537 M Iy A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_1005 M Iy A

private theorem ec57982_3632_1_1074 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_419 ec57982_3632_1_555) (Bool.or Bool.false Bool.false) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_995 M Iy A

private theorem ec57982_3632_1_1075 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) ec57982_3632_1_516 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) ec57982_3632_1_580 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_516 ec57982_3632_1_580) (Bool.or Bool.true Bool.false) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_997 M Iy A

private theorem ec57982_3632_1_1076 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_174 M) → @LE.le Real Real.instLE (ec57982_3632_1_319 Iy A) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) (ec57982_3632_1_319 Iy A)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57982_3632_1_174 M) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_319 Iy A) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) (ec57982_3632_1_319 Iy A)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57982_3632_1_174 M) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec57982_3632_1_319 Iy A) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) (ec57982_3632_1_319 Iy A))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_174 M) → @LE.le Real Real.instLE (ec57982_3632_1_174 M) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) (ec57982_3632_1_319 Iy A)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_319 Iy A) → @LE.le Real Real.instLE (ec57982_3632_1_319 Iy A) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) (ec57982_3632_1_319 Iy A)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) (ec57982_3632_1_319 Iy A)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) (ec57982_3632_1_319 Iy A))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_174 M)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_319 Iy A)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) (ec57982_3632_1_319 Iy A)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) (ec57982_3632_1_319 Iy A))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_174 M)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_319 Iy A))))))))) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_987 M Iy A

private theorem ec57982_3632_1_1077 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), Not (@LE.le Real Real.instLE (ec57982_3632_1_467 M Iy A) (ec57982_3632_1_418 M A)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_418 M A) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_418 M A)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_467 M Iy A)) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : Not (@LE.le Real Real.instLE (ec57982_3632_1_467 M Iy A) (ec57982_3632_1_418 M A))) ↦ ec57982_3632_1_1037 M Iy A h

private theorem ec57982_3632_1_1078 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), Not (@LE.le Real Real.instLE (ec57982_3632_1_467 M Iy A) (ec57982_3632_1_418 M A)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_3632_1_467 M Iy A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : Not (@LE.le Real Real.instLE (ec57982_3632_1_467 M Iy A) (ec57982_3632_1_418 M A))) ↦ ec57982_3632_1_1036 M Iy A h

private theorem ec57982_3632_1_1080 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), Not (@LE.le Real Real.instLE (ec57982_3632_1_467 M Iy A) (ec57982_3632_1_418 M A)) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec57982_3632_1_1022 M Iy A) (ec57982_3632_1_986 M Iy A) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_3632_1_1061 M Iy A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : Not (@LE.le Real Real.instLE (ec57982_3632_1_467 M Iy A) (ec57982_3632_1_418 M A))) (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec57982_3632_1_1022 M Iy A) (ec57982_3632_1_986 M Iy A)) ↦ ec57982_3632_1_87 (ec57982_3632_1_537 M Iy A) (Nat.add ec57982_3632_1_131 ec57982_3632_1_178) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_3632_1_1061 M Iy A) (nat_lit 0) ec57982_3632_1_76 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec57982_3632_1_1051 M Iy A)) (ec57982_3632_1_1047 M Iy A (nat_lit 1) (ec57982_3632_1_1061 M Iy A) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec57982_3632_1_1063 M Iy A)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57982_3632_1_1051 M Iy A) ec57982_3632_1_131 ec57982_3632_1_178 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec57982_3632_1_1051 M Iy A) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_3632_1_1066 M Iy A) (nat_lit 0) ec57982_3632_1_110 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec57982_3632_1_1051 M Iy A)) (ec57982_3632_1_1069 M Iy A ec57982_3632_1_19 (ec57982_3632_1_1066 M Iy A) (ec57982_3632_1_1058 M Iy A) (ec57982_3632_1_1073 M Iy A)) (ec57982_3632_1_1078 M Iy A h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec57982_3632_1_1051 M Iy A) (ec57982_3632_1_1066 M Iy A) (ec57982_3632_1_986 M Iy A) ec57982_3632_1_98 ec57982_3632_1_105 (ec57982_3632_1_1047 M Iy A ec57982_3632_1_19 (ec57982_3632_1_1066 M Iy A) (ec57982_3632_1_1058 M Iy A) (ec57982_3632_1_1073 M Iy A)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec57982_3632_1_1051 M Iy A) (ec57982_3632_1_1061 M Iy A) ec57982_3632_1_88 (nat_lit 2) (ec57982_3632_1_1069 M Iy A (nat_lit 1) (ec57982_3632_1_1061 M Iy A) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec57982_3632_1_1063 M Iy A))) h_1))

private theorem ec57982_3632_1_1081 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), Not (@LE.le Real Real.instLE (ec57982_3632_1_467 M Iy A) (ec57982_3632_1_418 M A)) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec57982_3632_1_1022 M Iy A) (ec57982_3632_1_986 M Iy A) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_3632_1_1039 Iy A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : Not (@LE.le Real Real.instLE (ec57982_3632_1_467 M Iy A) (ec57982_3632_1_418 M A))) (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec57982_3632_1_1022 M Iy A) (ec57982_3632_1_986 M Iy A)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec57982_3632_1_1039 Iy A) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec57982_3632_1_1039 Iy A) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec57982_3632_1_1061 M Iy A) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec57982_3632_1_1076 M Iy A).1 (ec57982_3632_1_121 M)) (ec57982_3632_1_1080 M Iy A h h_1))

private theorem ec57982_3632_1_1082 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), Not (@LE.le Real Real.instLE (ec57982_3632_1_467 M Iy A) (ec57982_3632_1_418 M A)) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec57982_3632_1_1022 M Iy A) (ec57982_3632_1_986 M Iy A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) ec57982_3632_1_608 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add ec57982_3632_1_577 ec57982_3632_1_608) (Bool.or Bool.false Bool.false) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : Not (@LE.le Real Real.instLE (ec57982_3632_1_467 M Iy A) (ec57982_3632_1_418 M A))) (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec57982_3632_1_1022 M Iy A) (ec57982_3632_1_986 M Iy A)) ↦ ec57982_3632_1_1062 M Iy A ec57982_3632_1_577 ec57982_3632_1_608 Bool.false Bool.false (ec57982_3632_1_1062 M Iy A ec57982_3632_1_514 ec57982_3632_1_525 Bool.false Bool.false (ec57982_3632_1_1048 M Iy A ec57982_3632_1_512 Bool.false (nat_lit 255) (ec57982_3632_1_954 M Iy A (ec57982_3632_1_10 Bool.false (nat_lit 0) (nat_lit 1) (ec57982_3632_1_1066 M Iy A) (ec57982_3632_1_1061 M Iy A) (ec57982_3632_1_1078 M Iy A h) h_1))) (ec57982_3632_1_1048 M Iy A ec57982_3632_1_524 Bool.false (nat_lit 255) (ec57982_3632_1_944 M Iy A ((ec57982_3632_1_1045 Iy A).2.2.2.2.1 (ec57982_3632_1_1081 M Iy A h h_1)))))

private theorem ec57982_3632_1_1084 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.mul (Nat.succ n) k) s :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_1048 M Iy A

private theorem ec57982_3632_1_1085 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add k l) (Bool.or s t) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_1062 M Iy A

private theorem ec57982_3632_1_1086 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), Not (@LE.le Real Real.instLE (ec57982_3632_1_467 M Iy A) (ec57982_3632_1_418 M A)) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec57982_3632_1_1022 M Iy A) (ec57982_3632_1_986 M Iy A) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_3632_1_297 A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : Not (@LE.le Real Real.instLE (ec57982_3632_1_467 M Iy A) (ec57982_3632_1_418 M A))) (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec57982_3632_1_1022 M Iy A) (ec57982_3632_1_986 M Iy A)) (h_2 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_3632_1_279 A) (ec57982_3632_1_297 A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec57982_3632_1_279 A) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec57982_3632_1_279 A) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec57982_3632_1_1039 Iy A) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec57982_3632_1_307 Iy A).1 h_2) (ec57982_3632_1_1081 M Iy A h h_1))) (ec57982_3632_1_288 A).1

private theorem ec57982_3632_1_1088 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.mul (Nat.succ n) k) s :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_1048 M Iy A

private theorem ec57982_3632_1_1089 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_651 M Iy A) (Nat.add k l) (Bool.or s t) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_1062 M Iy A

private theorem ec57982_3632_1_1090 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), Not (@LE.le Real Real.instLE (ec57982_3632_1_467 M Iy A) (ec57982_3632_1_418 M A)) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec57982_3632_1_1022 M Iy A) (ec57982_3632_1_986 M Iy A) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_3632_1_297 A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : Not (@LE.le Real Real.instLE (ec57982_3632_1_467 M Iy A) (ec57982_3632_1_418 M A))) (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec57982_3632_1_1022 M Iy A) (ec57982_3632_1_986 M Iy A)) (h_2 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) ↦ ec57982_3632_1_71 (ec57982_3632_1_424 A) ec57982_3632_1_223 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_3632_1_297 A) (nat_lit 0) ec57982_3632_1_119 (ec57982_3632_1_443 A) (ec57982_3632_1_439 A ec57982_3632_1_5 (ec57982_3632_1_297 A) (ec57982_3632_1_299 A) (ec57982_3632_1_441 A)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57982_3632_1_435 A) ec57982_3632_1_101 ec57982_3632_1_172 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec57982_3632_1_435 A) (ec57982_3632_1_279 A) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_3632_1_77 (nat_lit 0) (ec57982_3632_1_439 A (nat_lit 1) (ec57982_3632_1_279 A) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (ec57982_3632_1_566 A)) (ec57982_3632_1_443 A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_3632_1_279 A) (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_3632_1_279 A)) (ec57982_3632_1_1039 Iy A) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec57982_3632_1_1045 Iy A).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero h_2)) (ec57982_3632_1_1081 M Iy A h h_1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec57982_3632_1_435 A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec57982_3632_1_279 A)) (ec57982_3632_1_297 A) ec57982_3632_1_63 ec57982_3632_1_100 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec57982_3632_1_435 A) (ec57982_3632_1_279 A) ec57982_3632_1_63 (ec57982_3632_1_440 A (nat_lit 1) (ec57982_3632_1_279 A) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (ec57982_3632_1_566 A))) (ec57982_3632_1_440 A ec57982_3632_1_5 (ec57982_3632_1_297 A) (ec57982_3632_1_299 A) (ec57982_3632_1_441 A)) (ec57982_3632_1_290 A).1))

private theorem ec57982_3632_1_1093 :
    ∀ (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_174 M) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_275 A) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) (ec57982_3632_1_275 A))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_174 M) → @LE.le Real Real.instLE (ec57982_3632_1_275 A) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) (ec57982_3632_1_275 A)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57982_3632_1_174 M) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_275 A) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) (ec57982_3632_1_275 A)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57982_3632_1_174 M) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec57982_3632_1_275 A) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) (ec57982_3632_1_275 A))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_174 M) → @LE.le Real Real.instLE (ec57982_3632_1_174 M) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) (ec57982_3632_1_275 A)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_3632_1_275 A) → @LE.le Real Real.instLE (ec57982_3632_1_275 A) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) (ec57982_3632_1_275 A)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) (ec57982_3632_1_275 A)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) (ec57982_3632_1_275 A))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_174 M)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_275 A)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) (ec57982_3632_1_275 A)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_3632_1_174 M) (ec57982_3632_1_275 A))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_174 M)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_275 A)))))))))) :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_980 M A

private theorem ec57982_3632_1_1097 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec57982_3632_1_78 (ec57982_3632_1_558 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec57982_3632_1_78 (ec57982_3632_1_558 M Iy A)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_78 d) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_1000 M Iy A

private theorem ec57982_3632_1_1098 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_562 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_562 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_1016 M Iy A

private theorem ec57982_3632_1_1099 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_593 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_1027 M Iy A

private theorem ec57982_3632_1_1100 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec57982_3632_1_122 (ec57982_3632_1_589 M Iy A) ec57982_3632_1_116 (ec57982_3632_1_573 M Iy A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_1011 M Iy A

private theorem ec57982_3632_1_1103 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec57982_3632_1_78 (ec57982_3632_1_558 M Iy A)) (ec57982_3632_1_467 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_78 ec57982_3632_1_33) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_1003 M Iy A

private theorem ec57982_3632_1_1104 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec57982_3632_1_122 (ec57982_3632_1_589 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec57982_3632_1_122 (ec57982_3632_1_589 M Iy A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3632_1_122 d) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_1023 M Iy A

private theorem ec57982_3632_1_1106 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_593 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_593 M Iy A) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_593 M Iy A) (Nat.add k l) Bool.true :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_994 M Iy A

private theorem ec57982_3632_1_1107 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec57982_3632_1_78 (ec57982_3632_1_558 M Iy A) ec57982_3632_1_33 (ec57982_3632_1_498 M Iy A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_981 M Iy A

private theorem ec57982_3632_1_1108 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec57982_3632_1_78 (ec57982_3632_1_558 M Iy A) ec57982_3632_1_13 (ec57982_3632_1_405 M Iy A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_1032 M Iy A

private theorem ec57982_3632_1_1109 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec57982_3632_1_122 (ec57982_3632_1_589 M Iy A) ec57982_3632_1_90 (ec57982_3632_1_546 M Iy A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_1012 M Iy A

private theorem ec57982_3632_1_1112 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_593 M Iy A) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_593 M Iy A) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_593 M Iy A) (Nat.add k l) (Bool.or s t) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_1021 M Iy A

private theorem ec57982_3632_1_1114 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec57982_3632_1_122 (ec57982_3632_1_589 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec57982_3632_1_122 (ec57982_3632_1_589 M Iy A)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_122 d) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_1018 M Iy A

private theorem ec57982_3632_1_1115 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec57982_3632_1_78 (ec57982_3632_1_558 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec57982_3632_1_78 (ec57982_3632_1_558 M Iy A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3632_1_78 d) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_1010 M Iy A

private theorem ec57982_3632_1_1117 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.add k l) (Bool.or s t) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_983 M Iy A

private theorem ec57982_3632_1_1119 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_3632_1_632 M Iy A) (Nat.mul (Nat.succ n) k) s :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_998 M Iy A

private theorem ec57982_3632_1_1120 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec57982_3632_1_122 (ec57982_3632_1_589 M Iy A)) (ec57982_3632_1_467 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_122 ec57982_3632_1_116) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_1020 M Iy A

private theorem ec57982_3632_1_1121 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_593 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_3632_1_593 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_982 M Iy A

private theorem ec57982_3632_1_1122 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), Not (@LE.le Real Real.instLE (ec57982_3632_1_467 M Iy A) (ec57982_3632_1_418 M A)) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec57982_3632_1_986 M Iy A) (ec57982_3632_1_1022 M Iy A) → @LT.lt Real Real.instLT (ec57982_3632_1_1094 M A) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : Not (@LE.le Real Real.instLE (ec57982_3632_1_467 M Iy A) (ec57982_3632_1_418 M A))) (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec57982_3632_1_986 M Iy A) (ec57982_3632_1_1022 M Iy A)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 36) ec57982_3632_1_122 (ec57982_3632_1_589 M Iy A) (Nat.add ec57982_3632_1_407 ec57982_3632_1_455) (ec57982_3632_1_1094 M A) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_3632_1_143 ec57982_3632_1_2) (nat_lit 0) (ec57982_3632_1_1114 M Iy A ec57982_3632_1_2 (ec57982_3632_1_1094 M A) (ec57982_3632_1_406 M Iy A) (ec57982_3632_1_686 M Iy A)) (ec57982_3632_1_1099 M Iy A) (nat_lit 1) ((by decide +kernel)) (ec57982_3632_1_1112 M Iy A ec57982_3632_1_407 ec57982_3632_1_455 Bool.true Bool.true (ec57982_3632_1_1112 M Iy A ec57982_3632_1_264 ec57982_3632_1_257 Bool.true Bool.false (ec57982_3632_1_1106 M Iy A (ec57982_3632_1_1092 M A) (ec57982_3632_1_1105 M Iy A) ec57982_3632_1_183 ec57982_3632_1_203 (ec57982_3632_1_1104 M Iy A ec57982_3632_1_90 (ec57982_3632_1_1092 M A) (ec57982_3632_1_1118 M Iy A) (ec57982_3632_1_1100 M Iy A)) (ec57982_3632_1_1120 M Iy A) (ec57982_3632_1_1034 M Iy A h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec57982_3632_1_1111 M Iy A) (ec57982_3632_1_379 M A) (ec57982_3632_1_1092 M A) ec57982_3632_1_186 ec57982_3632_1_181 (ec57982_3632_1_1121 M Iy A (ec57982_3632_1_1096 M A) ec57982_3632_1_168 (nat_lit 2) (ec57982_3632_1_1104 M Iy A ec57982_3632_1_44 (ec57982_3632_1_1096 M A) (ec57982_3632_1_1113 M Iy A) (ec57982_3632_1_1109 M Iy A))) (ec57982_3632_1_1114 M Iy A ec57982_3632_1_90 (ec57982_3632_1_1092 M A) (ec57982_3632_1_1118 M Iy A) (ec57982_3632_1_1100 M Iy A)) (ec57982_3632_1_552 M A))) (ec57982_3632_1_719 M Iy A (ec57982_3632_1_1112 M Iy A ec57982_3632_1_206 ec57982_3632_1_244 Bool.false Bool.true (ec57982_3632_1_600 M Iy A ec57982_3632_1_182 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec57982_3632_1_1111 M Iy A) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_3632_1_1096 M A) (nat_lit 0) ec57982_3632_1_169 (ec57982_3632_1_1099 M Iy A) (ec57982_3632_1_1114 M Iy A ec57982_3632_1_44 (ec57982_3632_1_1096 M A) (ec57982_3632_1_1113 M Iy A) (ec57982_3632_1_1109 M Iy A)) (ec57982_3632_1_472 M A))) (ec57982_3632_1_1106 M Iy A (ec57982_3632_1_1116 M Iy A) (ec57982_3632_1_1105 M Iy A) ec57982_3632_1_164 ec57982_3632_1_203 (ec57982_3632_1_1121 M Iy A (ec57982_3632_1_1101 M Iy A) ec57982_3632_1_156 (nat_lit 2) (ec57982_3632_1_1104 M Iy A (nat_lit 1) (ec57982_3632_1_1101 M Iy A) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36)) (ec57982_3632_1_689 M Iy A))) (ec57982_3632_1_1120 M Iy A) h_1))))

private theorem ec57982_3632_1_1123 :
    ∀ (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane), Not (@LE.le Real Real.instLE (ec57982_3632_1_467 M Iy A) (ec57982_3632_1_418 M A)) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec57982_3632_1_986 M Iy A) (ec57982_3632_1_1022 M Iy A) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_3632_1_296 A) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : Not (@LE.le Real Real.instLE (ec57982_3632_1_467 M Iy A) (ec57982_3632_1_418 M A))) (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec57982_3632_1_986 M Iy A) (ec57982_3632_1_1022 M Iy A)) ↦ ec57982_3632_1_71 (ec57982_3632_1_425 A) ec57982_3632_1_223 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_3632_1_296 A) (nat_lit 0) ec57982_3632_1_119 (ec57982_3632_1_442 A) (ec57982_3632_1_432 A ec57982_3632_1_5 (ec57982_3632_1_296 A) (ec57982_3632_1_300 A) (ec57982_3632_1_436 A)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57982_3632_1_438 A) ec57982_3632_1_101 ec57982_3632_1_172 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec57982_3632_1_438 A) (ec57982_3632_1_275 A) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_3632_1_77 (nat_lit 0) (ec57982_3632_1_432 A (nat_lit 1) (ec57982_3632_1_275 A) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (ec57982_3632_1_568 A)) (ec57982_3632_1_442 A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_3632_1_275 A) (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_3632_1_275 A)) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_3632_1_1094 M A) ((ec57982_3632_1_1093 M A).1 (ec57982_3632_1_121 M)) (ec57982_3632_1_1122 M Iy A h h_1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec57982_3632_1_438 A) (ec57982_3632_1_283 A) (ec57982_3632_1_296 A) ec57982_3632_1_63 ec57982_3632_1_100 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec57982_3632_1_438 A) (ec57982_3632_1_275 A) ec57982_3632_1_63 (ec57982_3632_1_434 A (nat_lit 1) (ec57982_3632_1_275 A) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (ec57982_3632_1_568 A))) (ec57982_3632_1_434 A ec57982_3632_1_5 (ec57982_3632_1_296 A) (ec57982_3632_1_300 A) (ec57982_3632_1_436 A)) (ec57982_3632_1_291 A).1))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem small (h : Iy.MBound M) (hm : 1000 ≤ M) (A : Plane) :
    M ^ 2 * (Iy.lo * A 0 - A 1) ≤ 2 * (M ^ 10 * ‖A‖) := by
  have ha (i : Fin 2) : |A i| ≤ ‖A‖ := by
    simpa using PiLp.norm_apply_le A i
  have hy : |Iy.lo| ≤ M := abs_le.mpr ⟨h.1, Iy.sep.le.trans h.2⟩
  exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec57982_3632_1_467 M Iy A) (ec57982_3632_1_418 M A)) fun (h : Not (@LE.le Real Real.instLE (ec57982_3632_1_467 M Iy A) (ec57982_3632_1_418 M A))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.splitGuard (ec57982_3632_1_1022 M Iy A) (ec57982_3632_1_986 M Iy A) (fun (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec57982_3632_1_1022 M Iy A) (ec57982_3632_1_986 M Iy A)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.splitGuard OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy) (fun (h_2 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy)) ↦ ec57982_3632_1_1065 M Iy A (ec57982_3632_1_1056 M Iy A (ec57982_3632_1_1049 M Iy A (ec57982_3632_1_1075 M Iy A (ec57982_3632_1_1059 M Iy A (ec57982_3632_1_1053 M Iy A (ec57982_3632_1_1064 M Iy A (ec57982_3632_1_1077 M Iy A h (ec57982_3632_1_1041 M A (ec57982_3632_1_1040 M A (ec57982_3632_1_1044 M A (ec57982_3632_1_1038 M A (ec57982_3632_1_1057 M hm A (ec57982_3632_1_430 A (ec57982_3632_1_1086 M Iy A h h_1 h_2) (ha ec57982_3632_1_195))))) (ec57982_3632_1_1043 M A)))))) (ec57982_3632_1_1060 M Iy A)) (ec57982_3632_1_1074 M Iy A)) (ec57982_3632_1_1055 M Iy A)) (ec57982_3632_1_1085 M Iy A ec57982_3632_1_613 ec57982_3632_1_626 Bool.false Bool.false (ec57982_3632_1_959 M Iy A (ec57982_3632_1_893 M Iy hm A
    (ec57982_3632_1_1085 M Iy A ec57982_3632_1_493 ec57982_3632_1_513 Bool.false Bool.false (ec57982_3632_1_1084 M Iy A ec57982_3632_1_489 Bool.false (nat_lit 255) (ec57982_3632_1_820 M Iy A (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_le Bool.true (ec57982_3632_1_51 Iy) M hy (ec57982_3632_1_24 Iy).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_3632_1_9 M) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_3632_1_194 (ec57982_3632_1_9 M) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_3632_1_22 ec57982_3632_1_194 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 20) ec57982_3632_1_85 ec57982_3632_1_228 (Nat.add ec57982_3632_1_167 ec57982_3632_1_326) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_3632_1_22 (nat_lit 0) (ec57982_3632_1_91 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec57982_3632_1_250) (ec57982_3632_1_252 (nat_lit 1) ec57982_3632_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) ec57982_3632_1_501) (nat_lit 0) ((by decide +kernel)) (ec57982_3632_1_259 ec57982_3632_1_167 ec57982_3632_1_326 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec57982_3632_1_250 ec57982_3632_1_159 Bool.true (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec57982_3632_1_250 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_3632_1_26
    (nat_lit 0) ec57982_3632_1_127 ec57982_3632_1_255 (ec57982_3632_1_249 ec57982_3632_1_12 ec57982_3632_1_26 ec57982_3632_1_104 ec57982_3632_1_429) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_3632_1_199 ec57982_3632_1_26 ec57982_3632_1_413 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec57982_3632_1_26 ec57982_3632_1_199 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true))))) (ec57982_3632_1_259 ec57982_3632_1_165 ec57982_3632_1_246 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec57982_3632_1_250 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_3632_1_25 (nat_lit 0) ec57982_3632_1_151 ec57982_3632_1_255 (ec57982_3632_1_249 ec57982_3632_1_29 ec57982_3632_1_25 ec57982_3632_1_176 ec57982_3632_1_251) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_3632_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 16) ec57982_3632_1_30 ec57982_3632_1_175 (Nat.add ec57982_3632_1_161 ec57982_3632_1_184) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_3632_1_25 (nat_lit 0) (ec57982_3632_1_54 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec57982_3632_1_218) (ec57982_3632_1_212 (nat_lit 1) ec57982_3632_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) ec57982_3632_1_365) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec57982_3632_1_218 ec57982_3632_1_161 ec57982_3632_1_184 Bool.true Bool.false
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec57982_3632_1_218 ec57982_3632_1_137 Bool.true (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec57982_3632_1_218 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_3632_1_28 (nat_lit 0) ec57982_3632_1_111 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec57982_3632_1_218) (ec57982_3632_1_213 ec57982_3632_1_8 ec57982_3632_1_28 ec57982_3632_1_109 ec57982_3632_1_216) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 3400) ec57982_3632_1_45 ec57982_3632_1_238 (Nat.add ec57982_3632_1_141 ec57982_3632_1_201) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_3632_1_28 (nat_lit 0) (ec57982_3632_1_60 ec57982_3632_1_6) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec57982_3632_1_280) (ec57982_3632_1_271 ec57982_3632_1_6 ec57982_3632_1_28 ec57982_3632_1_220 ec57982_3632_1_267) (nat_lit 255) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec57982_3632_1_280 ec57982_3632_1_141 ec57982_3632_1_201 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec57982_3632_1_280 ec57982_3632_1_114 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec57982_3632_1_280 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_3632_1_199 (nat_lit 0) ec57982_3632_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec57982_3632_1_280) (ec57982_3632_1_268 (nat_lit 1) ec57982_3632_1_199 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil
    (nat_lit 3400)) ec57982_3632_1_460) ec57982_3632_1_413)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec57982_3632_1_280 ec57982_3632_1_210 ec57982_3632_1_46 ec57982_3632_1_102 ec57982_3632_1_135 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec57982_3632_1_280 ec57982_3632_1_199 ec57982_3632_1_80 (nat_lit 594) (ec57982_3632_1_271 (nat_lit 1) ec57982_3632_1_199 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400)) ec57982_3632_1_460)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec57982_3632_1_280 ec57982_3632_1_28 ec57982_3632_1_113 (nat_lit 256) (ec57982_3632_1_268 ec57982_3632_1_6 ec57982_3632_1_28 ec57982_3632_1_220 ec57982_3632_1_267)) ec57982_3632_1_149))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec57982_3632_1_218 ec57982_3632_1_47 ec57982_3632_1_25 ec57982_3632_1_129 ec57982_3632_1_82 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec57982_3632_1_218 ec57982_3632_1_28 ec57982_3632_1_108 (nat_lit 3) (ec57982_3632_1_212 ec57982_3632_1_8 ec57982_3632_1_28 ec57982_3632_1_109 ec57982_3632_1_216)) (ec57982_3632_1_213 (nat_lit 1) ec57982_3632_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) ec57982_3632_1_365) ec57982_3632_1_92))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec57982_3632_1_250 ec57982_3632_1_125 ec57982_3632_1_22 ec57982_3632_1_221 ec57982_3632_1_107 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec57982_3632_1_250 ec57982_3632_1_48 ec57982_3632_1_25 ec57982_3632_1_158 ec57982_3632_1_155
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec57982_3632_1_250 ec57982_3632_1_26 ec57982_3632_1_126 (nat_lit 3) (ec57982_3632_1_252 ec57982_3632_1_12 ec57982_3632_1_26 ec57982_3632_1_104 ec57982_3632_1_429)) (ec57982_3632_1_252 ec57982_3632_1_29 ec57982_3632_1_25 ec57982_3632_1_176 ec57982_3632_1_251)) (ec57982_3632_1_249 (nat_lit 1) ec57982_3632_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) ec57982_3632_1_501) ec57982_3632_1_139)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec57982_3632_1_194 ec57982_3632_1_22 ec57982_3632_1_219)) (ec57982_3632_1_648 M hm)))))) (ec57982_3632_1_1084 M Iy A ec57982_3632_1_510 Bool.false (nat_lit 255) (ec57982_3632_1_947 M Iy A ((ec57982_3632_1_1076 M Iy A).2.2.2.2.2.1 (ec57982_3632_1_1080 M Iy A h h_1))))))) (ec57982_3632_1_1082 M Iy A h h_1 (ec57982_3632_1_1052 M Iy A (ec57982_3632_1_1070 M Iy A (ec57982_3632_1_1054 M Iy A (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec57982_3632_1_297 A) (ec57982_3632_1_331 A) (ha ec57982_3632_1_195) (ec57982_3632_1_1086 M Iy A h h_1 h_2)))) (ec57982_3632_1_1072 M Iy A (ec57982_3632_1_1071 M Iy A (ec57982_3632_1_1067 M Iy A (ec57982_3632_1_1046 M A (ec57982_3632_1_1057 M hm A (ec57982_3632_1_430 A (ec57982_3632_1_1086 M Iy A h h_1 h_2) (ha ec57982_3632_1_195)))))) (ec57982_3632_1_1050 M Iy A (ec57982_3632_1_1068 M Iy A (ec57982_3632_1_1042 M A (ec57982_3632_1_1057 M hm A (ec57982_3632_1_430 A (ec57982_3632_1_1086 M Iy A h h_1 h_2) (ha ec57982_3632_1_195)))))))))))
    ((by decide +kernel))) fun (h_2 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) ↦ ec57982_3632_1_1065 M Iy A (ec57982_3632_1_1056 M Iy A (ec57982_3632_1_1049 M Iy A (ec57982_3632_1_1075 M Iy A (ec57982_3632_1_1059 M Iy A (ec57982_3632_1_1053 M Iy A (ec57982_3632_1_1064 M Iy A (ec57982_3632_1_1077 M Iy A h (ec57982_3632_1_1041 M A (ec57982_3632_1_1040 M A (ec57982_3632_1_1044 M A (ec57982_3632_1_1038 M A (ec57982_3632_1_1057 M hm A (ec57982_3632_1_430 A (ec57982_3632_1_1090 M Iy A h h_1 h_2) (ha ec57982_3632_1_195))))) (ec57982_3632_1_1043 M A)))))) (ec57982_3632_1_1060 M Iy A)) (ec57982_3632_1_1074 M Iy A)) (ec57982_3632_1_1055 M Iy A)) (ec57982_3632_1_1089 M Iy A ec57982_3632_1_613 ec57982_3632_1_626 Bool.false Bool.false (ec57982_3632_1_959 M Iy A (ec57982_3632_1_893 M Iy hm A (ec57982_3632_1_1089 M Iy A ec57982_3632_1_493 ec57982_3632_1_513 Bool.false Bool.false (ec57982_3632_1_1088 M Iy A ec57982_3632_1_489 Bool.false (nat_lit 255) (ec57982_3632_1_820 M Iy A (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_le Bool.true (ec57982_3632_1_51 Iy) M hy (ec57982_3632_1_24 Iy).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_3632_1_9 M) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_3632_1_194 (ec57982_3632_1_9 M)
    (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_3632_1_22 ec57982_3632_1_194 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 20) ec57982_3632_1_85 ec57982_3632_1_228 (Nat.add ec57982_3632_1_167 ec57982_3632_1_326) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_3632_1_22 (nat_lit 0) (ec57982_3632_1_91 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec57982_3632_1_250) (ec57982_3632_1_252 (nat_lit 1) ec57982_3632_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) ec57982_3632_1_501) (nat_lit 0) ((by decide +kernel)) (ec57982_3632_1_259 ec57982_3632_1_167 ec57982_3632_1_326 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec57982_3632_1_250 ec57982_3632_1_159 Bool.true (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec57982_3632_1_250 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_3632_1_26 (nat_lit 0) ec57982_3632_1_127 ec57982_3632_1_255 (ec57982_3632_1_249 ec57982_3632_1_12 ec57982_3632_1_26 ec57982_3632_1_104 ec57982_3632_1_429) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_3632_1_199 ec57982_3632_1_26 ec57982_3632_1_413 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec57982_3632_1_26 ec57982_3632_1_199 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true))))) (ec57982_3632_1_259 ec57982_3632_1_165 ec57982_3632_1_246 Bool.false Bool.false
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec57982_3632_1_250 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_3632_1_25 (nat_lit 0) ec57982_3632_1_151 ec57982_3632_1_255 (ec57982_3632_1_249 ec57982_3632_1_29 ec57982_3632_1_25 ec57982_3632_1_176 ec57982_3632_1_251) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_3632_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 16) ec57982_3632_1_30 ec57982_3632_1_175 (Nat.add ec57982_3632_1_161 ec57982_3632_1_184) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_3632_1_25 (nat_lit 0) (ec57982_3632_1_54 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec57982_3632_1_218) (ec57982_3632_1_212 (nat_lit 1) ec57982_3632_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) ec57982_3632_1_365) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec57982_3632_1_218 ec57982_3632_1_161 ec57982_3632_1_184 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec57982_3632_1_218 ec57982_3632_1_137 Bool.true (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec57982_3632_1_218 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_3632_1_28 (nat_lit 0) ec57982_3632_1_111 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec57982_3632_1_218) (ec57982_3632_1_213 ec57982_3632_1_8 ec57982_3632_1_28 ec57982_3632_1_109 ec57982_3632_1_216)
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 3400) ec57982_3632_1_45 ec57982_3632_1_238 (Nat.add ec57982_3632_1_141 ec57982_3632_1_201) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_3632_1_28 (nat_lit 0) (ec57982_3632_1_60 ec57982_3632_1_6) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec57982_3632_1_280) (ec57982_3632_1_271 ec57982_3632_1_6 ec57982_3632_1_28 ec57982_3632_1_220 ec57982_3632_1_267) (nat_lit 255) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec57982_3632_1_280 ec57982_3632_1_141 ec57982_3632_1_201 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec57982_3632_1_280 ec57982_3632_1_114 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec57982_3632_1_280 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_3632_1_199 (nat_lit 0) ec57982_3632_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec57982_3632_1_280) (ec57982_3632_1_268 (nat_lit 1) ec57982_3632_1_199 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400)) ec57982_3632_1_460) ec57982_3632_1_413)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec57982_3632_1_280 ec57982_3632_1_210 ec57982_3632_1_46 ec57982_3632_1_102 ec57982_3632_1_135 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec57982_3632_1_280 ec57982_3632_1_199 ec57982_3632_1_80 (nat_lit 594) (ec57982_3632_1_271 (nat_lit 1) ec57982_3632_1_199 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil
    (nat_lit 3400)) ec57982_3632_1_460)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec57982_3632_1_280 ec57982_3632_1_28 ec57982_3632_1_113 (nat_lit 256) (ec57982_3632_1_268 ec57982_3632_1_6 ec57982_3632_1_28 ec57982_3632_1_220 ec57982_3632_1_267)) ec57982_3632_1_149))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec57982_3632_1_218 ec57982_3632_1_47 ec57982_3632_1_25 ec57982_3632_1_129 ec57982_3632_1_82 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec57982_3632_1_218 ec57982_3632_1_28 ec57982_3632_1_108 (nat_lit 3) (ec57982_3632_1_212 ec57982_3632_1_8 ec57982_3632_1_28 ec57982_3632_1_109 ec57982_3632_1_216)) (ec57982_3632_1_213 (nat_lit 1) ec57982_3632_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) ec57982_3632_1_365) ec57982_3632_1_92))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec57982_3632_1_250 ec57982_3632_1_125 ec57982_3632_1_22 ec57982_3632_1_221 ec57982_3632_1_107 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec57982_3632_1_250 ec57982_3632_1_48 ec57982_3632_1_25 ec57982_3632_1_158 ec57982_3632_1_155 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec57982_3632_1_250 ec57982_3632_1_26 ec57982_3632_1_126 (nat_lit 3) (ec57982_3632_1_252 ec57982_3632_1_12 ec57982_3632_1_26 ec57982_3632_1_104 ec57982_3632_1_429)) (ec57982_3632_1_252 ec57982_3632_1_29 ec57982_3632_1_25 ec57982_3632_1_176 ec57982_3632_1_251)) (ec57982_3632_1_249 (nat_lit 1) ec57982_3632_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil
    (nat_lit 20)) ec57982_3632_1_501) ec57982_3632_1_139)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec57982_3632_1_194 ec57982_3632_1_22 ec57982_3632_1_219)) (ec57982_3632_1_648 M hm)))))) (ec57982_3632_1_1088 M Iy A ec57982_3632_1_510 Bool.false (nat_lit 255) (ec57982_3632_1_947 M Iy A ((ec57982_3632_1_1076 M Iy A).2.2.2.2.2.1 (ec57982_3632_1_1080 M Iy A h h_1))))))) (ec57982_3632_1_1082 M Iy A h h_1 (ec57982_3632_1_1052 M Iy A (ec57982_3632_1_1070 M Iy A (ec57982_3632_1_1054 M Iy A (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec57982_3632_1_297 A) (ec57982_3632_1_331 A) (ha ec57982_3632_1_195) (ec57982_3632_1_1090 M Iy A h h_1 h_2)))) (ec57982_3632_1_1072 M Iy A (ec57982_3632_1_1071 M Iy A (ec57982_3632_1_1067 M Iy A (ec57982_3632_1_1046 M A (ec57982_3632_1_1057 M hm A (ec57982_3632_1_430 A (ec57982_3632_1_1090 M Iy A h h_1 h_2) (ha ec57982_3632_1_195)))))) (ec57982_3632_1_1050 M Iy A (ec57982_3632_1_1068 M Iy A (ec57982_3632_1_1042 M A (ec57982_3632_1_1057 M hm A (ec57982_3632_1_430 A (ec57982_3632_1_1090 M Iy A h h_1 h_2) (ha ec57982_3632_1_195))))))))))) ((by decide +kernel))) fun (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec57982_3632_1_986 M Iy A) (ec57982_3632_1_1022 M Iy A)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 32304) ec57982_3632_1_235 (ec57982_3632_1_627 M Iy A) (Nat.add ec57982_3632_1_623 ec57982_3632_1_665) (ec57982_3632_1_1117 M Iy A ec57982_3632_1_623 ec57982_3632_1_665 Bool.true Bool.false
    (ec57982_3632_1_1117 M Iy A ec57982_3632_1_576 ec57982_3632_1_605 Bool.true Bool.false (ec57982_3632_1_1117 M Iy A ec57982_3632_1_496 ec57982_3632_1_531 Bool.true Bool.false (ec57982_3632_1_1117 M Iy A ec57982_3632_1_446 ec57982_3632_1_270 Bool.true Bool.true (ec57982_3632_1_1119 M Iy A ec57982_3632_1_433 Bool.true (nat_lit 31) (ec57982_3632_1_861 M Iy A (ec57982_3632_1_1037 M Iy A h (ec57982_3632_1_978 M A (ec57982_3632_1_979 M A (ec57982_3632_1_969 M A (ec57982_3632_1_973 M A (ec57982_3632_1_1025 M hm A (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_3632_1_296 A) (ec57982_3632_1_331 A) (ec57982_3632_1_1123 M Iy A h h_1) (ha ec57982_3632_1_200))))) (ec57982_3632_1_971 M A)))))) (ec57982_3632_1_833 M Iy A)) (ec57982_3632_1_953 M Iy A)) (ec57982_3632_1_960 M Iy A)) (ec57982_3632_1_964 M Iy hm A (ec57982_3632_1_1117 M Iy A ec57982_3632_1_569 ec57982_3632_1_602 Bool.false Bool.false (ec57982_3632_1_1117 M Iy A ec57982_3632_1_491 ec57982_3632_1_509 Bool.false Bool.false (ec57982_3632_1_1119 M Iy A ec57982_3632_1_487 Bool.false (nat_lit 31) (ec57982_3632_1_938 M Iy A (ec57982_3632_1_10 Bool.true (nat_lit 0) (nat_lit 1) (ec57982_3632_1_1105 M Iy A) (ec57982_3632_1_1094 M A) (ec57982_3632_1_1036 M Iy A h) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 24) ec57982_3632_1_78 (ec57982_3632_1_558 M Iy A) (Nat.add ec57982_3632_1_248 ec57982_3632_1_211) (ec57982_3632_1_1105 M Iy A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale
    (nat_lit 2) (ec57982_3632_1_1095 M A)) ec57982_3632_1_160 (Nat.mul (nat_lit 2) ec57982_3632_1_136) (ec57982_3632_1_1103 M Iy A) (ec57982_3632_1_1098 M Iy A (ec57982_3632_1_1095 M A) ec57982_3632_1_136 (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec57982_3632_1_1110 M Iy A) (ec57982_3632_1_1094 M A) ec57982_3632_1_136 (ec57982_3632_1_1097 M Iy A ec57982_3632_1_13 (ec57982_3632_1_1094 M A) (ec57982_3632_1_1102 M Iy A) (ec57982_3632_1_1107 M Iy A)))) (nat_lit 0) ((by decide +kernel)) Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57982_3632_1_1110 M Iy A) ec57982_3632_1_248 ec57982_3632_1_211 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec57982_3632_1_1110 M Iy A) ec57982_3632_1_239 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec57982_3632_1_1110 M Iy A) (ec57982_3632_1_1105 M Iy A) (ec57982_3632_1_490 M Iy A) ec57982_3632_1_157 ec57982_3632_1_193 (ec57982_3632_1_1115 M Iy A ec57982_3632_1_33 (ec57982_3632_1_1105 M Iy A) (ec57982_3632_1_498 M Iy A) (ec57982_3632_1_560 M Iy A)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec57982_3632_1_1110 M Iy A) (ec57982_3632_1_1101 M Iy A) (ec57982_3632_1_1095 M A) ec57982_3632_1_97 ec57982_3632_1_132 (ec57982_3632_1_1097 M Iy A (nat_lit 1) (ec57982_3632_1_1101 M Iy A) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) (ec57982_3632_1_1108 M Iy A)) (ec57982_3632_1_1115 M Iy A ec57982_3632_1_13 (ec57982_3632_1_1094 M A)
    (ec57982_3632_1_1102 M Iy A) (ec57982_3632_1_1107 M Iy A))) (ec57982_3632_1_667 M Iy A))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec57982_3632_1_1110 M Iy A) (ec57982_3632_1_1116 M Iy A) (ec57982_3632_1_1105 M Iy A) ec57982_3632_1_124 ec57982_3632_1_160 (ec57982_3632_1_1098 M Iy A (ec57982_3632_1_1101 M Iy A) ec57982_3632_1_112 (nat_lit 2) (ec57982_3632_1_1115 M Iy A (nat_lit 1) (ec57982_3632_1_1101 M Iy A) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) (ec57982_3632_1_1108 M Iy A))) (ec57982_3632_1_1103 M Iy A) h_1)))))) (ec57982_3632_1_1119 M Iy A ec57982_3632_1_506 Bool.false (nat_lit 31) (ec57982_3632_1_912 M Iy A ((ec57982_3632_1_1093 M A).2.2.2.2.2.2.2 (ec57982_3632_1_1122 M Iy A h h_1))))) (ec57982_3632_1_1117 M Iy A ec57982_3632_1_469 ec57982_3632_1_578 Bool.false Bool.false (ec57982_3632_1_1119 M Iy A ec57982_3632_1_465 Bool.false (nat_lit 31) (ec57982_3632_1_775 M Iy A (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec57982_3632_1_296 A) (ec57982_3632_1_331 A) (ha ec57982_3632_1_200) (ec57982_3632_1_1123 M Iy A h h_1)))) (ec57982_3632_1_1117 M Iy A ec57982_3632_1_533 ec57982_3632_1_507 Bool.false Bool.false (ec57982_3632_1_1119 M Iy A ec57982_3632_1_532 Bool.false (nat_lit 31) (ec57982_3632_1_791 M Iy A (ec57982_3632_1_975 M A (ec57982_3632_1_1025 M hm A (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_3632_1_296 A) (ec57982_3632_1_331 A) (ec57982_3632_1_1123 M Iy A h h_1)
    (ha ec57982_3632_1_200)))))) (ec57982_3632_1_1119 M Iy A ec57982_3632_1_503 Bool.false (nat_lit 31) (ec57982_3632_1_916 M Iy A (ec57982_3632_1_967 M A (ec57982_3632_1_1025 M hm A (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_3632_1_296 A) (ec57982_3632_1_331 A) (ec57982_3632_1_1123 M Iy A h h_1) (ha ec57982_3632_1_200))))))))))) ((by decide +kernel)))

/-- An endpoint in the open sector cannot be the sum of a momentum of norm at most
`M ^ (-10)` (discarded piece) and one which either has comparably small norm or lies in
the anchor's open sector. -/
theorem separate (t : ClockTriple q M Ix Iy Iw)
    (hq : 1 ≤ q) (hM : 1000 * q ≤ M)
    {A B : Plane} (hA : M ^ 10 * ‖A‖ ≤ 1)
    (hB : ¬ Iy.interior B → M ^ 10 * ‖B‖ ≤ 1)
    (hs : 0.9 ≤ (A + B) 0) :
    ¬ Iw.interior (A + B) := by
  intro hi
  have m1 : 1000 ≤ M := by linarith
  have ha : M ^ 2 * (Iy.lo * A 0 - A 1) ≤ 2 := by
    linarith only [small t.My m1 A, hA]
  have hb : M ^ 2 * (Iy.lo * B 0 - B 1) ≤ 2 := by
    by_cases hy : Iy.interior B
    · have : Iy.lo * B 0 - B 1 ≤ 0 := sub_nonpos.mpr ((lt_div_iff₀ hy.1).mp hy.2.1).le
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) this).trans (by norm_num)
    · linarith only [small t.My m1 B, hB hy]
  have gap := t.gap hq hM (Set.Ioo_subset_Icc_self hi.2)
  have : 450 ≤ M ^ 2 * (Iy.lo * (A + B) 0 - (A + B) 1) := calc
    450 = 500 * (0.9 : ℝ) := by norm_num
    _ ≤ _ * _ := mul_le_mul gap hs (by norm_num) ((by norm_num : (0 : ℝ) ≤ 500).trans gap)
    _ = _ := by rw [mul_assoc, sub_mul, div_mul_cancel₀ _ hi.1.ne']
  simp only [PiLp.add_apply] at this
  linarith only [ha, hb, this]

end OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple

/-!
## Re-splitting preserves the seed's geometric payload

The localized first factor uses only the middle piece. This is safe because the product
of any discarded piece with the anchor has spectrum missing all endpoints, by separation
(`pass_mul_y`). Cf. (a:bitanchor).
-/
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.SeedBank

open NumberField OAI.NumberTheory.Transcendence.Tensor

variable {K : Type} [Field K] [NumberField K] {q m n C : ℕ}
variable {E : Type} {V : View Plane E} {o : Sig n E (𝓞 K)} {S : SeedBank K n E}

theorem pass_mul_y
    (h : S.Raw q m C V o) (hq : 1 ≤ (q : ℝ)) {x : E → 𝓞 K}
    {U : Cell} (hx : V.center.HoldsOn U x)
    (hw : ∀ p : Plane, S.M ^ 10 * ‖p‖ ≤ U.support p)
    {k : Type} [Field k] {A : SpectralAlgebra k m} {t : CoreTest K A E} (ht : t.Available V)
    (i : S.W) (j : Fin n) {P : Momentum} (hp : (S.Iw i).Endpoint P) :
    A.Pass m (t.eval (x * S.y i j)) P := by
  rw [map_mul]
  intro hprod
  obtain ⟨X, Y, _, _, hs, hx', hy, _⟩ := A.product hprod
  obtain ⟨p, r, hu, hv, hi⟩ := hs.realize
    (ht.eventually_support_le hx hx')
    (ht.eventually_support_le (h.holds_y i j) hy)
    ((S.Iw i).stable_endpoint.eventually hp)
  obtain ⟨⟨h₀, _⟩, hinter⟩ := ClockSector.endpoint_of.mp hi
  have h₁ : (3 : ℝ) / 4 ≤ 1 := by norm_num
  exact (h.sectors i).separate hq h.M_lower
    ((hw p).trans (hu.trans h₁))
    (fun no ↦ (h.y_wall i r no).trans (hv.trans h₁)) h₀ hinter

theorem raw_le_split (hM : 1 ≤ S.M) (hm : 1 ≤ (m : ℝ)) :
    S.M ^ 10 ≤ splitZ m S.M := by
  calc
    S.M ^ 10 ≤ S.M ^ 60 := pow_le_pow_right₀ hM (by decide)
    _ ≤ _ := pow_le_pow_left₀ (by linarith)
      (le_mul_of_one_le_left (by linarith) hm) _

/-- Convert a raw payload to a localized one by re-splitting its first packets. -/
theorem resplit (h : S.Raw q m C V o) (hq : 1 ≤ (q : ℝ)) (hm : 1 ≤ (m : ℝ))
    (U : S.X → Fan.Bin 1 → Cell)
    (hU : ∀ i b (p : Plane), p ∉ (S.Ix i).fan.inside b →
      splitZ m S.M * ‖p‖ ≤ (U i b).support p)
    (z : S.X → Fin n → Fan.Bin 1 → E → 𝓞 K)
    (sum : ∀ i j, ∑ b, z i j b = S.x i j)
    (holds : ∀ i j b, V.center.HoldsOn (S.Ux i ⊔ U i b : Cell) (z i j b))
    (width : ∀ i j b e, WidthLE (z i j b e) (Real.log m ^ C)) :
    ∃ S' : SeedBank K n E, S'.Valid q m C V o := by
  classical
  let c : Fan.Bin 1 := .mid 0
  -- Every discarded piece has large support everywhere.
  have large (i : S.X) (b) (hb : b ≠ c) (p : Plane) :
      S.M ^ 10 * ‖p‖ ≤ (S.Ux i ⊔ U i b : Cell).support p := by
    by_cases hi : (S.Ix i).interior p
    · have hc : p ∈ (S.Ix i).fan.inside c := ClockSector.mem_inside_fan_mid.mpr hi
      have hZ := raw_le_split (show 1 ≤ S.M by linarith [h.M_lower]) hm
      apply (mul_le_mul_of_nonneg_right hZ (norm_nonneg p)).trans
      apply (hU i b p ?_).trans (Cell.support_mono le_sup_right p)
      exact fun h' ↦ hb (Fan.unique _ h' (Fan.inside_subset_cover _ _ hc))
    · exact (h.x_wall i p hi).trans (Cell.support_mono le_sup_left p)
  -- Keep only the middle sector.
  let S' : SeedBank K n E :=
    { S with
      x i j := z i j c
      Ux i := S.Ux i ⊔ U i c }
  refine ⟨S', { h with
    width_x i j := width i j c
    holds_x i j := holds i j c
    x_wall i p hp := ?_
    agree := ?_ }⟩
  · exact (hU i c p (hp <| ClockSector.mem_inside_fan_mid.mp ·)).trans
      (Cell.support_mono le_sup_right p)
  · intro k _ A t ht i j P hp
    have hd : ∑ b ∈ Finset.univ.erase c, z (S.key i) j b = S.x (S.key i) j - z (S.key i) j c := by
      rw [← sum]
      exact Finset.sum_erase_eq_sub (Finset.mem_univ _)
    have hw :
        S'.w i j - S'.x (S'.key i) j * S'.y i j =
        (S.w i j - S.x (S.key i) j * S.y i j) +
          ∑ b ∈ Finset.univ.erase c, z (S.key i) j b * S.y i j := by
      rw [← Finset.sum_mul, hd, sub_mul, ← add_sub_assoc, sub_add_cancel]
    rw [hw, map_add, map_sum]
    refine (h.agree t ht i j P hp).add (A.pass_sum (fun b hb ↦ ?_))
    exact pass_mul_y h hq (holds _ j b) (large _ b (Finset.mem_erase.mp hb).1) ht i j hp

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.SeedBank

/-!
## Precision for re-splitting

Numerical bounds used to strengthen a high seed's wall.
-/

/-! ## Production of localized seeds -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open Birth NumberField Primes

variable {K : Type} [Field K] [NumberField K] {n C : ℕ}

namespace SeedBank

/-- Do the re-splits and keep the right sectors. -/
theorem exists_split_q846_oai {S : State} {q m : ℕ}
    {o : Sig n S.E (𝓞 K)} {bank : SeedBank K n S.E}
    (h : bank.Raw q m C S.view o)
    (hq : 1 ≤ (q : ℝ)) (hm : 1 ≤ m) (hl : 1 ≤ Real.log m)
    {B : ℝ} (sp : Fan.Splitting K B) (hB : 1 ≤ B)
    (hz : ((m : ℝ) * (m : ℝ) ^ C) ^ 60 ≤ B) (hw : Real.log m ^ C ≤ B)
    (hc : Real.log m ^ C + 10000 * Real.log B ^ 2 ≤ Real.log m ^ (C + 5)) :
    ∃ (T : State) (f : Hom S T), Born f (n * ((m : ℝ) ^ C * (1 / B))) ∧
      ∃ b : SeedBank K n T.E, b.Valid q m (C + 5) T.view (fun i ↦ o i ∘ f) := by
  have hl0 : 0 ≤ Real.log m ^ C := pow_nonneg (by linarith) _
  -- Choose fan walls independent of lane.
  choose U wall split using
    fun i : bank.X ↦ sp.split (bank.Ix i).fan (by simpa using hB)
  obtain ⟨T, f, hf, z, hsplit⟩ := Can.pi fun k : bank.X × Fin n ↦
    split k.1 S _ _ hl0 hw (h.width_x k.1 k.2) (h.holds_x k.1 k.2)
  specialize hsplit T (.id T)
  refine ⟨T, f, hf.mono ?_, ?_⟩
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    rw [mul_comm _ (n : ℝ), mul_assoc]
    have hb : 0 < B := by linarith
    gcongr
    exact_mod_cast h.card_X
  have hr : (bank.pull f).Raw q m (C + 5) T.view (fun i ↦ o i ∘ f) :=
    (h.mono hm hl (Nat.le_add_right ..)).pull f.map
  apply resplit hr hq (by exact_mod_cast hm) U _ (fun i j b e ↦ z e (i, j) b)
  · intro i j
    funext e
    rw [Finset.sum_apply]
    exact (hsplit (i, j)).1 e
  · exact fun i j ↦ (hsplit (i, j)).2.1
  · exact fun i j b e ↦ ((hsplit (i, j)).2.2 e b).mono hc
  · intro i b p hp
    apply le_trans _ (wall i b p hp)
    refine mul_le_mul_of_nonneg_right (le_trans ?_ hz) (norm_nonneg _)
    change ((m : ℝ) * bank.M) ^ 60 ≤ _
    have : 0 ≤ bank.M := by linarith [h.M_lower]
    gcongr
    exact h.M_upper

end SeedBank

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.SeedBank.exists_split_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.SeedBank.exists_split_q846_oai
