-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.construct_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T15:43:16.955595+00:00
-- url     : https://prove2.me/submissions/01c400a2-2598-4aca-b58b-07aa1ef5ed4b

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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_20.hex_e2.Def_OAIQ846ER022
import Definitions.hex_de.hex_5a.Def_OAIQ846ER024
import Definitions.hex_ab.hex_eb.Def_OAIQ846ER034
import Definitions.hex_1b.hex_1e.Def_OAIQ846ER035
import Theorems.hex_ad.hex_1e.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Build_Width_sub_q846
import Theorems.hex_33.hex_4a.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Build_toolkit_q846

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Label_Holds
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

namespace View
variable {E : Type}

variable {E' X Y Z : Type}

variable {V W : View Plane E} {s : Plane} {x : E → X} {y : E → Y}

namespace Holds

lemma pair (hx : V.Holds s x) (hy : V.Holds s y) :
    V.Holds s (fun e => (x e, y e)) :=
  hx.combine hy fun _ _ ex ey => Prod.ext ex ey

lemma map₂ (hx : V.Holds s x) (hy : V.Holds s y) (f : X → Y → Z) :
    V.Holds s (fun e => f (x e) (y e)) :=
  (hx.pair hy).map (fun z => f z.1 z.2)

/-- Combining a finite family. -/
lemma pi {ι : Type} [Finite ι] {X : ι → Type} {x : ∀ i, E → X i}
    (hx : ∀ i, V.Holds s (x i)) :
    V.Holds s (fun e i => x i e) := by
  classical
  cases nonempty_fintype ι
  have aux (t : Finset ι) : V.Holds s (fun e (i : t) => x i e) := by
    induction t using Finset.induction_on with
    | empty =>
      apply actual
      intro _ _ _
      funext i
      exact (Finset.notMem_empty _ i.property).elim
    | @insert i t _ ih =>
      apply combine (hx i) ih
      intro e e' hi ht
      funext j
      obtain ⟨j, hj⟩ := j
      rcases Finset.mem_insert.mp hj with rfl | h
      · exact hi
      · exact congrFun ht ⟨j, h⟩
  exact (aux Finset.univ).map fun u i => u ⟨i, Finset.mem_univ _⟩

end Holds

lemma holds_const (V : View Plane E) (s : Plane) (x : X) : V.Holds s (fun _ => x) :=
  .actual fun _ _ _ => rfl

namespace HoldsOn
variable {S : Set Plane}

lemma map₂ (hx : V.HoldsOn S x) (hy : V.HoldsOn S y) (f : X → Y → Z) :
    V.HoldsOn S (fun e => f (x e) (y e)) :=
  fun s hs => (hx s hs).map₂ (hy s hs) f

lemma pi {ι : Type} [Finite ι] {X : ι → Type} {x : ∀ i, E → X i}
    (hx : ∀ i, V.HoldsOn S (x i)) :
    V.HoldsOn S (fun e i => x i e) :=
  fun s hs => Holds.pi fun i => hx i s hs

end HoldsOn

end View
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_Geometry_Base
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_toPL _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.cell_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Centered polytopes

Instance and API patterns after Mathlib (notably Analysis/Convex/Body.lean,
Paul A. Reichert 2022, Apache 2.0).

A `Cell` is a plane polytope containing 0; ordered by inclusion.
`Cell.hull s` always includes zero; `Cell.vertices` is a canonical generating
set (all extreme points, not necessarily including zero).

Addition is Minkowski sum, supremum is convex hull of union,
and scalar multiplication (all real scalars) is scaling from 0.
Intersection will be provided separately.
-/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor
open scoped Pointwise NNReal Classical

namespace Cell

variable (K L : Cell)

/-! ### Vertices -/

/-! ### Radius -/

/-! ### Supremum and bottom -/

/-! ### Cells generated by finite sets -/

lemma hull_le {s : Finset Plane} {K : Cell} : hull s ≤ K ↔ ∀ x ∈ s, x ∈ K :=
  ⟨fun h _ hx => h (mem_hull hx),
   fun h => convexHull_min (Set.insert_subset K.zero_mem fun _ => h _) K.convex⟩

@[simp] lemma hull_vertices : hull K.vertices = K :=
  le_antisymm (hull_le.mpr fun _ hx => K.vertices_subset hx)
    ((K.vertices_subset_iff (hull _).convex).mp (fun _ hx => mem_hull hx))

@[simp] lemma seg_le {x : Plane} {K : Cell} : seg x ≤ K ↔ x ∈ K := by
  show hull {x} ≤ K ↔ x ∈ K
  rw [hull_le]; simp

@[simp] lemma seg_zero : seg 0 = 0 := le_antisymm (by simp) (Cell.zero_le _)

/-! ### Minkowski sum and dilation -/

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
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Primes_Digit_Width
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Width API

The second argument of `WidthLE` is the *log* width. As in the manuscript's
“Widths and representatives”, bounds concern all the embeddings. We allow
negative log width in this predicate alone; when using a nonnegative budget,
impose nonnegativity separately.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

namespace WidthLE

section Semiring

variable {R : Type*} [Semiring R] {x y : R} {h k : ℝ}

variable {ι : Type*} {s : Finset ι} {f : ι → R}

lemma sum_of_le {u : ι → ℝ} (hf : ∀ i ∈ s, WidthLE (f i) (u i))
    (hs : ∑ i ∈ s, Real.exp (u i) ≤ Real.exp h) : WidthLE (∑ i ∈ s, f i) h := by
  intro σ
  rw [map_sum]
  exact (norm_sum_le_of_le _ (fun i hi => hf i hi σ)).trans hs

lemma sum_of_card (hf : ∀ i ∈ s, WidthLE (f i) h)
    (hs : s.card ≤ Real.exp k) : WidthLE (∑ i ∈ s, f i) (h + k) := by
  apply sum_of_le hf
  rw [Finset.sum_const, nsmul_eq_mul, Real.exp_add, mul_comm]
  exact mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le

end Semiring

end WidthLE

open NumberField

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Birth_Square
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.seg_le _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.seg_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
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

theorem Can.mono (h : Can S ε P) (hε : ε ≤ δ) : Can S δ P := by
  obtain ⟨T, f, hb, hx⟩ := h
  exact ⟨T, f, hb.mono hε, hx⟩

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
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Geometry_Defs
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_toPL _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.cell_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Window.trims_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.mem_retained _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Holding geometry of a pulse

Common geometry for the pulse circuit syntax, construction, propagation,
and tangent calculation. See "The circuit" in t:unary.

Some cells are also needed as explicit configurations of sites:
`K0sites` for comparison in the mirror bound, `Kin` for input labels, and
`S` for the controller.
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
namespace Params

open scoped Classical

variable {q : ℕ} (p : Params q)

/-! ### Elementary inclusions -/

theorem Kcom_le_Kin : p.Kcom ≤ p.Kin := by
  suffices h : p.common ⊆ p.Kinsites from
    Cell.hull_le.mpr fun _ hx => Cell.mem_hull (h hx)
  simp [Finset.subset_iff, common, Kinsites, K0sites]

theorem Kcom_le_Kup : p.Kcom ≤ p.Kup := le_sup_left

theorem Kcom_le_Kdown : p.Kcom ≤ p.Kdown := le_sup_left

theorem Kcom_le_S : p.Kcom ≤ p.S :=
  Cell.hull_le.mpr fun _ hx => Cell.mem_hull (Finset.mem_union_left _ hx)

theorem Kup_le_S : p.Kup ≤ p.S := by
  refine sup_le p.Kcom_le_S (Cell.seg_le.mpr ?_)
  exact Cell.mem_hull (by simp [Ssites])

end Params

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_CircuitOps
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Holdings of pulse vectors
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

variable {q n : ℕ} {p : Params q} {E : Type} {V : View Plane E} {R : Type}
variable {U : Cell} {x y : Sig n E R}

theorem Held.mono (hx : Held V U x) {W : Cell} (h : W ≤ U) :
    Held V W x :=
  fun i z hz ↦ hx i z (h hz)

theorem Held.scramble (hx : Held V U x) {π : E → Equiv.Perm (Fin n)}
    (hπ : V.center.HoldsOn U π) :
    Held V U (scramble π x) :=
  fun i ↦ hπ.map₂ (.pi hx) (fun σ y ↦ y (σ.symm i))

variable [CommRing R]

theorem Held.zero : Held V U (0 : Sig n E R) :=
  fun _ _ _ ↦ V.center.holds_const _ _

theorem Held.add (hx : Held V U x) (hy : Held V U y) : Held V U (x + y) :=
  fun i ↦ (hx i).map₂ (hy i) (· + ·)

theorem Held.sub (hx : Held V U x) (hy : Held V U y) : Held V U (x - y) :=
  fun i ↦ (hx i).map₂ (hy i) (· - ·)

theorem Held.mul (hx : Held V U x) (hy : Held V U y) : Held V U (x * y) :=
  fun i ↦ (hx i).map₂ (hy i) (· * ·)

theorem Held.sum {I : Type} {t : Finset I} {z : I → Sig n E R}
    (hz : ∀ i ∈ t, Held V U (z i)) :
    Held V U (∑ i ∈ t, z i) :=
  Finset.sum_induction _ _ (fun _ _ ↦ Held.add) .zero hz

omit [CommRing R] in
theorem Setup.hctrl_inv (s : Setup p V n R) : V.center.HoldsOn p.S (s.ctrl⁻¹) :=
  s.hctrl.map (·⁻¹)

omit [CommRing R] in
theorem Setup.hctrl_com (s : Setup p V n R) : V.center.HoldsOn p.Kcom s.ctrl :=
  fun z hz ↦ s.hctrl z (p.Kcom_le_S hz)

omit [CommRing R] in
theorem Setup.held_b (s : Setup p V n R) : Held V p.Kcom s.b :=
  (s.hY.mono p.Kcom_le_Kin).scramble s.hctrl_com

theorem Branch.Valid.held_out {g : Branch p n E R} {W X Y}
    (hg : g.Valid V W U X Y) (d : ℕ) :
    Held V p.Kcom (g.out d) := by
  unfold Branch.out
  exact .sum fun i _ ↦ .sum fun j _ ↦ .sum fun l _ ↦ (hg.held_w i j l).mono le_sup_left

variable {s : Setup p V n R} {u a v : Sig n E R} {d : ℕ}

theorem Fork.Valid.held_raw {f : Fork p n E R} (hf : f.Valid s a v) (d : ℕ) :
    Held V p.Kcom (f.raw s.ctrl d) :=
  ((hf.fst.held_out d).scramble s.hctrl_com).sub (hf.snd.held_out d)

theorem Run.initial (hr : Run s u a d v) : Gap p V s.b u a := by
  induction hr with
  | start sp => exact sp
  | step _ _ _ ih => exact ih

theorem Run.held (hr : Run s u a d v) : Held V p.Kup v := by
  cases hr with
  | start sp => exact sp.held_up
  | step _ _ sp => exact sp.held_up

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Inference rules for `scl`

First the log-linear rules, then some for asymptotics. Finally define
the shared metavocabulary for the solver (`Pf`, `Rule`, `Edges`, `LP`).

We use a single logarithm `L` globally within a problem. It transforms
products into sums; we choose its scale (base 2 or natural) according to
the input. Like Mathlib's logarithm, it is even and zero at zero.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Rules

variable {b : Bool} {x y : ℝ}

local infixl:65 " +ₗ " => RealTerm.add
local infix:70 " ⋆ₗ " => RealTerm.scale

-- The shape of the following lemmas is used by a light-weight rule parser.
section

theorem max_rules (x y : ℝ) :
    x ≤ max x y ∧ y ≤ max x y ∧
    (x ≤ y → max x y = y) ∧ (y ≤ x → max x y = x) :=
  ⟨le_max_left .., le_max_right .., max_eq_right, max_eq_left⟩

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

theorem log_two_false :
    69 ⋆ₗ 1 < 100 ⋆ₗ L false 2 ∧ 100 ⋆ₗ L false 2 < 70 ⋆ₗ 1 := by
  simp [RealTerm.scale, L_eq, den]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem exp_false (x : ℝ) : 0 < Real.exp x ∧ L false (Real.exp x) = x := by simp [L_eq, den, Real.exp_pos]

section Natural
variable (m n : ℕ)

theorem nat_add : ((m + n : ℕ):ℝ) = m +ₗ n := Nat.cast_add ..

theorem nat_ceil (x : ℝ) :
    x ≤ (⌈x⌉₊ : ℝ) ∧ (⌈x⌉₊ : ℝ) < (max x 0) +ₗ 1 ∧
    (x ≤ 0 → (⌈x⌉₊ : ℝ) = 0) := by
  refine ⟨Nat.le_ceil _, ?_, fun h => by simp [Nat.ceil_eq_zero.mpr h]⟩
  rcases le_total x 0 with h|h
  · simp [Nat.ceil_eq_zero.mpr h, max_eq_right h, RealTerm.add]
  · rw [max_eq_left h]; exact Nat.ceil_lt_add_one h
end Natural

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Rules
end

/-!
# More inference rules: asymptotics

At a generic point, event hypotheses can be used directly, and
a function tending to +infinity can beat any finite collection of
terms in the outer context—even after taking logs any fixed number
of times. We use a common threshold `t` enveloping such terms.
-/

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Scl_Generate
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Generating the log-linear diagram for `scl`

Given real comparisons, introduce LP variables for real expressions occurring
in them and for auxiliary expressions including logarithms. Add guarded
linear constraints (rules) by applying theorems about supported operations.

* `Gen.M`: builder monad. Intern real expressions as variables. Some light
  head normalization by *definitional* equality. Otherwise syntactic,
  except that definitional equality is also tried on apparent matches up to
  implicit/proof arguments.
* `lemmaAt`: apply rule theorem(s) based on the syntax. We assume standard
  instances, numerals etc. Proof checking up to Lean as usual.
* `visit`: emit rules based on the syntax, which can introduce more terms.
  E.g., a product will generally introduce logs — important for cancellation
  across inequalities with common factors. `close`: breadth-first expansion.
* Numerical coefficients: recognize some syntax trees as syntactically
  evaluating to rational numbers and shortcut this expansion (for speed
  and simplicity). In particular, multiplying by the coefficient gives
  a linear equation, recorded without conditions or auxiliary quantities.
  Preserve the log aspect too, with approximation of logs of constants.
* `deepen`: heuristically add more logs, increasing coverage where log
  cuts could help.
* `Monomial`: short AC product keys with proofs.
* `Expand`:
  * lift "rewrites" such as x = y + z (a rule on linear terms, possibly
    guarded) to products: from a product involving x add the corresponding
    products involving y and z, and a rule by distributivity. Don't go
    for full expansion; do some of it when it seems affordable.
  * create explicit "gap" terms (`gapsFor`), especially for asymptotics
    with exponents known strictly ordered. E.g., with a < b, this can
    help show that b log x beats a log x by a lot.
-/


/-!
# Distributivity

The diagram already supports scale-separated inequalities through
logs even without using distributivity explicitly. Here we target
tighter ones and exact cancellation, by lifting linear relations
to products. A particularly important case: the law of exponents
`L(x^(a+b)) = (a+b)*Lx = a*Lx + b*Lx`.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl.Monomial

section

namespace Proof

theorem left (x : ℝ) : 1 * x = x := one_mul x
theorem right (x : ℝ) : x * 1 = x := mul_one x
theorem single (x : ℝ) : x = x * 1 := (mul_one x).symm

theorem takeL (x a b c : ℝ) (h : a * b = c) : (x * a) * b = x * c := by rw [mul_assoc, h]
theorem takeR (x a b c : ℝ) (h : a * b = c) : a * (x * b) = x * c := by rw [mul_left_comm, h]
theorem merge (x y a b c : ℝ) (e : x = a) (f : y = b) (h : a * b = c) : x * y = c := by rw [e, f, h]
theorem join (x y z : ℝ) (e : x = z) (f : y = z) : x = y := e.trans f.symm

end Proof

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Monomial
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
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Geometry_BinGeometry
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Geometry of the regular bins

* Bin count and width bounds.
* Open sector characterization.
* Negative and positive input bins.
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Set
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

variable {q : ℕ} (p : Params q)

theorem card_bin : Fintype.card p.Bin = p.count + 3 := Fan.Bin.card

private theorem ec5220_1133_1_20 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B_ge q p

private theorem ec5220_1133_1_33 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), @Even Nat instAddNat n → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) n)) (@LT.lt Real Real.instLT (ec5220_1133_1_14 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) n)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec5220_1133_1_14 q p)

private theorem ec5220_1133_1_61 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_14 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_14 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_14 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_14 q p) → @LE.le Real Real.instLE (ec5220_1133_1_14 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec5220_1133_1_14 q p)

private theorem ec5220_1133_1_154 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 625) (nat_lit 4) (nat_lit 5) (@Eq.refl Bool Bool.true)

private theorem ec5220_1133_1_165 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec5220_1133_1_113), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_113 s ec5220_1133_1_113 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec5220_1133_1_113

private theorem ec5220_1133_1_166 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) ec5220_1133_1_107) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 212628) ec5220_1133_1_107 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 212628) ec5220_1133_1_107 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 212628) ec5220_1133_1_107 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 212628) ec5220_1133_1_107 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 212628) ec5220_1133_1_107

private theorem ec5220_1133_1_171 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) ec5220_1133_1_107) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec5220_1133_1_107 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212628) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec5220_1133_1_107 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 212628) ec5220_1133_1_107

private theorem ec5220_1133_1_182 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec5220_1133_1_105) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec5220_1133_1_105 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec5220_1133_1_105 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_105 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1956) ec5220_1133_1_105

private theorem ec5220_1133_1_186 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) ec5220_1133_1_107), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec5220_1133_1_107 s ec5220_1133_1_107 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 212628) ec5220_1133_1_107

private theorem ec5220_1133_1_190 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec5220_1133_1_105) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec5220_1133_1_105 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec5220_1133_1_105 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_105 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1956) ec5220_1133_1_105

private theorem ec5220_1133_1_191 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) ec5220_1133_1_107) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec5220_1133_1_107 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212628) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 212628) ec5220_1133_1_107 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_107 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 212628) ec5220_1133_1_107

private theorem ec5220_1133_1_193 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec5220_1133_1_113) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_113 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec5220_1133_1_113 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_113 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec5220_1133_1_113

private theorem ec5220_1133_1_194 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec5220_1133_1_105) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec5220_1133_1_105 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec5220_1133_1_105 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1956) ec5220_1133_1_105 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec5220_1133_1_105 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 1956) ec5220_1133_1_105

private theorem ec5220_1133_1_196 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec5220_1133_1_113) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_113 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_113 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec5220_1133_1_113

private theorem ec5220_1133_1_200 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec5220_1133_1_105) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec5220_1133_1_105 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec5220_1133_1_105 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1956) ec5220_1133_1_105

private theorem ec5220_1133_1_202 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec5220_1133_1_105), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec5220_1133_1_105 s ec5220_1133_1_105 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1956) ec5220_1133_1_105

private theorem ec5220_1133_1_209 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) ec5220_1133_1_107) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec5220_1133_1_107 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212628) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 212628) ec5220_1133_1_107 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_107 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 212628) ec5220_1133_1_107

private theorem ec5220_1133_1_219 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec5220_1133_1_113) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_113 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec5220_1133_1_113 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_113 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec5220_1133_1_113

private theorem ec5220_1133_1_297 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) ec5220_1133_1_39) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec5220_1133_1_33 q p ec5220_1133_1_39 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 65))).1

private theorem ec5220_1133_1_298 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)

private theorem ec5220_1133_1_306 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)).1

private theorem ec5220_1133_1_345 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_14 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) ec5220_1133_1_55)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_14 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) ec5220_1133_1_55)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) ec5220_1133_1_55)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec5220_1133_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_14 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_14 q p) → @LE.le Real Real.instLE (ec5220_1133_1_14 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) ec5220_1133_1_55) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_61 q p ec5220_1133_1_55 (@Eq.refl Bool Bool.true)

private theorem ec5220_1133_1_349 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_14 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) ec5220_1133_1_39)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) ec5220_1133_1_39)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec5220_1133_1_39 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_14 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_14 q p) → @LE.le Real Real.instLE (ec5220_1133_1_14 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) ec5220_1133_1_39) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec5220_1133_1_61 q p ec5220_1133_1_39 (@Eq.refl Bool Bool.true)).2

private theorem ec5220_1133_1_350 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_14 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) ec5220_1133_1_55)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) ec5220_1133_1_55)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec5220_1133_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_14 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_14 q p) → @LE.le Real Real.instLE (ec5220_1133_1_14 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) ec5220_1133_1_55) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec5220_1133_1_345 q p).2

private theorem ec5220_1133_1_351 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_14 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) ec5220_1133_1_44)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) ec5220_1133_1_44)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec5220_1133_1_44 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_14 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_14 q p) → @LE.le Real Real.instLE (ec5220_1133_1_14 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) ec5220_1133_1_44) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec5220_1133_1_61 q p ec5220_1133_1_44 (@Eq.refl Bool Bool.true)).2

private theorem ec5220_1133_1_355 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) ec5220_1133_1_44)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec5220_1133_1_44 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_14 q p))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec5220_1133_1_351 q p).2.1

private theorem ec5220_1133_1_356 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) ec5220_1133_1_39)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec5220_1133_1_39 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_14 q p))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec5220_1133_1_349 q p).2.1

private theorem ec5220_1133_1_357 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) ec5220_1133_1_55)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec5220_1133_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_14 q p))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec5220_1133_1_350 q p).2.1

private theorem ec5220_1133_1_413 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec5220_1133_1_405 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_405 q p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_405 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec5220_1133_1_405 q p))) (And (@LT.lt Real Real.instLT (ec5220_1133_1_405 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec5220_1133_1_405 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_405 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec5220_1133_1_405 q p))) (@LE.le Real Real.instLE (ec5220_1133_1_405 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec5220_1133_1_405 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec5220_1133_1_405 q p)

private theorem ec5220_1133_1_418 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_405 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec5220_1133_1_405 q p))) (And (@LT.lt Real Real.instLT (ec5220_1133_1_405 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec5220_1133_1_405 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_405 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec5220_1133_1_405 q p))) (@LE.le Real Real.instLE (ec5220_1133_1_405 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec5220_1133_1_405 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec5220_1133_1_413 q p).2

private theorem ec5220_1133_1_419 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec5220_1133_1_405 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_405 q p))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec5220_1133_1_413 q p).1

private theorem ec5220_1133_1_429 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec5220_1133_1_135) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 3) ec5220_1133_1_69)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec5220_1133_1_135 ec5220_1133_1_69 Bool.false (nat_lit 3) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec5220_1133_1_50)

private theorem ec5220_1133_1_440 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec5220_1133_1_428 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_428 q p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_428 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec5220_1133_1_428 q p))) (And (@LT.lt Real Real.instLT (ec5220_1133_1_428 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec5220_1133_1_428 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_428 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec5220_1133_1_428 q p))) (@LE.le Real Real.instLE (ec5220_1133_1_428 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec5220_1133_1_428 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec5220_1133_1_428 q p)

private theorem ec5220_1133_1_447 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec5220_1133_1_428 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_428 q p))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec5220_1133_1_440 q p).1

private theorem ec5220_1133_1_448 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_428 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec5220_1133_1_428 q p))) (And (@LT.lt Real Real.instLT (ec5220_1133_1_428 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec5220_1133_1_428 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_428 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec5220_1133_1_428 q p))) (@LE.le Real Real.instLE (ec5220_1133_1_428 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec5220_1133_1_428 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec5220_1133_1_440 q p).2

private theorem ec5220_1133_1_460 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec5220_1133_1_451 q p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec5220_1133_1_451 q p)

private theorem ec5220_1133_1_480 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec5220_1133_1_397 ec5220_1133_1_58) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec5220_1133_1_58) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec5220_1133_1_58) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec5220_1133_1_397 ec5220_1133_1_58 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

private theorem ec5220_1133_1_494 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_68 ec5220_1133_1_431 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec5220_1133_1_68 ec5220_1133_1_431) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_68 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec5220_1133_1_68 ec5220_1133_1_431

private theorem ec5220_1133_1_496 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_68 ec5220_1133_1_431 ec5220_1133_1_68 ec5220_1133_1_431 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec5220_1133_1_68 ec5220_1133_1_431

private theorem ec5220_1133_1_499 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_68 ec5220_1133_1_431 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec5220_1133_1_68 ec5220_1133_1_431) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_68 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec5220_1133_1_68 ec5220_1133_1_431

private theorem ec5220_1133_1_503 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec5220_1133_1_411) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec5220_1133_1_69)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec5220_1133_1_411 ec5220_1133_1_69 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo

private theorem ec5220_1133_1_531 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec5220_1133_1_117 ec5220_1133_1_500 ec5220_1133_1_117 ec5220_1133_1_500 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 7312) ec5220_1133_1_117 ec5220_1133_1_500

private theorem ec5220_1133_1_532 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7312) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec5220_1133_1_117 ec5220_1133_1_500 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7312) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec5220_1133_1_117 ec5220_1133_1_500 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 7312) ec5220_1133_1_117 ec5220_1133_1_500

private theorem ec5220_1133_1_533 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7312) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec5220_1133_1_117 ec5220_1133_1_500 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7312) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7312) ec5220_1133_1_117 ec5220_1133_1_500) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_117 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 7312) ec5220_1133_1_117 ec5220_1133_1_500

private theorem ec5220_1133_1_535 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7312) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec5220_1133_1_117 ec5220_1133_1_500 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7312) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7312) ec5220_1133_1_117 ec5220_1133_1_500) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_117 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 7312) ec5220_1133_1_117 ec5220_1133_1_500

private theorem ec5220_1133_1_537 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec5220_1133_1_536 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec5220_1133_1_536 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec5220_1133_1_536

private theorem ec5220_1133_1_541 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec5220_1133_1_536 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec5220_1133_1_536 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec5220_1133_1_536

private theorem ec5220_1133_1_543 :
    @LE.le Real Real.instLE ec5220_1133_1_135 ec5220_1133_1_131 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec5220_1133_1_135 ec5220_1133_1_131 ec5220_1133_1_429

private theorem ec5220_1133_1_544 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec5220_1133_1_536 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec5220_1133_1_536 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec5220_1133_1_536

private theorem ec5220_1133_1_555 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec5220_1133_1_399 (ec5220_1133_1_401 q p)) (ec5220_1133_1_401 q p) Bool.false (nat_lit 2) (nat_lit 1) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec5220_1133_1_399 (ec5220_1133_1_401 q p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))

private theorem ec5220_1133_1_564 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec5220_1133_1_559 q p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec5220_1133_1_559 q p)

private theorem ec5220_1133_1_565 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_451 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_401 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_451 q p) → @LT.lt Real Real.instLT (ec5220_1133_1_401 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec5220_1133_1_451 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_401 q p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec5220_1133_1_451 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec5220_1133_1_401 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_451 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_401 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_451 q p) → @LE.le Real Real.instLE (ec5220_1133_1_401 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec5220_1133_1_451 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_401 q p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec5220_1133_1_451 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec5220_1133_1_401 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_451 q p) → @LE.le Real Real.instLE (ec5220_1133_1_451 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_401 q p) → @LE.le Real Real.instLE (ec5220_1133_1_401 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_451 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_401 q p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_451 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_401 q p)))))))))))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p)

private theorem ec5220_1133_1_573 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_451 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_401 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_451 q p) → @LE.le Real Real.instLE (ec5220_1133_1_401 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec5220_1133_1_451 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_401 q p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec5220_1133_1_451 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec5220_1133_1_401 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_451 q p) → @LE.le Real Real.instLE (ec5220_1133_1_451 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_401 q p) → @LE.le Real Real.instLE (ec5220_1133_1_401 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_451 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_401 q p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_451 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_401 q p)))))))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec5220_1133_1_565 q p).2.2.2.2

private theorem ec5220_1133_1_588 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec5220_1133_1_181 ec5220_1133_1_551 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2468) ec5220_1133_1_181 ec5220_1133_1_551) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_181 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2468) ec5220_1133_1_181 ec5220_1133_1_551

private theorem ec5220_1133_1_589 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec5220_1133_1_181 ec5220_1133_1_551 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec5220_1133_1_181 ec5220_1133_1_551 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2468) ec5220_1133_1_181 ec5220_1133_1_551

private theorem ec5220_1133_1_590 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec5220_1133_1_181 ec5220_1133_1_551 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2468) ec5220_1133_1_181 ec5220_1133_1_551) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_181 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2468) ec5220_1133_1_181 ec5220_1133_1_551

private theorem ec5220_1133_1_592 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec5220_1133_1_181 ec5220_1133_1_551 ec5220_1133_1_181 ec5220_1133_1_551 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2468) ec5220_1133_1_181 ec5220_1133_1_551

private theorem ec5220_1133_1_595 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec5220_1133_1_591 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec5220_1133_1_591 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec5220_1133_1_591

private theorem ec5220_1133_1_596 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec5220_1133_1_591 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec5220_1133_1_591 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec5220_1133_1_591 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec5220_1133_1_591

private theorem ec5220_1133_1_597 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec5220_1133_1_591 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec5220_1133_1_591 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec5220_1133_1_591

private theorem ec5220_1133_1_598 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec5220_1133_1_591 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec5220_1133_1_591 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec5220_1133_1_591

private theorem ec5220_1133_1_599 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec5220_1133_1_591 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec5220_1133_1_591 y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec5220_1133_1_591 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec5220_1133_1_591

private theorem ec5220_1133_1_604 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec5220_1133_1_95 ec5220_1133_1_566 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec5220_1133_1_95 ec5220_1133_1_566) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_95 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5776) ec5220_1133_1_95 ec5220_1133_1_566

private theorem ec5220_1133_1_605 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec5220_1133_1_95 ec5220_1133_1_566 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec5220_1133_1_95 ec5220_1133_1_566 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5776) ec5220_1133_1_95 ec5220_1133_1_566

private theorem ec5220_1133_1_606 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec5220_1133_1_95 ec5220_1133_1_566 ec5220_1133_1_95 ec5220_1133_1_566 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5776) ec5220_1133_1_95 ec5220_1133_1_566

private theorem ec5220_1133_1_610 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec5220_1133_1_95 ec5220_1133_1_566 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec5220_1133_1_95 ec5220_1133_1_566) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_95 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5776) ec5220_1133_1_95 ec5220_1133_1_566

private theorem ec5220_1133_1_611 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec5220_1133_1_600 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec5220_1133_1_600 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec5220_1133_1_600

private theorem ec5220_1133_1_612 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec5220_1133_1_600 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec5220_1133_1_600 y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec5220_1133_1_600 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec5220_1133_1_600

private theorem ec5220_1133_1_613 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec5220_1133_1_600 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec5220_1133_1_600 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec5220_1133_1_600

private theorem ec5220_1133_1_614 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 237768) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 237768) ec5220_1133_1_87 (ec5220_1133_1_574 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 237768) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 237768) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 237768) ec5220_1133_1_87 (ec5220_1133_1_574 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_87 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 237768) ec5220_1133_1_87 (ec5220_1133_1_574 q p)

private theorem ec5220_1133_1_615 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 696596) ec5220_1133_1_89 (ec5220_1133_1_571 q p) ec5220_1133_1_89 (ec5220_1133_1_571 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 696596) ec5220_1133_1_89 (ec5220_1133_1_571 q p)

private theorem ec5220_1133_1_616 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 457128) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 457128) ec5220_1133_1_119 (ec5220_1133_1_575 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 457128) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 457128) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 457128) ec5220_1133_1_119 (ec5220_1133_1_575 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_119 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 457128) ec5220_1133_1_119 (ec5220_1133_1_575 q p)

private theorem ec5220_1133_1_619 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 237768) ec5220_1133_1_87 (ec5220_1133_1_574 q p) ec5220_1133_1_87 (ec5220_1133_1_574 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 237768) ec5220_1133_1_87 (ec5220_1133_1_574 q p)

private theorem ec5220_1133_1_620 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 457128) ec5220_1133_1_119 (ec5220_1133_1_575 q p) ec5220_1133_1_119 (ec5220_1133_1_575 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 457128) ec5220_1133_1_119 (ec5220_1133_1_575 q p)

private theorem ec5220_1133_1_623 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec5220_1133_1_48 ec5220_1133_1_581 ec5220_1133_1_48 ec5220_1133_1_581 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40004) ec5220_1133_1_48 ec5220_1133_1_581

private theorem ec5220_1133_1_626 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec5220_1133_1_48 ec5220_1133_1_581 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec5220_1133_1_48 ec5220_1133_1_581) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_48 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40004) ec5220_1133_1_48 ec5220_1133_1_581

private theorem ec5220_1133_1_627 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 696596) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 696596) ec5220_1133_1_89 (ec5220_1133_1_571 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 696596) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 696596) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 696596) ec5220_1133_1_89 (ec5220_1133_1_571 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_89 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 696596) ec5220_1133_1_89 (ec5220_1133_1_571 q p)

private theorem ec5220_1133_1_628 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 457128) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 457128) ec5220_1133_1_119 (ec5220_1133_1_575 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 457128) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 457128) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 457128) ec5220_1133_1_119 (ec5220_1133_1_575 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_119 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 457128) ec5220_1133_1_119 (ec5220_1133_1_575 q p)

private theorem ec5220_1133_1_629 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec5220_1133_1_48 ec5220_1133_1_581 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec5220_1133_1_48 ec5220_1133_1_581) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_48 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40004) ec5220_1133_1_48 ec5220_1133_1_581

private theorem ec5220_1133_1_630 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 237768) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 237768) ec5220_1133_1_87 (ec5220_1133_1_574 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 237768) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 237768) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 237768) ec5220_1133_1_87 (ec5220_1133_1_574 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 237768) ec5220_1133_1_87 (ec5220_1133_1_574 q p)

private theorem ec5220_1133_1_632 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 237768) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 237768) ec5220_1133_1_87 (ec5220_1133_1_574 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 237768) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 237768) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 237768) ec5220_1133_1_87 (ec5220_1133_1_574 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_87 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 237768) ec5220_1133_1_87 (ec5220_1133_1_574 q p)

private theorem ec5220_1133_1_633 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 696596) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 696596) ec5220_1133_1_89 (ec5220_1133_1_571 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 696596) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 696596) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 696596) ec5220_1133_1_89 (ec5220_1133_1_571 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_89 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 696596) ec5220_1133_1_89 (ec5220_1133_1_571 q p)

private theorem ec5220_1133_1_636 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 696596) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 696596) ec5220_1133_1_89 (ec5220_1133_1_571 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 696596) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 696596) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 696596) ec5220_1133_1_89 (ec5220_1133_1_571 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 696596) ec5220_1133_1_89 (ec5220_1133_1_571 q p)

private theorem ec5220_1133_1_637 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 457128) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 457128) ec5220_1133_1_119 (ec5220_1133_1_575 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 457128) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 457128) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 457128) ec5220_1133_1_119 (ec5220_1133_1_575 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 457128) ec5220_1133_1_119 (ec5220_1133_1_575 q p)

private theorem ec5220_1133_1_638 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_625 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_625 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec5220_1133_1_625 q p)

private theorem ec5220_1133_1_639 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_624 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_624 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec5220_1133_1_624 q p)

private theorem ec5220_1133_1_640 :
    @LE.le Real Real.instLE ec5220_1133_1_69 ec5220_1133_1_411 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec5220_1133_1_411 ec5220_1133_1_69 ec5220_1133_1_503

private theorem ec5220_1133_1_641 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_625 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_625 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec5220_1133_1_625 q p)

private theorem ec5220_1133_1_642 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_625 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_625 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec5220_1133_1_625 q p)

private theorem ec5220_1133_1_643 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_617 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_617 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec5220_1133_1_617 q p)

private theorem ec5220_1133_1_644 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_624 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_624 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec5220_1133_1_624 q p)

private theorem ec5220_1133_1_645 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_617 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_617 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec5220_1133_1_617 q p)

private theorem ec5220_1133_1_646 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_624 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_624 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec5220_1133_1_624 q p)

private theorem ec5220_1133_1_647 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_617 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_617 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec5220_1133_1_617 q p)

private theorem ec5220_1133_1_650 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec5220_1133_1_428 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec5220_1133_1_448 q p).2.2.1 ((ec5220_1133_1_418 q p).2.2.1 (ec5220_1133_1_33 q p ec5220_1133_1_44 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 125))).1)

private theorem ec5220_1133_1_665 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec5220_1133_1_516) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec5220_1133_1_516 Bool.false (nat_lit 10000) (nat_lit 1) ec5220_1133_1_480

private theorem ec5220_1133_1_672 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec5220_1133_1_105 ec5220_1133_1_653 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec5220_1133_1_105 ec5220_1133_1_653 d t :=
  ec5220_1133_1_200 ec5220_1133_1_653

private theorem ec5220_1133_1_673 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42456055936) ec5220_1133_1_101 (ec5220_1133_1_656 q p) ec5220_1133_1_101 (ec5220_1133_1_656 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 42456055936) ec5220_1133_1_101 (ec5220_1133_1_656 q p)

private theorem ec5220_1133_1_674 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42456055936) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42456055936) ec5220_1133_1_101 (ec5220_1133_1_656 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42456055936) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42456055936) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42456055936) ec5220_1133_1_101 (ec5220_1133_1_656 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_101 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 42456055936) ec5220_1133_1_101 (ec5220_1133_1_656 q p)

private theorem ec5220_1133_1_675 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42456055936) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42456055936) ec5220_1133_1_101 (ec5220_1133_1_656 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42456055936) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42456055936) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42456055936) ec5220_1133_1_101 (ec5220_1133_1_656 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 42456055936) ec5220_1133_1_101 (ec5220_1133_1_656 q p)

private theorem ec5220_1133_1_676 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42456055936) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42456055936) ec5220_1133_1_101 (ec5220_1133_1_656 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42456055936) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42456055936) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42456055936) ec5220_1133_1_101 (ec5220_1133_1_656 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_101 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 42456055936) ec5220_1133_1_101 (ec5220_1133_1_656 q p)

private theorem ec5220_1133_1_677 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec5220_1133_1_105 ec5220_1133_1_653 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec5220_1133_1_105 ec5220_1133_1_653) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_105 d) :=
  ec5220_1133_1_182 ec5220_1133_1_653

private theorem ec5220_1133_1_678 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_559 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_451 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_559 q p) → @LT.lt Real Real.instLT (ec5220_1133_1_451 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec5220_1133_1_559 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_451 q p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec5220_1133_1_559 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec5220_1133_1_451 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_559 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_451 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_559 q p) → @LE.le Real Real.instLE (ec5220_1133_1_451 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec5220_1133_1_559 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_451 q p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec5220_1133_1_559 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec5220_1133_1_451 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_559 q p) → @LE.le Real Real.instLE (ec5220_1133_1_559 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_451 q p) → @LE.le Real Real.instLE (ec5220_1133_1_451 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_559 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_451 q p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_559 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_451 q p)))))))))))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p)

private theorem ec5220_1133_1_680 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec5220_1133_1_105 ec5220_1133_1_653 ec5220_1133_1_105 ec5220_1133_1_653 :=
  ec5220_1133_1_202 ec5220_1133_1_653

private theorem ec5220_1133_1_682 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec5220_1133_1_105 ec5220_1133_1_653 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec5220_1133_1_105 ec5220_1133_1_653) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_105 d) :=
  ec5220_1133_1_190 ec5220_1133_1_653

private theorem ec5220_1133_1_683 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec5220_1133_1_105 (ec5220_1133_1_657 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec5220_1133_1_105 (ec5220_1133_1_657 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_105 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_190 (ec5220_1133_1_657 q p)

private theorem ec5220_1133_1_686 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_679 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_679 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec5220_1133_1_679 q p)

private theorem ec5220_1133_1_687 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec5220_1133_1_105 (ec5220_1133_1_657 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec5220_1133_1_105 (ec5220_1133_1_657 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_105 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_182 (ec5220_1133_1_657 q p)

private theorem ec5220_1133_1_688 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_679 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_679 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec5220_1133_1_679 q p)

private theorem ec5220_1133_1_689 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec5220_1133_1_681 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec5220_1133_1_681 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec5220_1133_1_681

private theorem ec5220_1133_1_690 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec5220_1133_1_105 (ec5220_1133_1_657 q p) ec5220_1133_1_105 (ec5220_1133_1_657 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_202 (ec5220_1133_1_657 q p)

private theorem ec5220_1133_1_691 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec5220_1133_1_105 (ec5220_1133_1_657 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec5220_1133_1_105 (ec5220_1133_1_657 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_200 (ec5220_1133_1_657 q p)

private theorem ec5220_1133_1_692 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_679 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_679 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec5220_1133_1_679 q p)

private theorem ec5220_1133_1_693 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec5220_1133_1_681 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec5220_1133_1_681 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec5220_1133_1_681

private theorem ec5220_1133_1_695 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_685 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_685 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec5220_1133_1_685 q p)

private theorem ec5220_1133_1_696 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_559 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_451 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_559 q p) → @LE.le Real Real.instLE (ec5220_1133_1_451 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec5220_1133_1_559 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_451 q p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec5220_1133_1_559 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec5220_1133_1_451 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_559 q p) → @LE.le Real Real.instLE (ec5220_1133_1_559 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_451 q p) → @LE.le Real Real.instLE (ec5220_1133_1_451 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_559 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_451 q p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_559 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_451 q p)))))))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec5220_1133_1_678 q p).2.2.2.2

private theorem ec5220_1133_1_698 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_685 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_685 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec5220_1133_1_685 q p)

private theorem ec5220_1133_1_699 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_685 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_685 q p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_685 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec5220_1133_1_685 q p)

private theorem ec5220_1133_1_702 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec5220_1133_1_107 (ec5220_1133_1_664 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212628) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 212628) ec5220_1133_1_107 (ec5220_1133_1_664 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_107 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_209 (ec5220_1133_1_664 q p)

private theorem ec5220_1133_1_703 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec5220_1133_1_107 (ec5220_1133_1_664 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212628) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec5220_1133_1_107 (ec5220_1133_1_664 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_171 (ec5220_1133_1_664 q p)

private theorem ec5220_1133_1_704 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec5220_1133_1_107 (ec5220_1133_1_664 q p) ec5220_1133_1_107 (ec5220_1133_1_664 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_186 (ec5220_1133_1_664 q p)

private theorem ec5220_1133_1_705 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec5220_1133_1_107 (ec5220_1133_1_664 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212628) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 212628) ec5220_1133_1_107 (ec5220_1133_1_664 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_107 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_191 (ec5220_1133_1_664 q p)

private theorem ec5220_1133_1_707 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LE.le Real Real.instLE (ec5220_1133_1_700 q p) (@Nat.cast Real Real.instNatCast (@Nat.ceil Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder Real.instFloorRing) (ec5220_1133_1_700 q p)))) (And (@LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast (@Nat.ceil Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder Real.instFloorRing) (ec5220_1133_1_700 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Max.max Real Real.instMax (ec5220_1133_1_700 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (@LE.le Real Real.instLE (ec5220_1133_1_700 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@Nat.cast Real Real.instNatCast (@Nat.ceil Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder Real.instFloorRing) (ec5220_1133_1_700 q p))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_ceil (ec5220_1133_1_700 q p)

private theorem ec5220_1133_1_708 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_701 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_701 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec5220_1133_1_701 q p)

private theorem ec5220_1133_1_710 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec5220_1133_1_52 (ec5220_1133_1_694 q p) ec5220_1133_1_52 (ec5220_1133_1_694 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec5220_1133_1_52 (ec5220_1133_1_694 q p)

private theorem ec5220_1133_1_713 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec5220_1133_1_52 (ec5220_1133_1_694 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec5220_1133_1_52 (ec5220_1133_1_694 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_52 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec5220_1133_1_52 (ec5220_1133_1_694 q p)

private theorem ec5220_1133_1_714 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec5220_1133_1_52 (ec5220_1133_1_694 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec5220_1133_1_52 (ec5220_1133_1_694 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_52 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec5220_1133_1_52 (ec5220_1133_1_694 q p)

private theorem ec5220_1133_1_715 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_68 ec5220_1133_1_431 ec5220_1133_1_8 ec5220_1133_1_236 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec5220_1133_1_68 ec5220_1133_1_431 ec5220_1133_1_8 ec5220_1133_1_135 ec5220_1133_1_236 ec5220_1133_1_496

private theorem ec5220_1133_1_716 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_712 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec5220_1133_1_712 q p)

private theorem ec5220_1133_1_717 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_712 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec5220_1133_1_712 q p)

private theorem ec5220_1133_1_720 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec5220_1133_1_107 (ec5220_1133_1_697 q p) ec5220_1133_1_107 (ec5220_1133_1_697 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_186 (ec5220_1133_1_697 q p)

private theorem ec5220_1133_1_721 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec5220_1133_1_107 (ec5220_1133_1_697 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212628) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 212628) ec5220_1133_1_107 (ec5220_1133_1_697 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_107 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_191 (ec5220_1133_1_697 q p)

private theorem ec5220_1133_1_722 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec5220_1133_1_107 (ec5220_1133_1_697 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212628) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 212628) ec5220_1133_1_107 (ec5220_1133_1_697 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_107 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_209 (ec5220_1133_1_697 q p)

private theorem ec5220_1133_1_723 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec5220_1133_1_107 (ec5220_1133_1_697 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212628) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec5220_1133_1_107 (ec5220_1133_1_697 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_171 (ec5220_1133_1_697 q p)

private theorem ec5220_1133_1_724 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_719 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_719 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec5220_1133_1_719 q p)

private theorem ec5220_1133_1_729 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (c : Real), @LT.lt Real Real.instLT ec5220_1133_1_142 (ec5220_1133_1_706 q p) → @LE.le Real Real.instLE (ec5220_1133_1_706 q p) c → @LT.lt Real Real.instLT ec5220_1133_1_142 c :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec5220_1133_1_142 (ec5220_1133_1_706 q p)

private theorem ec5220_1133_1_731 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_679 q p) ec5220_1133_1_69 ec5220_1133_1_185 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_679 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec5220_1133_1_69) (Nat.mul n ec5220_1133_1_185) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_688 q p ec5220_1133_1_69 ec5220_1133_1_185

private theorem ec5220_1133_1_736 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec5220_1133_1_728 q p) ec5220_1133_1_50)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast (ec5220_1133_1_728 q p)) (@Nat.cast Real Real.instNatCast ec5220_1133_1_50)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add (ec5220_1133_1_728 q p) ec5220_1133_1_50

private theorem ec5220_1133_1_739 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_712 q p) ec5220_1133_1_294 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_712 q p) (Nat.mul (Nat.succ n) ec5220_1133_1_294) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec5220_1133_1_712 q p) ec5220_1133_1_294

private theorem ec5220_1133_1_752 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec5220_1133_1_117 ec5220_1133_1_500 ec5220_1133_1_56 ec5220_1133_1_402 :=
  ec5220_1133_1_532 ec5220_1133_1_56 ec5220_1133_1_37 ec5220_1133_1_402 ec5220_1133_1_531

private theorem ec5220_1133_1_753 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2637627396) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2637627396) ec5220_1133_1_66 (ec5220_1133_1_743 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2637627396) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2637627396) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2637627396) ec5220_1133_1_66 (ec5220_1133_1_743 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_66 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2637627396) ec5220_1133_1_66 (ec5220_1133_1_743 q p)

private theorem ec5220_1133_1_755 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2637627396) ec5220_1133_1_66 (ec5220_1133_1_743 q p) ec5220_1133_1_66 (ec5220_1133_1_743 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2637627396) ec5220_1133_1_66 (ec5220_1133_1_743 q p)

private theorem ec5220_1133_1_756 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2637627396) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2637627396) ec5220_1133_1_66 (ec5220_1133_1_743 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2637627396) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2637627396) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2637627396) ec5220_1133_1_66 (ec5220_1133_1_743 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_66 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2637627396) ec5220_1133_1_66 (ec5220_1133_1_743 q p)

private theorem ec5220_1133_1_759 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_754 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_754 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_754 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec5220_1133_1_754 q p)

private theorem ec5220_1133_1_761 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1322295288) ec5220_1133_1_42 (ec5220_1133_1_748 q p) ec5220_1133_1_42 (ec5220_1133_1_748 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1322295288) ec5220_1133_1_42 (ec5220_1133_1_748 q p)

private theorem ec5220_1133_1_762 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1322295288) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1322295288) ec5220_1133_1_42 (ec5220_1133_1_748 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1322295288) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1322295288) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1322295288) ec5220_1133_1_42 (ec5220_1133_1_748 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_42 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1322295288) ec5220_1133_1_42 (ec5220_1133_1_748 q p)

private theorem ec5220_1133_1_764 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1322295288) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1322295288) ec5220_1133_1_42 (ec5220_1133_1_748 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1322295288) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1322295288) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1322295288) ec5220_1133_1_42 (ec5220_1133_1_748 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_42 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1322295288) ec5220_1133_1_42 (ec5220_1133_1_748 q p)

private theorem ec5220_1133_1_768 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_763 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_763 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_763 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec5220_1133_1_763 q p)

private theorem ec5220_1133_1_769 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec5220_1133_1_559 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) (ec5220_1133_1_401 q p))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec5220_1133_1_559 q p) (ec5220_1133_1_401 q p) Bool.false (nat_lit 2) (nat_lit 0) (ec5220_1133_1_555 q p)

private theorem ec5220_1133_1_771 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_712 q p) ec5220_1133_1_354 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_712 q p) ec5220_1133_1_393 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_712 q p) (Nat.add ec5220_1133_1_354 ec5220_1133_1_393) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec5220_1133_1_712 q p) ec5220_1133_1_354 ec5220_1133_1_393

private theorem ec5220_1133_1_784 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2637627400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2637627400) ec5220_1133_1_112 (ec5220_1133_1_774 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2637627400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2637627400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2637627400) ec5220_1133_1_112 (ec5220_1133_1_774 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_112 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2637627400) ec5220_1133_1_112 (ec5220_1133_1_774 q p)

private theorem ec5220_1133_1_785 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2637627400) ec5220_1133_1_112 (ec5220_1133_1_774 q p) ec5220_1133_1_112 (ec5220_1133_1_774 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2637627400) ec5220_1133_1_112 (ec5220_1133_1_774 q p)

private theorem ec5220_1133_1_786 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2637627400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2637627400) ec5220_1133_1_112 (ec5220_1133_1_774 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2637627400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2637627400) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2637627400) ec5220_1133_1_112 (ec5220_1133_1_774 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2637627400) ec5220_1133_1_112 (ec5220_1133_1_774 q p)

private theorem ec5220_1133_1_787 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2637627400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2637627400) ec5220_1133_1_112 (ec5220_1133_1_774 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2637627400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2637627400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2637627400) ec5220_1133_1_112 (ec5220_1133_1_774 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_112 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2637627400) ec5220_1133_1_112 (ec5220_1133_1_774 q p)

private theorem ec5220_1133_1_789 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_788 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_788 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_788 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec5220_1133_1_788 q p)

private theorem ec5220_1133_1_790 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_788 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_788 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_788 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec5220_1133_1_788 q p)

private theorem ec5220_1133_1_801 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10586161184) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10586161184) ec5220_1133_1_99 (ec5220_1133_1_791 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10586161184) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10586161184) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10586161184) ec5220_1133_1_99 (ec5220_1133_1_791 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_99 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 10586161184) ec5220_1133_1_99 (ec5220_1133_1_791 q p)

private theorem ec5220_1133_1_802 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10586161184) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10586161184) ec5220_1133_1_99 (ec5220_1133_1_791 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10586161184) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10586161184) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10586161184) ec5220_1133_1_99 (ec5220_1133_1_791 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_99 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 10586161184) ec5220_1133_1_99 (ec5220_1133_1_791 q p)

private theorem ec5220_1133_1_803 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10586161184) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10586161184) ec5220_1133_1_99 (ec5220_1133_1_791 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10586161184) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10586161184) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10586161184) ec5220_1133_1_99 (ec5220_1133_1_791 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 10586161184) ec5220_1133_1_99 (ec5220_1133_1_791 q p)

private theorem ec5220_1133_1_806 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10586161184) ec5220_1133_1_99 (ec5220_1133_1_791 q p) ec5220_1133_1_99 (ec5220_1133_1_791 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 10586161184) ec5220_1133_1_99 (ec5220_1133_1_791 q p)

private theorem ec5220_1133_1_807 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_804 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_804 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec5220_1133_1_804 q p)

private theorem ec5220_1133_1_808 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_804 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_804 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec5220_1133_1_804 q p)

private theorem ec5220_1133_1_809 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_804 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_804 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec5220_1133_1_804 q p)

private theorem ec5220_1133_1_813 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5171072) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5171072) ec5220_1133_1_187 (ec5220_1133_1_799 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5171072) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5171072) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5171072) ec5220_1133_1_187 (ec5220_1133_1_799 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5171072) ec5220_1133_1_187 (ec5220_1133_1_799 q p)

private theorem ec5220_1133_1_814 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5171072) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5171072) ec5220_1133_1_187 (ec5220_1133_1_799 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5171072) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5171072) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5171072) ec5220_1133_1_187 (ec5220_1133_1_799 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_187 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5171072) ec5220_1133_1_187 (ec5220_1133_1_799 q p)

private theorem ec5220_1133_1_815 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5171072) ec5220_1133_1_187 (ec5220_1133_1_799 q p) ec5220_1133_1_187 (ec5220_1133_1_799 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5171072) ec5220_1133_1_187 (ec5220_1133_1_799 q p)

private theorem ec5220_1133_1_816 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5171072) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5171072) ec5220_1133_1_187 (ec5220_1133_1_799 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5171072) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5171072) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5171072) ec5220_1133_1_187 (ec5220_1133_1_799 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_187 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5171072) ec5220_1133_1_187 (ec5220_1133_1_799 q p)

private theorem ec5220_1133_1_817 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_811 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_811 q p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_811 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec5220_1133_1_811 q p)

private theorem ec5220_1133_1_818 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_811 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_811 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_811 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec5220_1133_1_811 q p)

private theorem ec5220_1133_1_819 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_811 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_811 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec5220_1133_1_811 q p)

private theorem ec5220_1133_1_820 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_811 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_811 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec5220_1133_1_811 q p)

private theorem ec5220_1133_1_821 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_811 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_811 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec5220_1133_1_811 q p)

private theorem ec5220_1133_1_822 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec5220_1133_1_181 ec5220_1133_1_551 ec5220_1133_1_91 ec5220_1133_1_501 :=
  ec5220_1133_1_589 ec5220_1133_1_91 ec5220_1133_1_35 ec5220_1133_1_501 ec5220_1133_1_592

private theorem ec5220_1133_1_824 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_804 q p) ec5220_1133_1_69 ec5220_1133_1_170 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_804 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec5220_1133_1_69) (Nat.mul n ec5220_1133_1_170) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_809 q p ec5220_1133_1_69 ec5220_1133_1_170

private theorem ec5220_1133_1_825 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec5220_1133_1_95 ec5220_1133_1_566 ec5220_1133_1_62 ec5220_1133_1_517 :=
  ec5220_1133_1_605 ec5220_1133_1_62 ec5220_1133_1_37 ec5220_1133_1_517 ec5220_1133_1_606

private theorem ec5220_1133_1_826 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2637627404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2637627404) ec5220_1133_1_120 (ec5220_1133_1_823 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2637627404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2637627404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2637627404) ec5220_1133_1_120 (ec5220_1133_1_823 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_120 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2637627404) ec5220_1133_1_120 (ec5220_1133_1_823 q p)

private theorem ec5220_1133_1_827 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2637627404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2637627404) ec5220_1133_1_120 (ec5220_1133_1_823 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2637627404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2637627404) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2637627404) ec5220_1133_1_120 (ec5220_1133_1_823 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2637627404) ec5220_1133_1_120 (ec5220_1133_1_823 q p)

private theorem ec5220_1133_1_828 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2637627404) ec5220_1133_1_120 (ec5220_1133_1_823 q p) ec5220_1133_1_120 (ec5220_1133_1_823 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2637627404) ec5220_1133_1_120 (ec5220_1133_1_823 q p)

private theorem ec5220_1133_1_830 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2637627404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2637627404) ec5220_1133_1_120 (ec5220_1133_1_823 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2637627404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2637627404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2637627404) ec5220_1133_1_120 (ec5220_1133_1_823 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_120 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2637627404) ec5220_1133_1_120 (ec5220_1133_1_823 q p)

private theorem ec5220_1133_1_831 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_829 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_829 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec5220_1133_1_829 q p)

private theorem ec5220_1133_1_832 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_811 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec5220_1133_1_69) ec5220_1133_1_247 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_811 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec5220_1133_1_69)) (Nat.mul n ec5220_1133_1_247) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_820 q p ec5220_1133_1_69 ec5220_1133_1_247

private theorem ec5220_1133_1_833 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 696596) ec5220_1133_1_89 (ec5220_1133_1_571 q p) ec5220_1133_1_67 (ec5220_1133_1_523 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_636 q p ec5220_1133_1_67 (ec5220_1133_1_41 q p) (ec5220_1133_1_523 q p) (ec5220_1133_1_615 q p)

private theorem ec5220_1133_1_834 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 237768) ec5220_1133_1_87 (ec5220_1133_1_574 q p) ec5220_1133_1_47 (ec5220_1133_1_525 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_630 q p ec5220_1133_1_47 (ec5220_1133_1_41 q p) (ec5220_1133_1_525 q p) (ec5220_1133_1_619 q p)

private theorem ec5220_1133_1_835 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 457128) ec5220_1133_1_119 (ec5220_1133_1_575 q p) ec5220_1133_1_49 (ec5220_1133_1_521 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_637 q p ec5220_1133_1_49 (ec5220_1133_1_41 q p) (ec5220_1133_1_521 q p) (ec5220_1133_1_620 q p)

private theorem ec5220_1133_1_836 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec5220_1133_1_117 ec5220_1133_1_500 ec5220_1133_1_4 ec5220_1133_1_270 :=
  ec5220_1133_1_532 ec5220_1133_1_4 ec5220_1133_1_35 ec5220_1133_1_270 ec5220_1133_1_752

private theorem ec5220_1133_1_837 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec5220_1133_1_48 ec5220_1133_1_581 ec5220_1133_1_18 ec5220_1133_1_275 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40004) ec5220_1133_1_48 ec5220_1133_1_581 ec5220_1133_1_18 ec5220_1133_1_516 ec5220_1133_1_275 ec5220_1133_1_623

private theorem ec5220_1133_1_850 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_844 q p) ec5220_1133_1_113 (ec5220_1133_1_844 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_165 (ec5220_1133_1_844 q p)

private theorem ec5220_1133_1_851 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_844 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_844 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_113 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_219 (ec5220_1133_1_844 q p)

private theorem ec5220_1133_1_852 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_844 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_844 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_113 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_193 (ec5220_1133_1_844 q p)

private theorem ec5220_1133_1_853 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_844 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_844 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_196 (ec5220_1133_1_844 q p)

private theorem ec5220_1133_1_854 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec5220_1133_1_105 ec5220_1133_1_653 ec5220_1133_1_51 ec5220_1133_1_406 :=
  ec5220_1133_1_672 ec5220_1133_1_51 ec5220_1133_1_520 ec5220_1133_1_406 ec5220_1133_1_680

private theorem ec5220_1133_1_855 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42456055936) ec5220_1133_1_101 (ec5220_1133_1_656 q p) ec5220_1133_1_45 (ec5220_1133_1_515 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_675 q p ec5220_1133_1_45 (ec5220_1133_1_416 q p) (ec5220_1133_1_515 q p) (ec5220_1133_1_673 q p)

private theorem ec5220_1133_1_856 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec5220_1133_1_105 (ec5220_1133_1_657 q p) ec5220_1133_1_51 (ec5220_1133_1_412 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_691 q p ec5220_1133_1_51 ec5220_1133_1_520 (ec5220_1133_1_412 q p) (ec5220_1133_1_690 q p)

private theorem ec5220_1133_1_860 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_859 q p) ec5220_1133_1_113 (ec5220_1133_1_859 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_165 (ec5220_1133_1_859 q p)

private theorem ec5220_1133_1_861 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_859 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_859 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_113 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_193 (ec5220_1133_1_859 q p)

private theorem ec5220_1133_1_862 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec5220_1133_1_93 (ec5220_1133_1_858 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec5220_1133_1_93 (ec5220_1133_1_858 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec5220_1133_1_93 (ec5220_1133_1_858 q p)

private theorem ec5220_1133_1_863 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec5220_1133_1_93 (ec5220_1133_1_858 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec5220_1133_1_93 (ec5220_1133_1_858 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_93 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec5220_1133_1_93 (ec5220_1133_1_858 q p)

private theorem ec5220_1133_1_864 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec5220_1133_1_93 (ec5220_1133_1_858 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec5220_1133_1_93 (ec5220_1133_1_858 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_93 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec5220_1133_1_93 (ec5220_1133_1_858 q p)

private theorem ec5220_1133_1_866 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_859 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_859 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_196 (ec5220_1133_1_859 q p)

private theorem ec5220_1133_1_868 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec5220_1133_1_107 (ec5220_1133_1_664 q p) ec5220_1133_1_54 (ec5220_1133_1_542 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_703 q p ec5220_1133_1_54 (ec5220_1133_1_415 q p) (ec5220_1133_1_542 q p) (ec5220_1133_1_704 q p)

private theorem ec5220_1133_1_869 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_859 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_859 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_113 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_219 (ec5220_1133_1_859 q p)

private theorem ec5220_1133_1_870 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec5220_1133_1_93 (ec5220_1133_1_858 q p) ec5220_1133_1_93 (ec5220_1133_1_858 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec5220_1133_1_93 (ec5220_1133_1_858 q p)

private theorem ec5220_1133_1_871 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_865 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec5220_1133_1_865 q p)

private theorem ec5220_1133_1_872 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_865 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_865 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_865 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec5220_1133_1_865 q p)

private theorem ec5220_1133_1_874 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec5220_1133_1_181 ec5220_1133_1_551 ec5220_1133_1_46 ec5220_1133_1_403 :=
  ec5220_1133_1_589 ec5220_1133_1_46 ec5220_1133_1_36 ec5220_1133_1_403 ec5220_1133_1_822

private theorem ec5220_1133_1_876 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec5220_1133_1_52 (ec5220_1133_1_694 q p)) (ec5220_1133_1_401 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_52 ec5220_1133_1_24) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_714 q p ec5220_1133_1_24 (ec5220_1133_1_401 q p) (ec5220_1133_1_579 q p) (ec5220_1133_1_710 q p)

private theorem ec5220_1133_1_877 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec5220_1133_1_52 (ec5220_1133_1_694 q p) ec5220_1133_1_24 (ec5220_1133_1_579 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec5220_1133_1_52 (ec5220_1133_1_694 q p) ec5220_1133_1_24 (ec5220_1133_1_401 q p) (ec5220_1133_1_579 q p) (ec5220_1133_1_710 q p)

private theorem ec5220_1133_1_878 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p) ec5220_1133_1_221 (ec5220_1133_1_873 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p)

private theorem ec5220_1133_1_880 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1322295308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1322295308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1322295308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_221 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p)

private theorem ec5220_1133_1_881 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1322295308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1322295308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1322295308) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p)

private theorem ec5220_1133_1_882 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1322295308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1322295308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1322295308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_221 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p)

private theorem ec5220_1133_1_883 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_879 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_879 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_879 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec5220_1133_1_879 q p)

private theorem ec5220_1133_1_884 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec5220_1133_1_107 (ec5220_1133_1_697 q p) ec5220_1133_1_54 (ec5220_1133_1_550 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_723 q p ec5220_1133_1_54 (ec5220_1133_1_445 q p) (ec5220_1133_1_550 q p) (ec5220_1133_1_720 q p)

private theorem ec5220_1133_1_887 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec5220_1133_1_95 ec5220_1133_1_566 ec5220_1133_1_11 ec5220_1133_1_239 :=
  ec5220_1133_1_605 ec5220_1133_1_11 ec5220_1133_1_411 ec5220_1133_1_239 ec5220_1133_1_825

private theorem ec5220_1133_1_888 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 237768) ec5220_1133_1_87 (ec5220_1133_1_574 q p) ec5220_1133_1_6 ec5220_1133_1_276 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_630 q p ec5220_1133_1_6 (ec5220_1133_1_417 q p) ec5220_1133_1_276 (ec5220_1133_1_834 q p)

private theorem ec5220_1133_1_889 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 457128) ec5220_1133_1_119 (ec5220_1133_1_575 q p) ec5220_1133_1_25 ec5220_1133_1_286 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_637 q p ec5220_1133_1_25 (ec5220_1133_1_415 q p) ec5220_1133_1_286 (ec5220_1133_1_835 q p)

private theorem ec5220_1133_1_890 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 696596) ec5220_1133_1_89 (ec5220_1133_1_571 q p) ec5220_1133_1_17 ec5220_1133_1_250 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_636 q p ec5220_1133_1_17 (ec5220_1133_1_416 q p) ec5220_1133_1_250 (ec5220_1133_1_833 q p)

private theorem ec5220_1133_1_891 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_879 q p) ec5220_1133_1_69 ec5220_1133_1_281 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_879 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec5220_1133_1_69) (Nat.mul n ec5220_1133_1_281) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec5220_1133_1_879 q p) ec5220_1133_1_69 ec5220_1133_1_281

private theorem ec5220_1133_1_894 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec5220_1133_1_105 ec5220_1133_1_653 ec5220_1133_1_2 ec5220_1133_1_255 :=
  ec5220_1133_1_672 ec5220_1133_1_2 ec5220_1133_1_34 ec5220_1133_1_255 ec5220_1133_1_854

private theorem ec5220_1133_1_896 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec5220_1133_1_105 (ec5220_1133_1_657 q p) ec5220_1133_1_2 ec5220_1133_1_255 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_691 q p ec5220_1133_1_2 (ec5220_1133_1_41 q p) ec5220_1133_1_255 (ec5220_1133_1_856 q p)

private theorem ec5220_1133_1_897 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec5220_1133_1_181 ec5220_1133_1_551 ec5220_1133_1_13 ec5220_1133_1_253 :=
  ec5220_1133_1_589 ec5220_1133_1_13 ec5220_1133_1_34 ec5220_1133_1_253 ec5220_1133_1_874

private theorem ec5220_1133_1_898 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42456055936) ec5220_1133_1_101 (ec5220_1133_1_656 q p) ec5220_1133_1_16 ec5220_1133_1_274 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_675 q p ec5220_1133_1_16 (ec5220_1133_1_404 q p) ec5220_1133_1_274 (ec5220_1133_1_855 q p)

private theorem ec5220_1133_1_899 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2637627396) ec5220_1133_1_66 (ec5220_1133_1_743 q p) ec5220_1133_1_27 ec5220_1133_1_277 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2637627396) ec5220_1133_1_66 (ec5220_1133_1_743 q p) ec5220_1133_1_27 (ec5220_1133_1_727 q p) ec5220_1133_1_277 (ec5220_1133_1_755 q p)

private theorem ec5220_1133_1_901 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1322295288) ec5220_1133_1_42 (ec5220_1133_1_748 q p) ec5220_1133_1_0 ec5220_1133_1_288 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1322295288) ec5220_1133_1_42 (ec5220_1133_1_748 q p) ec5220_1133_1_0 (ec5220_1133_1_732 q p) ec5220_1133_1_288 (ec5220_1133_1_761 q p)

private theorem ec5220_1133_1_902 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec5220_1133_1_107 (ec5220_1133_1_664 q p) ec5220_1133_1_30 ec5220_1133_1_295 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_703 q p ec5220_1133_1_30 (ec5220_1133_1_445 q p) ec5220_1133_1_295 (ec5220_1133_1_868 q p)

private theorem ec5220_1133_1_906 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec5220_1133_1_107 (ec5220_1133_1_697 q p) ec5220_1133_1_30 ec5220_1133_1_295 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_723 q p ec5220_1133_1_30 (ec5220_1133_1_473 q p) ec5220_1133_1_295 (ec5220_1133_1_884 q p)

private theorem ec5220_1133_1_907 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec5220_1133_1_52 (ec5220_1133_1_694 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec5220_1133_1_559 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_52 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_713 q p (nat_lit 1) (ec5220_1133_1_559 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec5220_1133_1_877 q p)

private theorem ec5220_1133_1_908 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2468) ec5220_1133_1_181 ec5220_1133_1_551) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec5220_1133_1_69) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_181 (nat_lit 1)) :=
  ec5220_1133_1_588 (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2468)) ec5220_1133_1_897

private theorem ec5220_1133_1_909 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2637627400) ec5220_1133_1_112 (ec5220_1133_1_774 q p) ec5220_1133_1_38 (ec5220_1133_1_747 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_786 q p ec5220_1133_1_38 ec5220_1133_1_135 (ec5220_1133_1_747 q p) (ec5220_1133_1_785 q p)

private theorem ec5220_1133_1_913 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42456055936) ec5220_1133_1_101 (ec5220_1133_1_656 q p)) ec5220_1133_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_101 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_674 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 42456055936)) (ec5220_1133_1_898 q p)

private theorem ec5220_1133_1_914 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10586161184) ec5220_1133_1_99 (ec5220_1133_1_791 q p) ec5220_1133_1_64 (ec5220_1133_1_661 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_803 q p ec5220_1133_1_64 (ec5220_1133_1_594 q p) (ec5220_1133_1_661 q p) (ec5220_1133_1_806 q p)

private theorem ec5220_1133_1_916 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5171072) ec5220_1133_1_187 (ec5220_1133_1_799 q p) ec5220_1133_1_106 (ec5220_1133_1_670 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_813 q p ec5220_1133_1_106 (ec5220_1133_1_594 q p) (ec5220_1133_1_670 q p) (ec5220_1133_1_815 q p)

private theorem ec5220_1133_1_918 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2637627396) ec5220_1133_1_66 (ec5220_1133_1_743 q p)) ec5220_1133_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_66 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_753 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2637627396)) (ec5220_1133_1_899 q p)

private theorem ec5220_1133_1_921 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2637627404) ec5220_1133_1_120 (ec5220_1133_1_823 q p) ec5220_1133_1_53 (ec5220_1133_1_660 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_827 q p ec5220_1133_1_53 (ec5220_1133_1_706 q p) (ec5220_1133_1_660 q p) (ec5220_1133_1_828 q p)

private theorem ec5220_1133_1_923 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2637627400) ec5220_1133_1_112 (ec5220_1133_1_774 q p) ec5220_1133_1_26 ec5220_1133_1_267 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_786 q p ec5220_1133_1_26 (ec5220_1133_1_732 q p) ec5220_1133_1_267 (ec5220_1133_1_909 q p)

private theorem ec5220_1133_1_924 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_844 q p) ec5220_1133_1_68 (ec5220_1133_1_744 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_853 q p ec5220_1133_1_68 (ec5220_1133_1_732 q p) (ec5220_1133_1_744 q p) (ec5220_1133_1_850 q p)

private theorem ec5220_1133_1_925 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10586161184) ec5220_1133_1_99 (ec5220_1133_1_791 q p) ec5220_1133_1_12 ec5220_1133_1_266 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_803 q p ec5220_1133_1_12 (ec5220_1133_1_582 q p) ec5220_1133_1_266 (ec5220_1133_1_914 q p)

private theorem ec5220_1133_1_926 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5171072) ec5220_1133_1_187 (ec5220_1133_1_799 q p) ec5220_1133_1_57 (ec5220_1133_1_552 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_813 q p ec5220_1133_1_57 (ec5220_1133_1_417 q p) (ec5220_1133_1_552 q p) (ec5220_1133_1_916 q p)

private theorem ec5220_1133_1_930 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_859 q p) ec5220_1133_1_68 (ec5220_1133_1_847 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_866 q p ec5220_1133_1_68 ec5220_1133_1_135 (ec5220_1133_1_847 q p) (ec5220_1133_1_860 q p)

private theorem ec5220_1133_1_931 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec5220_1133_1_93 (ec5220_1133_1_858 q p) ec5220_1133_1_52 (ec5220_1133_1_848 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_862 q p ec5220_1133_1_52 ec5220_1133_1_135 (ec5220_1133_1_848 q p) (ec5220_1133_1_870 q p)

private theorem ec5220_1133_1_933 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2637627404) ec5220_1133_1_120 (ec5220_1133_1_823 q p) ec5220_1133_1_29 ec5220_1133_1_257 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_827 q p ec5220_1133_1_29 (ec5220_1133_1_582 q p) ec5220_1133_1_257 (ec5220_1133_1_921 q p)

private theorem ec5220_1133_1_934 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p) ec5220_1133_1_98 (ec5220_1133_1_857 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_881 q p ec5220_1133_1_98 ec5220_1133_1_135 (ec5220_1133_1_857 q p) (ec5220_1133_1_878 q p)

private theorem ec5220_1133_1_936 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2637627400) ec5220_1133_1_112 (ec5220_1133_1_774 q p)) ec5220_1133_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_112 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_784 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2637627400)) (ec5220_1133_1_923 q p)

private theorem ec5220_1133_1_938 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10586161184) ec5220_1133_1_99 (ec5220_1133_1_791 q p)) ec5220_1133_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_99 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_801 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10586161184)) (ec5220_1133_1_925 q p)

private theorem ec5220_1133_1_940 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5171072) ec5220_1133_1_187 (ec5220_1133_1_799 q p) ec5220_1133_1_1 ec5220_1133_1_293 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_813 q p ec5220_1133_1_1 (ec5220_1133_1_473 q p) ec5220_1133_1_293 (ec5220_1133_1_926 q p)

private theorem ec5220_1133_1_943 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_844 q p)) (ec5220_1133_1_727 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_113 ec5220_1133_1_8) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_852 q p ec5220_1133_1_8 (ec5220_1133_1_727 q p) ec5220_1133_1_236 (ec5220_1133_1_924 q p)

private theorem ec5220_1133_1_944 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_844 q p) ec5220_1133_1_8 ec5220_1133_1_236 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_853 q p ec5220_1133_1_8 (ec5220_1133_1_727 q p) ec5220_1133_1_236 (ec5220_1133_1_924 q p)

private theorem ec5220_1133_1_946 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5171072) ec5220_1133_1_187 (ec5220_1133_1_799 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec5220_1133_1_69) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_187 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_814 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5171072)) (ec5220_1133_1_940 q p)

private theorem ec5220_1133_1_947 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_712 q p) (Nat.add ec5220_1133_1_296 ec5220_1133_1_97) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec5220_1133_1_712 q p) (ec5220_1133_1_414 q p) (ec5220_1133_1_559 q p) ec5220_1133_1_296 ec5220_1133_1_97 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec5220_1133_1_712 q p) (ec5220_1133_1_401 q p) ec5220_1133_1_212 (nat_lit 2) (ec5220_1133_1_713 q p ec5220_1133_1_24 (ec5220_1133_1_401 q p) (ec5220_1133_1_579 q p) (ec5220_1133_1_710 q p))) (ec5220_1133_1_714 q p (nat_lit 1) (ec5220_1133_1_559 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec5220_1133_1_877 q p)) (ec5220_1133_1_769 q p)

private theorem ec5220_1133_1_948 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) ec5220_1133_1_518 (ec5220_1133_1_945 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)

private theorem ec5220_1133_1_949 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108688) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108688) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108688) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)

private theorem ec5220_1133_1_950 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108688) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108688) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108688) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_518 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)

private theorem ec5220_1133_1_952 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108688) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108688) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108688) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_518 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)

private theorem ec5220_1133_1_953 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec5220_1133_1_951 q p)

private theorem ec5220_1133_1_954 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec5220_1133_1_951 q p)

private theorem ec5220_1133_1_955 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec5220_1133_1_951 q p)

private theorem ec5220_1133_1_956 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec5220_1133_1_951 q p)

private theorem ec5220_1133_1_957 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec5220_1133_1_951 q p)

private theorem ec5220_1133_1_958 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec5220_1133_1_951 q p)

private theorem ec5220_1133_1_959 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec5220_1133_1_951 q p)

private theorem ec5220_1133_1_960 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec5220_1133_1_951 q p)

private theorem ec5220_1133_1_961 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec5220_1133_1_951 q p)

private theorem ec5220_1133_1_963 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (ec5220_1133_1_41 q p) ec5220_1133_1_587 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (ec5220_1133_1_41 q p)) (Nat.mul n ec5220_1133_1_587) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_960 q p (ec5220_1133_1_41 q p) ec5220_1133_1_587

private theorem ec5220_1133_1_964 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec5220_1133_1_93 (ec5220_1133_1_858 q p) ec5220_1133_1_24 (ec5220_1133_1_749 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_862 q p ec5220_1133_1_24 (ec5220_1133_1_732 q p) (ec5220_1133_1_749 q p) (ec5220_1133_1_931 q p)

private theorem ec5220_1133_1_965 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_859 q p)) (ec5220_1133_1_732 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_113 ec5220_1133_1_8) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_861 q p ec5220_1133_1_8 (ec5220_1133_1_732 q p) (ec5220_1133_1_750 q p) (ec5220_1133_1_930 q p)

private theorem ec5220_1133_1_966 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_859 q p) ec5220_1133_1_8 (ec5220_1133_1_750 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_866 q p ec5220_1133_1_8 (ec5220_1133_1_732 q p) (ec5220_1133_1_750 q p) (ec5220_1133_1_930 q p)

private theorem ec5220_1133_1_967 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p) ec5220_1133_1_40 (ec5220_1133_1_772 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_881 q p ec5220_1133_1_40 (ec5220_1133_1_732 q p) (ec5220_1133_1_772 q p) (ec5220_1133_1_934 q p)

private theorem ec5220_1133_1_969 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p) ec5220_1133_1_19 ec5220_1133_1_232 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_881 q p ec5220_1133_1_19 (ec5220_1133_1_742 q p) ec5220_1133_1_232 (ec5220_1133_1_967 q p)

private theorem ec5220_1133_1_970 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec5220_1133_1_516 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40004) ec5220_1133_1_48 ec5220_1133_1_581 (Nat.add ec5220_1133_1_299 ec5220_1133_1_398) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec5220_1133_1_516 (nat_lit 0) (ec5220_1133_1_74 ec5220_1133_1_18) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec5220_1133_1_618) (ec5220_1133_1_629 ec5220_1133_1_18 ec5220_1133_1_516 ec5220_1133_1_275 ec5220_1133_1_623) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec5220_1133_1_618 ec5220_1133_1_299 ec5220_1133_1_398 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec5220_1133_1_618 ec5220_1133_1_213 Bool.true (nat_lit 9999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec5220_1133_1_618 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec5220_1133_1_69 (nat_lit 0) ec5220_1133_1_104 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec5220_1133_1_618) (ec5220_1133_1_626 (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec5220_1133_1_837) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec5220_1133_1_618 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) ec5220_1133_1_69) ec5220_1133_1_516 ec5220_1133_1_179 ec5220_1133_1_184 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec5220_1133_1_618 ec5220_1133_1_69 ec5220_1133_1_102 (nat_lit 10000) (ec5220_1133_1_629 (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec5220_1133_1_837)) (ec5220_1133_1_626 ec5220_1133_1_18 ec5220_1133_1_516 ec5220_1133_1_275 ec5220_1133_1_623) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec5220_1133_1_516 ec5220_1133_1_69 Bool.false (nat_lit 10000) (nat_lit 0) ec5220_1133_1_480)))

private theorem ec5220_1133_1_971 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec5220_1133_1_516) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_14 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec5220_1133_1_516 (ec5220_1133_1_14 q p) (ec5220_1133_1_20 q p) ec5220_1133_1_970

private theorem ec5220_1133_1_972 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec5220_1133_1_14 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec5220_1133_1_516 (ec5220_1133_1_14 q p) ec5220_1133_1_970 (ec5220_1133_1_20 q p)

private theorem ec5220_1133_1_973 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) ec5220_1133_1_39) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec5220_1133_1_349 q p).1 (ec5220_1133_1_972 q p)

private theorem ec5220_1133_1_974 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec5220_1133_1_428 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec5220_1133_1_448 q p).1 ((ec5220_1133_1_418 q p).1 ((ec5220_1133_1_351 q p).1 (ec5220_1133_1_972 q p)))

private theorem ec5220_1133_1_975 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p)) ec5220_1133_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_221 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_882 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1322295308)) (ec5220_1133_1_969 q p)

private theorem ec5220_1133_1_976 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (@Max.max Real Real.instMax (ec5220_1133_1_700 q p) ec5220_1133_1_80) (ec5220_1133_1_700 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.max_rules (ec5220_1133_1_700 q p) ec5220_1133_1_80).2.2.2 ((ec5220_1133_1_696 q p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12) ec5220_1133_1_52 (ec5220_1133_1_694 q p) ec5220_1133_1_508 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec5220_1133_1_559 q p) (nat_lit 0) ec5220_1133_1_116 (ec5220_1133_1_716 q p) (ec5220_1133_1_907 q p) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec5220_1133_1_771 q p Bool.false Bool.false (ec5220_1133_1_739 q p Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec5220_1133_1_712 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec5220_1133_1_401 q p) (nat_lit 0) ec5220_1133_1_172 (ec5220_1133_1_717 q p) (ec5220_1133_1_876 q p) (ec5220_1133_1_297 q p))) (ec5220_1133_1_947 q p))) (ec5220_1133_1_650 q p))

private theorem ec5220_1133_1_977 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) ec5220_1133_1_514 (ec5220_1133_1_942 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_949 q p ec5220_1133_1_514 ec5220_1133_1_520 (ec5220_1133_1_942 q p) (ec5220_1133_1_948 q p)

private theorem ec5220_1133_1_978 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) ec5220_1133_1_506 (ec5220_1133_1_941 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_949 q p ec5220_1133_1_506 (ec5220_1133_1_415 q p) (ec5220_1133_1_941 q p) (ec5220_1133_1_977 q p)

private theorem ec5220_1133_1_979 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) ec5220_1133_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_518 ec5220_1133_1_493) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_952 q p ec5220_1133_1_493 ec5220_1133_1_36 (ec5220_1133_1_939 q p) (ec5220_1133_1_978 q p)

private theorem ec5220_1133_1_980 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) ec5220_1133_1_493 (ec5220_1133_1_939 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_949 q p ec5220_1133_1_493 ec5220_1133_1_36 (ec5220_1133_1_939 q p) (ec5220_1133_1_978 q p)

private theorem ec5220_1133_1_981 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) ec5220_1133_1_478 (ec5220_1133_1_937 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_949 q p ec5220_1133_1_478 (ec5220_1133_1_417 q p) (ec5220_1133_1_937 q p) (ec5220_1133_1_980 q p)

private theorem ec5220_1133_1_982 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec5220_1133_1_681 (Nat.add ec5220_1133_1_444 ec5220_1133_1_474) (Bool.or Bool.false Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec5220_1133_1_681 ec5220_1133_1_444 ec5220_1133_1_474 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec5220_1133_1_681 ec5220_1133_1_126 ec5220_1133_1_84 ec5220_1133_1_230 ec5220_1133_1_317 (ec5220_1133_1_689 ec5220_1133_1_69 ec5220_1133_1_164 (nat_lit 425) (ec5220_1133_1_682 (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956)) ec5220_1133_1_894)) (ec5220_1133_1_693 ec5220_1133_1_34 ec5220_1133_1_279 (nat_lit 32) (ec5220_1133_1_677 ec5220_1133_1_2 ec5220_1133_1_34 ec5220_1133_1_255 ec5220_1133_1_854)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 2468) ec5220_1133_1_181 ec5220_1133_1_551 (Nat.add ec5220_1133_1_490 ec5220_1133_1_725) ec5220_1133_1_126 ec5220_1133_1_84 (Nat.mul (nat_lit 425) ec5220_1133_1_263) (Nat.mul (nat_lit 32) ec5220_1133_1_338) (ec5220_1133_1_595 ec5220_1133_1_69 ec5220_1133_1_263 (nat_lit 425) (ec5220_1133_1_590 (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2468)) ec5220_1133_1_897)) (ec5220_1133_1_598 ec5220_1133_1_34 ec5220_1133_1_338 (nat_lit 32) (ec5220_1133_1_588 ec5220_1133_1_13 ec5220_1133_1_34 ec5220_1133_1_253 ec5220_1133_1_874)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec5220_1133_1_596 ec5220_1133_1_490 ec5220_1133_1_725 Bool.false Bool.false (ec5220_1133_1_597 ec5220_1133_1_468 Bool.false (nat_lit 127) (ec5220_1133_1_599 ec5220_1133_1_69 ec5220_1133_1_36 ec5220_1133_1_262 ec5220_1133_1_362 ec5220_1133_1_908 (ec5220_1133_1_590 ec5220_1133_1_46 ec5220_1133_1_36 ec5220_1133_1_403 ec5220_1133_1_822) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec5220_1133_1_69 ec5220_1133_1_411 ec5220_1133_1_36 ec5220_1133_1_640 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec5220_1133_1_36 ec5220_1133_1_411 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true))))) (ec5220_1133_1_596 ec5220_1133_1_505 ec5220_1133_1_580 Bool.false Bool.false (ec5220_1133_1_599 ec5220_1133_1_144 ec5220_1133_1_78 ec5220_1133_1_320 ec5220_1133_1_400 (ec5220_1133_1_598 ec5220_1133_1_69 ec5220_1133_1_262 (nat_lit 297) ec5220_1133_1_908) (ec5220_1133_1_595 ec5220_1133_1_35 ec5220_1133_1_383 (nat_lit 32) (ec5220_1133_1_590 ec5220_1133_1_91 ec5220_1133_1_35 ec5220_1133_1_501 ec5220_1133_1_592)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 7312) ec5220_1133_1_117 ec5220_1133_1_500 (Nat.add ec5220_1133_1_484 ec5220_1133_1_482) ec5220_1133_1_144 ec5220_1133_1_78 (Nat.mul (nat_lit 297) ec5220_1133_1_162) (Nat.mul (nat_lit 32) ec5220_1133_1_272) (ec5220_1133_1_544 ec5220_1133_1_69 ec5220_1133_1_162 (nat_lit 297) (ec5220_1133_1_533 (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7312)) ec5220_1133_1_836)) (ec5220_1133_1_537 ec5220_1133_1_35 ec5220_1133_1_272 (nat_lit 32) (ec5220_1133_1_535 ec5220_1133_1_4 ec5220_1133_1_35 ec5220_1133_1_270 ec5220_1133_1_752)) (nat_lit 3) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec5220_1133_1_536 ec5220_1133_1_484 ec5220_1133_1_482 Bool.false Bool.false (ec5220_1133_1_541 ec5220_1133_1_457 Bool.false (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec5220_1133_1_536 ec5220_1133_1_144 ec5220_1133_1_75 ec5220_1133_1_240 ec5220_1133_1_379 (ec5220_1133_1_537 ec5220_1133_1_69 ec5220_1133_1_192 (nat_lit 297) (ec5220_1133_1_535 (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7312)) ec5220_1133_1_836)) (ec5220_1133_1_544 ec5220_1133_1_37 ec5220_1133_1_337 (nat_lit 128) (ec5220_1133_1_533 ec5220_1133_1_56 ec5220_1133_1_37 ec5220_1133_1_402 ec5220_1133_1_531)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 5776) ec5220_1133_1_95 ec5220_1133_1_566 (Nat.add ec5220_1133_1_433 ec5220_1133_1_479) ec5220_1133_1_144 ec5220_1133_1_75 (Nat.mul (nat_lit 297) ec5220_1133_1_188) (Nat.mul (nat_lit 128) ec5220_1133_1_329) (ec5220_1133_1_613 ec5220_1133_1_69 ec5220_1133_1_188 (nat_lit 297) (ec5220_1133_1_610 (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec5220_1133_1_887)) (ec5220_1133_1_611 ec5220_1133_1_37 ec5220_1133_1_329 (nat_lit 128) (ec5220_1133_1_604 ec5220_1133_1_62 ec5220_1133_1_37 ec5220_1133_1_517 ec5220_1133_1_606)) (nat_lit 1) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec5220_1133_1_600 ec5220_1133_1_433 ec5220_1133_1_479 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec5220_1133_1_600 ec5220_1133_1_408 Bool.false (nat_lit 593) (ec5220_1133_1_612 ec5220_1133_1_69 ec5220_1133_1_411 ec5220_1133_1_215 ec5220_1133_1_287 (ec5220_1133_1_604 (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec5220_1133_1_887) (ec5220_1133_1_610 ec5220_1133_1_11 ec5220_1133_1_411 ec5220_1133_1_239 ec5220_1133_1_825) ec5220_1133_1_640)) (ec5220_1133_1_612 ec5220_1133_1_421 ec5220_1133_1_85 ec5220_1133_1_346 ec5220_1133_1_358 (ec5220_1133_1_611 ec5220_1133_1_411 ec5220_1133_1_289 (nat_lit 594) (ec5220_1133_1_604 ec5220_1133_1_11 ec5220_1133_1_411 ec5220_1133_1_239 ec5220_1133_1_825)) (ec5220_1133_1_613 ec5220_1133_1_37 ec5220_1133_1_324 (nat_lit 256) (ec5220_1133_1_610 ec5220_1133_1_62 ec5220_1133_1_37 ec5220_1133_1_517 ec5220_1133_1_606)) ec5220_1133_1_306))))) (ec5220_1133_1_541 ec5220_1133_1_465 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec5220_1133_1_536 ec5220_1133_1_77 ec5220_1133_1_35 ec5220_1133_1_382 ec5220_1133_1_284 (ec5220_1133_1_537 ec5220_1133_1_37 ec5220_1133_1_325 (nat_lit 4) (ec5220_1133_1_535 ec5220_1133_1_56 ec5220_1133_1_37 ec5220_1133_1_402 ec5220_1133_1_531)) (ec5220_1133_1_533 ec5220_1133_1_4 ec5220_1133_1_35 ec5220_1133_1_270 ec5220_1133_1_752) ec5220_1133_1_154))))) (ec5220_1133_1_597 ec5220_1133_1_569 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec5220_1133_1_591 ec5220_1133_1_292 ec5220_1133_1_34 ec5220_1133_1_513 ec5220_1133_1_331 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec5220_1133_1_591 ec5220_1133_1_70 ec5220_1133_1_35 ec5220_1133_1_388 ec5220_1133_1_385 (ec5220_1133_1_598 ec5220_1133_1_36 ec5220_1133_1_368 (nat_lit 4) (ec5220_1133_1_588 ec5220_1133_1_46 ec5220_1133_1_36 ec5220_1133_1_403 ec5220_1133_1_822)) (ec5220_1133_1_588 ec5220_1133_1_91 ec5220_1133_1_35 ec5220_1133_1_501 ec5220_1133_1_592)) (ec5220_1133_1_590 ec5220_1133_1_13 ec5220_1133_1_34 ec5220_1133_1_253 ec5220_1133_1_874) ec5220_1133_1_298)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec5220_1133_1_681 ec5220_1133_1_439 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec5220_1133_1_681 ec5220_1133_1_34 ec5220_1133_1_520 ec5220_1133_1_246 ec5220_1133_1_308 (ec5220_1133_1_682 ec5220_1133_1_2 ec5220_1133_1_34 ec5220_1133_1_255 ec5220_1133_1_854) (ec5220_1133_1_677 ec5220_1133_1_51 ec5220_1133_1_520 ec5220_1133_1_406 ec5220_1133_1_680) ec5220_1133_1_665))

private theorem ec5220_1133_1_983 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (ec5220_1133_1_445 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_518 ec5220_1133_1_470) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_952 q p ec5220_1133_1_470 (ec5220_1133_1_445 q p) (ec5220_1133_1_932 q p) (ec5220_1133_1_981 q p)

private theorem ec5220_1133_1_984 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec5220_1133_1_445 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_518 ec5220_1133_1_470) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_950 q p ec5220_1133_1_470 (ec5220_1133_1_445 q p) (ec5220_1133_1_932 q p) (ec5220_1133_1_981 q p)

private theorem ec5220_1133_1_985 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) ec5220_1133_1_470 (ec5220_1133_1_932 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_949 q p ec5220_1133_1_470 (ec5220_1133_1_445 q p) (ec5220_1133_1_932 q p) (ec5220_1133_1_981 q p)

private theorem ec5220_1133_1_986 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec5220_1133_1_742 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec5220_1133_1_93 (ec5220_1133_1_858 q p) (Nat.add ec5220_1133_1_348 ec5220_1133_1_576) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec5220_1133_1_742 q p) (nat_lit 0) (ec5220_1133_1_130 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec5220_1133_1_865 q p)) (ec5220_1133_1_863 q p (nat_lit 1) (ec5220_1133_1_742 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec5220_1133_1_964 q p)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec5220_1133_1_872 q p ec5220_1133_1_348 ec5220_1133_1_576 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec5220_1133_1_865 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec5220_1133_1_732 q p) (nat_lit 0) ec5220_1133_1_285 (ec5220_1133_1_871 q p) (ec5220_1133_1_864 q p ec5220_1133_1_24 (ec5220_1133_1_732 q p) (ec5220_1133_1_749 q p) (ec5220_1133_1_931 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec5220_1133_1_728 q p)).1) (ec5220_1133_1_872 q p ec5220_1133_1_365 ec5220_1133_1_512 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec5220_1133_1_865 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec5220_1133_1_135 (nat_lit 0) ec5220_1133_1_319 (ec5220_1133_1_871 q p) (ec5220_1133_1_864 q p ec5220_1133_1_52 ec5220_1133_1_135 (ec5220_1133_1_848 q p) (ec5220_1133_1_870 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 16) ec5220_1133_1_68 ec5220_1133_1_431 (Nat.add ec5220_1133_1_303 ec5220_1133_1_395) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec5220_1133_1_135 (nat_lit 0) (ec5220_1133_1_71 ec5220_1133_1_8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec5220_1133_1_495) (ec5220_1133_1_494 ec5220_1133_1_8 ec5220_1133_1_135 ec5220_1133_1_236 ec5220_1133_1_496) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec5220_1133_1_495 ec5220_1133_1_303 ec5220_1133_1_395 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec5220_1133_1_495 ec5220_1133_1_197 Bool.true (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec5220_1133_1_495 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec5220_1133_1_69 (nat_lit 0) ec5220_1133_1_94 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec5220_1133_1_495) (ec5220_1133_1_499 (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) ec5220_1133_1_715) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec5220_1133_1_495 ec5220_1133_1_131 ec5220_1133_1_135 ec5220_1133_1_167 ec5220_1133_1_206 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec5220_1133_1_495 ec5220_1133_1_69 ec5220_1133_1_118 (nat_lit 3) (ec5220_1133_1_494 (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) ec5220_1133_1_715)) (ec5220_1133_1_499 ec5220_1133_1_8 ec5220_1133_1_135 ec5220_1133_1_236 ec5220_1133_1_496) ec5220_1133_1_429)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec5220_1133_1_865 q p) (ec5220_1133_1_741 q p) (ec5220_1133_1_742 q p) ec5220_1133_1_441 ec5220_1133_1_178 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec5220_1133_1_865 q p) (ec5220_1133_1_732 q p) ec5220_1133_1_135 ec5220_1133_1_254 ec5220_1133_1_310 (ec5220_1133_1_863 q p ec5220_1133_1_24 (ec5220_1133_1_732 q p) (ec5220_1133_1_749 q p) (ec5220_1133_1_931 q p)) (ec5220_1133_1_863 q p ec5220_1133_1_52 ec5220_1133_1_135 (ec5220_1133_1_848 q p) (ec5220_1133_1_870 q p))) (ec5220_1133_1_864 q p (nat_lit 1) (ec5220_1133_1_742 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec5220_1133_1_964 q p)) (ec5220_1133_1_736 q p))))

private theorem ec5220_1133_1_987 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec5220_1133_1_742 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec5220_1133_1_732 q p))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec5220_1133_1_742 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) (ec5220_1133_1_732 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.true Bool.false Bool.false (nat_lit 0) (nat_lit 1) (ec5220_1133_1_742 q p) (ec5220_1133_1_732 q p) (ec5220_1133_1_986 q p)

private theorem ec5220_1133_1_988 :
    @LE.le Real Real.instLE ec5220_1133_1_126 ec5220_1133_1_534 :=
  ec5220_1133_1_194 ec5220_1133_1_653 (Nat.add ec5220_1133_1_444 ec5220_1133_1_474) ec5220_1133_1_126 ec5220_1133_1_534 ec5220_1133_1_251 (Nat.mul (nat_lit 32) ec5220_1133_1_330) (ec5220_1133_1_693 ec5220_1133_1_69 ec5220_1133_1_220 (nat_lit 425) (ec5220_1133_1_677 (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956)) ec5220_1133_1_894)) (ec5220_1133_1_689 ec5220_1133_1_520 ec5220_1133_1_330 (nat_lit 32) (ec5220_1133_1_682 ec5220_1133_1_51 ec5220_1133_1_520 ec5220_1133_1_406 ec5220_1133_1_680)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false ec5220_1133_1_982

private theorem ec5220_1133_1_989 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (ec5220_1133_1_473 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_518 ec5220_1133_1_442) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_952 q p ec5220_1133_1_442 (ec5220_1133_1_473 q p) (ec5220_1133_1_927 q p) (ec5220_1133_1_985 q p)

private theorem ec5220_1133_1_990 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) ec5220_1133_1_442 (ec5220_1133_1_927 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_949 q p ec5220_1133_1_442 (ec5220_1133_1_473 q p) (ec5220_1133_1_927 q p) (ec5220_1133_1_985 q p)

private theorem ec5220_1133_1_991 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec5220_1133_1_473 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_518 ec5220_1133_1_442) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_950 q p ec5220_1133_1_442 (ec5220_1133_1_473 q p) (ec5220_1133_1_927 q p) (ec5220_1133_1_985 q p)

private theorem ec5220_1133_1_992 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_685 q p) (Nat.add ec5220_1133_1_230 ec5220_1133_1_375) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_699 q p ec5220_1133_1_126 ec5220_1133_1_534 ec5220_1133_1_230 ec5220_1133_1_375 (ec5220_1133_1_695 q p ec5220_1133_1_69 ec5220_1133_1_164 (nat_lit 425) (ec5220_1133_1_683 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956)) (ec5220_1133_1_896 q p))) (ec5220_1133_1_698 q p ec5220_1133_1_520 ec5220_1133_1_308 (nat_lit 32) (ec5220_1133_1_687 q p ec5220_1133_1_51 ec5220_1133_1_520 (ec5220_1133_1_412 q p) (ec5220_1133_1_690 q p))) ec5220_1133_1_988

private theorem ec5220_1133_1_993 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_685 q p) ec5220_1133_1_475 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_685 q p) (Nat.add ec5220_1133_1_467 ec5220_1133_1_475) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec5220_1133_1_685 q p) ec5220_1133_1_467 ec5220_1133_1_475 Bool.false Bool.false (ec5220_1133_1_992 q p)

private theorem ec5220_1133_1_994 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (ec5220_1133_1_449 q p) ec5220_1133_1_655 → @Eq Real (ec5220_1133_1_473 q p) (ec5220_1133_1_449 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_651 ec5220_1133_1_655) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_953 q p (ec5220_1133_1_473 q p) (ec5220_1133_1_449 q p) ec5220_1133_1_651 ec5220_1133_1_655 (ec5220_1133_1_991 q p)

private theorem ec5220_1133_1_995 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec5220_1133_1_567 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_518 ec5220_1133_1_425) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_950 q p ec5220_1133_1_425 (ec5220_1133_1_567 q p) (ec5220_1133_1_922 q p) (ec5220_1133_1_990 q p)

private theorem ec5220_1133_1_996 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) ec5220_1133_1_425 (ec5220_1133_1_922 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_949 q p ec5220_1133_1_425 (ec5220_1133_1_567 q p) (ec5220_1133_1_922 q p) (ec5220_1133_1_990 q p)

private theorem ec5220_1133_1_997 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (ec5220_1133_1_567 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_518 ec5220_1133_1_425) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_952 q p ec5220_1133_1_425 (ec5220_1133_1_567 q p) (ec5220_1133_1_922 q p) (ec5220_1133_1_990 q p)

private theorem ec5220_1133_1_998 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_685 q p) (Nat.add ec5220_1133_1_467 ec5220_1133_1_475) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_993 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec5220_1133_1_685 q p) ec5220_1133_1_443 Bool.false (nat_lit 31) (ec5220_1133_1_699 q p ec5220_1133_1_520 (ec5220_1133_1_41 q p) ec5220_1133_1_330 ec5220_1133_1_279 (ec5220_1133_1_683 q p ec5220_1133_1_51 ec5220_1133_1_520 (ec5220_1133_1_412 q p) (ec5220_1133_1_690 q p)) (ec5220_1133_1_687 q p ec5220_1133_1_2 (ec5220_1133_1_41 q p) ec5220_1133_1_255 (ec5220_1133_1_856 q p)) (ec5220_1133_1_971 q p)))

private theorem ec5220_1133_1_999 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (ec5220_1133_1_473 q p) ec5220_1133_1_652 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_567 q p) (ec5220_1133_1_473 q p)) (Nat.add ec5220_1133_1_648 ec5220_1133_1_652) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_961 q p (ec5220_1133_1_567 q p) (ec5220_1133_1_473 q p) ec5220_1133_1_648 ec5220_1133_1_652 (ec5220_1133_1_997 q p)

private theorem ec5220_1133_1_1000 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_417 q p) ec5220_1133_1_36) ec5220_1133_1_798 → @Eq Real (ec5220_1133_1_567 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_417 q p) ec5220_1133_1_36) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_649 ec5220_1133_1_798) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_953 q p (ec5220_1133_1_567 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_417 q p) ec5220_1133_1_36) ec5220_1133_1_649 ec5220_1133_1_798 (ec5220_1133_1_995 q p)

private theorem ec5220_1133_1_1001 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (ec5220_1133_1_709 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_518 ec5220_1133_1_407) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_952 q p ec5220_1133_1_407 (ec5220_1133_1_709 q p) (ec5220_1133_1_920 q p) (ec5220_1133_1_996 q p)

private theorem ec5220_1133_1_1002 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) ec5220_1133_1_407 (ec5220_1133_1_920 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_949 q p ec5220_1133_1_407 (ec5220_1133_1_709 q p) (ec5220_1133_1_920 q p) (ec5220_1133_1_996 q p)

private theorem ec5220_1133_1_1003 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec5220_1133_1_709 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_518 ec5220_1133_1_407) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_950 q p ec5220_1133_1_407 (ec5220_1133_1_709 q p) (ec5220_1133_1_920 q p) (ec5220_1133_1_996 q p)

private theorem ec5220_1133_1_1004 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec5220_1133_1_126 (ec5220_1133_1_92 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_194 (ec5220_1133_1_657 q p) (Nat.add ec5220_1133_1_467 ec5220_1133_1_475) ec5220_1133_1_126 (ec5220_1133_1_92 q p) ec5220_1133_1_251 (Nat.mul (nat_lit 32) ec5220_1133_1_246) (ec5220_1133_1_698 q p ec5220_1133_1_69 ec5220_1133_1_220 (nat_lit 425) (ec5220_1133_1_687 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956)) (ec5220_1133_1_896 q p))) (ec5220_1133_1_695 q p (ec5220_1133_1_41 q p) ec5220_1133_1_246 (nat_lit 32) (ec5220_1133_1_683 q p ec5220_1133_1_2 (ec5220_1133_1_41 q p) ec5220_1133_1_255 (ec5220_1133_1_856 q p))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec5220_1133_1_998 q p)

private theorem ec5220_1133_1_1005 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_417 q p) ec5220_1133_1_36) (Nat.add ec5220_1133_1_658 ec5220_1133_1_662) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_961 q p (ec5220_1133_1_417 q p) ec5220_1133_1_36 ec5220_1133_1_658 ec5220_1133_1_662 (ec5220_1133_1_952 q p ec5220_1133_1_478 (ec5220_1133_1_417 q p) (ec5220_1133_1_937 q p) (ec5220_1133_1_980 q p)) (ec5220_1133_1_979 q p)

private theorem ec5220_1133_1_1006 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_617 q p) (Nat.add ec5220_1133_1_245 ec5220_1133_1_371) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec5220_1133_1_617 q p) ec5220_1133_1_126 (ec5220_1133_1_92 q p) ec5220_1133_1_245 ec5220_1133_1_371 (ec5220_1133_1_643 q p ec5220_1133_1_69 ec5220_1133_1_176 (nat_lit 425) (ec5220_1133_1_616 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 457128)) (ec5220_1133_1_889 q p))) (ec5220_1133_1_647 q p (ec5220_1133_1_41 q p) ec5220_1133_1_341 (nat_lit 32) (ec5220_1133_1_628 q p ec5220_1133_1_49 (ec5220_1133_1_41 q p) (ec5220_1133_1_521 q p) (ec5220_1133_1_620 q p))) (ec5220_1133_1_1004 q p)

private theorem ec5220_1133_1_1007 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_625 q p) (Nat.add ec5220_1133_1_238 ec5220_1133_1_374) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec5220_1133_1_625 q p) ec5220_1133_1_126 (ec5220_1133_1_92 q p) ec5220_1133_1_238 ec5220_1133_1_374 (ec5220_1133_1_638 q p ec5220_1133_1_69 ec5220_1133_1_198 (nat_lit 425) (ec5220_1133_1_614 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 237768)) (ec5220_1133_1_888 q p))) (ec5220_1133_1_642 q p (ec5220_1133_1_41 q p) ec5220_1133_1_314 (nat_lit 32) (ec5220_1133_1_632 q p ec5220_1133_1_47 (ec5220_1133_1_41 q p) (ec5220_1133_1_525 q p) (ec5220_1133_1_619 q p))) (ec5220_1133_1_1004 q p)

private theorem ec5220_1133_1_1008 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_624 q p) (Nat.add ec5220_1133_1_271 ec5220_1133_1_378) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec5220_1133_1_624 q p) ec5220_1133_1_126 (ec5220_1133_1_92 q p) ec5220_1133_1_271 ec5220_1133_1_378 (ec5220_1133_1_639 q p ec5220_1133_1_69 ec5220_1133_1_189 (nat_lit 425) (ec5220_1133_1_633 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 696596)) (ec5220_1133_1_890 q p))) (ec5220_1133_1_644 q p (ec5220_1133_1_41 q p) ec5220_1133_1_312 (nat_lit 32) (ec5220_1133_1_627 q p ec5220_1133_1_67 (ec5220_1133_1_41 q p) (ec5220_1133_1_523 q p) (ec5220_1133_1_615 q p))) (ec5220_1133_1_1004 q p)

private theorem ec5220_1133_1_1009 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_567 q p) (ec5220_1133_1_473 q p)) ec5220_1133_1_778 → @Eq Real (ec5220_1133_1_709 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_567 q p) (ec5220_1133_1_473 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_631 ec5220_1133_1_778) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_953 q p (ec5220_1133_1_709 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_567 q p) (ec5220_1133_1_473 q p)) ec5220_1133_1_631 ec5220_1133_1_778 (ec5220_1133_1_1003 q p)

private theorem ec5220_1133_1_1010 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_617 q p) (Nat.mul (Nat.succ (nat_lit 249)) ec5220_1133_1_464) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_645 q p ec5220_1133_1_464 Bool.false (nat_lit 249) (ec5220_1133_1_1006 q p)

private theorem ec5220_1133_1_1011 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_625 q p) (Nat.mul (Nat.succ (nat_lit 129)) ec5220_1133_1_463) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_641 q p ec5220_1133_1_463 Bool.false (nat_lit 129) (ec5220_1133_1_1007 q p)

private theorem ec5220_1133_1_1012 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_624 q p) (Nat.mul (Nat.succ (nat_lit 380)) ec5220_1133_1_455) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_646 q p ec5220_1133_1_455 Bool.false (nat_lit 380) (ec5220_1133_1_1008 q p)

private theorem ec5220_1133_1_1013 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) ec5220_1133_1_37 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_518 ec5220_1133_1_396) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_952 q p ec5220_1133_1_396 ec5220_1133_1_37 (ec5220_1133_1_919 q p) (ec5220_1133_1_1002 q p)

private theorem ec5220_1133_1_1014 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec5220_1133_1_37) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_518 ec5220_1133_1_396) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_950 q p ec5220_1133_1_396 ec5220_1133_1_37 (ec5220_1133_1_919 q p) (ec5220_1133_1_1002 q p)

private theorem ec5220_1133_1_1015 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) ec5220_1133_1_396 (ec5220_1133_1_919 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_949 q p ec5220_1133_1_396 ec5220_1133_1_37 (ec5220_1133_1_919 q p) (ec5220_1133_1_1002 q p)

private theorem ec5220_1133_1_1016 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_624 q p) ec5220_1133_1_489 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_624 q p) (Nat.add ec5220_1133_1_481 ec5220_1133_1_489) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec5220_1133_1_624 q p) ec5220_1133_1_481 ec5220_1133_1_489 Bool.false Bool.false (ec5220_1133_1_1012 q p)

private theorem ec5220_1133_1_1017 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_625 q p) ec5220_1133_1_483 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_625 q p) (Nat.add ec5220_1133_1_491 ec5220_1133_1_483) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec5220_1133_1_625 q p) ec5220_1133_1_491 ec5220_1133_1_483 Bool.false Bool.false (ec5220_1133_1_1011 q p)

private theorem ec5220_1133_1_1018 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_617 q p) ec5220_1133_1_488 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_617 q p) (Nat.add ec5220_1133_1_486 ec5220_1133_1_488) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec5220_1133_1_617 q p) ec5220_1133_1_486 ec5220_1133_1_488 Bool.false Bool.false (ec5220_1133_1_1010 q p)

private theorem ec5220_1133_1_1019 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_617 q p) (Nat.add ec5220_1133_1_486 ec5220_1133_1_488) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1018 q p (ec5220_1133_1_645 q p ec5220_1133_1_452 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec5220_1133_1_617 q p) (ec5220_1133_1_114 q p) (ec5220_1133_1_415 q p) ec5220_1133_1_360 ec5220_1133_1_242 (ec5220_1133_1_643 q p (ec5220_1133_1_41 q p) ec5220_1133_1_323 (nat_lit 250) (ec5220_1133_1_616 q p ec5220_1133_1_49 (ec5220_1133_1_41 q p) (ec5220_1133_1_521 q p) (ec5220_1133_1_620 q p))) (ec5220_1133_1_628 q p ec5220_1133_1_25 (ec5220_1133_1_415 q p) ec5220_1133_1_286 (ec5220_1133_1_835 q p)) (ec5220_1133_1_355 q p)))

private theorem ec5220_1133_1_1020 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_624 q p) (Nat.add ec5220_1133_1_481 ec5220_1133_1_489) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1016 q p (ec5220_1133_1_646 q p ec5220_1133_1_466 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec5220_1133_1_624 q p) (ec5220_1133_1_103 q p) (ec5220_1133_1_416 q p) ec5220_1133_1_376 ec5220_1133_1_278 (ec5220_1133_1_639 q p (ec5220_1133_1_41 q p) ec5220_1133_1_343 (nat_lit 381) (ec5220_1133_1_633 q p ec5220_1133_1_67 (ec5220_1133_1_41 q p) (ec5220_1133_1_523 q p) (ec5220_1133_1_615 q p))) (ec5220_1133_1_627 q p ec5220_1133_1_17 (ec5220_1133_1_416 q p) ec5220_1133_1_250 (ec5220_1133_1_833 q p)) (ec5220_1133_1_357 q p)))

private theorem ec5220_1133_1_1021 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_625 q p) (Nat.add ec5220_1133_1_491 ec5220_1133_1_483) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1017 q p (ec5220_1133_1_641 q p ec5220_1133_1_453 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec5220_1133_1_625 q p) (ec5220_1133_1_109 q p) (ec5220_1133_1_417 q p) ec5220_1133_1_370 ec5220_1133_1_248 (ec5220_1133_1_638 q p (ec5220_1133_1_41 q p) ec5220_1133_1_334 (nat_lit 130) (ec5220_1133_1_614 q p ec5220_1133_1_47 (ec5220_1133_1_41 q p) (ec5220_1133_1_525 q p) (ec5220_1133_1_619 q p))) (ec5220_1133_1_632 q p ec5220_1133_1_6 (ec5220_1133_1_417 q p) ec5220_1133_1_276 (ec5220_1133_1_834 q p)) (ec5220_1133_1_356 q p)))

private theorem ec5220_1133_1_1022 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec5220_1133_1_445 q p) (ec5220_1133_1_426 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_666 ec5220_1133_1_654) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_957 q p (ec5220_1133_1_426 q p) (ec5220_1133_1_445 q p) ec5220_1133_1_666 ec5220_1133_1_654 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec5220_1133_1_951 q p) (ec5220_1133_1_415 q p) ec5220_1133_1_666 (ec5220_1133_1_952 q p ec5220_1133_1_506 (ec5220_1133_1_415 q p) (ec5220_1133_1_941 q p) (ec5220_1133_1_977 q p))) (ec5220_1133_1_983 q p)

private theorem ec5220_1133_1_1023 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_666 ec5220_1133_1_654) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1022 q p (ec5220_1133_1_419 q p)

private theorem ec5220_1133_1_1024 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec5220_1133_1_37)) (Nat.mul (nat_lit 4) ec5220_1133_1_609) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_958 q p ec5220_1133_1_37 ec5220_1133_1_609 (nat_lit 4) (ec5220_1133_1_1014 q p)

private theorem ec5220_1133_1_1025 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec5220_1133_1_37) (Nat.mul (nat_lit 256) ec5220_1133_1_607) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_960 q p ec5220_1133_1_37 ec5220_1133_1_607 (nat_lit 256) (ec5220_1133_1_1013 q p)

private theorem ec5220_1133_1_1026 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) ec5220_1133_1_391 (ec5220_1133_1_915 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_949 q p ec5220_1133_1_391 (ec5220_1133_1_41 q p) (ec5220_1133_1_915 q p) (ec5220_1133_1_1015 q p)

private theorem ec5220_1133_1_1027 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec5220_1133_1_41 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_518 ec5220_1133_1_391) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_950 q p ec5220_1133_1_391 (ec5220_1133_1_41 q p) (ec5220_1133_1_915 q p) (ec5220_1133_1_1015 q p)

private theorem ec5220_1133_1_1028 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (ec5220_1133_1_41 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_518 ec5220_1133_1_391) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_952 q p ec5220_1133_1_391 (ec5220_1133_1_41 q p) (ec5220_1133_1_915 q p) (ec5220_1133_1_1015 q p)

private theorem ec5220_1133_1_1029 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec5220_1133_1_160 (ec5220_1133_1_434 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 237768) ec5220_1133_1_87 (ec5220_1133_1_574 q p) (Nat.add ec5220_1133_1_491 ec5220_1133_1_483) ec5220_1133_1_160 (ec5220_1133_1_434 q p) (Nat.mul (nat_lit 27625) ec5220_1133_1_180) (Nat.mul (nat_lit 16) ec5220_1133_1_244) (ec5220_1133_1_642 q p ec5220_1133_1_69 ec5220_1133_1_180 (nat_lit 27625) (ec5220_1133_1_632 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 237768)) (ec5220_1133_1_888 q p))) (ec5220_1133_1_638 q p (ec5220_1133_1_417 q p) ec5220_1133_1_244 (nat_lit 16) (ec5220_1133_1_614 q p ec5220_1133_1_6 (ec5220_1133_1_417 q p) ec5220_1133_1_276 (ec5220_1133_1_834 q p))) (nat_lit 1) (@Eq.refl Bool Bool.true) Bool.false (ec5220_1133_1_1021 q p)

private theorem ec5220_1133_1_1030 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec5220_1133_1_158 (ec5220_1133_1_432 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 696596) ec5220_1133_1_89 (ec5220_1133_1_571 q p) (Nat.add ec5220_1133_1_481 ec5220_1133_1_489) ec5220_1133_1_158 (ec5220_1133_1_432 q p) (Nat.mul (nat_lit 161925) ec5220_1133_1_214) (Nat.mul (nat_lit 32) ec5220_1133_1_241) (ec5220_1133_1_644 q p ec5220_1133_1_69 ec5220_1133_1_214 (nat_lit 161925) (ec5220_1133_1_627 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 696596)) (ec5220_1133_1_890 q p))) (ec5220_1133_1_639 q p (ec5220_1133_1_416 q p) ec5220_1133_1_241 (nat_lit 32) (ec5220_1133_1_633 q p ec5220_1133_1_17 (ec5220_1133_1_416 q p) ec5220_1133_1_250 (ec5220_1133_1_833 q p))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec5220_1133_1_1020 q p)

private theorem ec5220_1133_1_1031 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec5220_1133_1_147 (ec5220_1133_1_430 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 457128) ec5220_1133_1_119 (ec5220_1133_1_575 q p) (Nat.add ec5220_1133_1_486 ec5220_1133_1_488) ec5220_1133_1_147 (ec5220_1133_1_430 q p) (Nat.mul (nat_lit 53125) ec5220_1133_1_169) (Nat.mul (nat_lit 16) ec5220_1133_1_249) (ec5220_1133_1_647 q p ec5220_1133_1_69 ec5220_1133_1_169 (nat_lit 53125) (ec5220_1133_1_628 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 457128)) (ec5220_1133_1_889 q p))) (ec5220_1133_1_643 q p (ec5220_1133_1_415 q p) ec5220_1133_1_249 (nat_lit 16) (ec5220_1133_1_616 q p ec5220_1133_1_25 (ec5220_1133_1_415 q p) ec5220_1133_1_286 (ec5220_1133_1_835 q p))) (nat_lit 1) (@Eq.refl Bool Bool.true) Bool.false (ec5220_1133_1_1019 q p)

private theorem ec5220_1133_1_1032 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.mul (Nat.succ (nat_lit 63)) ec5220_1133_1_797) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_955 q p ec5220_1133_1_797 Bool.false (nat_lit 63) (ec5220_1133_1_1023 q p)

private theorem ec5220_1133_1_1033 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) ec5220_1133_1_35 ec5220_1133_1_578 → @Eq Real ec5220_1133_1_35 ec5220_1133_1_77 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_634 ec5220_1133_1_578) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_957 q p ec5220_1133_1_77 ec5220_1133_1_35 ec5220_1133_1_634 ec5220_1133_1_578 (ec5220_1133_1_1024 q p)

private theorem ec5220_1133_1_1034 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 250) (ec5220_1133_1_41 q p)) (Nat.mul (nat_lit 250) ec5220_1133_1_587) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_963 q p (nat_lit 250) (ec5220_1133_1_1028 q p)

private theorem ec5220_1133_1_1035 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 130) (ec5220_1133_1_41 q p)) (Nat.mul (nat_lit 130) ec5220_1133_1_587) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_963 q p (nat_lit 130) (ec5220_1133_1_1028 q p)

private theorem ec5220_1133_1_1036 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 381) (ec5220_1133_1_41 q p))) (Nat.mul (nat_lit 381) ec5220_1133_1_586) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_958 q p (ec5220_1133_1_41 q p) ec5220_1133_1_586 (nat_lit 381) (ec5220_1133_1_1027 q p)

private theorem ec5220_1133_1_1037 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_679 q p) (Nat.add ec5220_1133_1_265 ec5220_1133_1_361) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec5220_1133_1_679 q p) ec5220_1133_1_158 (ec5220_1133_1_432 q p) ec5220_1133_1_265 ec5220_1133_1_361 (ec5220_1133_1_686 q p ec5220_1133_1_69 ec5220_1133_1_208 (nat_lit 161925) (ec5220_1133_1_676 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 42456055936)) (ec5220_1133_1_898 q p))) (ec5220_1133_1_688 q p (ec5220_1133_1_416 q p) ec5220_1133_1_316 (nat_lit 32) (ec5220_1133_1_674 q p ec5220_1133_1_45 (ec5220_1133_1_416 q p) (ec5220_1133_1_515 q p) (ec5220_1133_1_673 q p))) (ec5220_1133_1_1030 q p)

private theorem ec5220_1133_1_1038 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_701 q p) (Nat.add ec5220_1133_1_233 ec5220_1133_1_367) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec5220_1133_1_701 q p) ec5220_1133_1_147 (ec5220_1133_1_430 q p) ec5220_1133_1_233 ec5220_1133_1_367 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec5220_1133_1_701 q p) ec5220_1133_1_69 ec5220_1133_1_216 (nat_lit 53125) (ec5220_1133_1_705 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 212628)) (ec5220_1133_1_902 q p))) (ec5220_1133_1_708 q p (ec5220_1133_1_415 q p) ec5220_1133_1_318 (nat_lit 16) (ec5220_1133_1_702 q p ec5220_1133_1_54 (ec5220_1133_1_415 q p) (ec5220_1133_1_542 q p) (ec5220_1133_1_704 q p))) (ec5220_1133_1_1031 q p)

private theorem ec5220_1133_1_1039 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_679 q p) (Nat.mul (Nat.succ (nat_lit 65535)) ec5220_1133_1_459) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_692 q p ec5220_1133_1_459 Bool.false (nat_lit 65535) (ec5220_1133_1_1037 q p)

private theorem ec5220_1133_1_1040 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_701 q p) ec5220_1133_1_472 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_701 q p) (Nat.add ec5220_1133_1_461 ec5220_1133_1_472) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec5220_1133_1_701 q p) ec5220_1133_1_461 ec5220_1133_1_472 Bool.false Bool.false (ec5220_1133_1_1038 q p)

private theorem ec5220_1133_1_1041 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_679 q p) ec5220_1133_1_546 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_679 q p) (Nat.add ec5220_1133_1_487 ec5220_1133_1_546) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec5220_1133_1_679 q p) ec5220_1133_1_487 ec5220_1133_1_546 Bool.false Bool.true (ec5220_1133_1_1039 q p)

private theorem ec5220_1133_1_1042 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (ec5220_1133_1_416 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_518 ec5220_1133_1_363) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_952 q p ec5220_1133_1_363 (ec5220_1133_1_416 q p) (ec5220_1133_1_910 q p) (ec5220_1133_1_1026 q p)

private theorem ec5220_1133_1_1043 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) ec5220_1133_1_363 (ec5220_1133_1_910 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_949 q p ec5220_1133_1_363 (ec5220_1133_1_416 q p) (ec5220_1133_1_910 q p) (ec5220_1133_1_1026 q p)

private theorem ec5220_1133_1_1044 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec5220_1133_1_416 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_518 ec5220_1133_1_363) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_950 q p ec5220_1133_1_363 (ec5220_1133_1_416 q p) (ec5220_1133_1_910 q p) (ec5220_1133_1_1026 q p)

private theorem ec5220_1133_1_1045 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) ec5220_1133_1_885 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_805 ec5220_1133_1_885) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_954 q p ec5220_1133_1_805 ec5220_1133_1_885 Bool.false Bool.false (ec5220_1133_1_1032 q p)

private theorem ec5220_1133_1_1046 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_701 q p) (Nat.add ec5220_1133_1_461 ec5220_1133_1_472) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1040 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec5220_1133_1_701 q p) ec5220_1133_1_437 Bool.false (nat_lit 15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec5220_1133_1_701 q p) (ec5220_1133_1_445 q p) (ec5220_1133_1_426 q p) ec5220_1133_1_231 ec5220_1133_1_328 (ec5220_1133_1_705 q p ec5220_1133_1_30 (ec5220_1133_1_445 q p) ec5220_1133_1_295 (ec5220_1133_1_868 q p)) (ec5220_1133_1_705 q p ec5220_1133_1_54 (ec5220_1133_1_415 q p) (ec5220_1133_1_542 q p) (ec5220_1133_1_704 q p)) (ec5220_1133_1_419 q p)))

private theorem ec5220_1133_1_1047 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (ec5220_1133_1_416 q p) ec5220_1133_1_584 → @Eq Real (ec5220_1133_1_416 q p) (ec5220_1133_1_103 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_603 ec5220_1133_1_584) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_957 q p (ec5220_1133_1_103 q p) (ec5220_1133_1_416 q p) ec5220_1133_1_603 ec5220_1133_1_584 (ec5220_1133_1_1036 q p)

private theorem ec5220_1133_1_1048 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_811 q p) (Nat.add ec5220_1133_1_342 ec5220_1133_1_384) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_817 q p ec5220_1133_1_160 (ec5220_1133_1_434 q p) ec5220_1133_1_342 ec5220_1133_1_384 (ec5220_1133_1_832 q p (nat_lit 27625) (ec5220_1133_1_946 q p)) (ec5220_1133_1_819 q p (ec5220_1133_1_417 q p) ec5220_1133_1_380 (nat_lit 16) (ec5220_1133_1_816 q p ec5220_1133_1_57 (ec5220_1133_1_417 q p) (ec5220_1133_1_552 q p) (ec5220_1133_1_916 q p))) (ec5220_1133_1_1029 q p)

private theorem ec5220_1133_1_1049 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_811 q p) (Nat.mul (Nat.succ (nat_lit 15)) ec5220_1133_1_498) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_821 q p ec5220_1133_1_498 Bool.false (nat_lit 15) (ec5220_1133_1_1048 q p)

private theorem ec5220_1133_1_1050 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (ec5220_1133_1_745 q p) ec5220_1133_1_538 → @LT.lt Real Real.instLT (ec5220_1133_1_416 q p) (ec5220_1133_1_745 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_583 ec5220_1133_1_538) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_956 q p (ec5220_1133_1_416 q p) (ec5220_1133_1_745 q p) ec5220_1133_1_583 ec5220_1133_1_538 (ec5220_1133_1_1044 q p)

private theorem ec5220_1133_1_1051 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_811 q p) ec5220_1133_1_572 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_811 q p) (Nat.add ec5220_1133_1_509 ec5220_1133_1_572) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_818 q p ec5220_1133_1_509 ec5220_1133_1_572 Bool.false Bool.false (ec5220_1133_1_1049 q p)

private theorem ec5220_1133_1_1052 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) ec5220_1133_1_315 (ec5220_1133_1_905 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_949 q p ec5220_1133_1_315 ec5220_1133_1_35 (ec5220_1133_1_905 q p) (ec5220_1133_1_1043 q p)

private theorem ec5220_1133_1_1053 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec5220_1133_1_35) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_518 ec5220_1133_1_315) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_950 q p ec5220_1133_1_315 ec5220_1133_1_35 (ec5220_1133_1_905 q p) (ec5220_1133_1_1043 q p)

private theorem ec5220_1133_1_1054 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) ec5220_1133_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_518 ec5220_1133_1_315) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_952 q p ec5220_1133_1_315 ec5220_1133_1_35 (ec5220_1133_1_905 q p) (ec5220_1133_1_1043 q p)

private theorem ec5220_1133_1_1055 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (ec5220_1133_1_458 q p) ec5220_1133_1_205 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_166 (ec5220_1133_1_664 q p) (Nat.add ec5220_1133_1_461 ec5220_1133_1_472) (ec5220_1133_1_458 q p) ec5220_1133_1_205 (Nat.mul (nat_lit 16) ec5220_1133_1_291) ec5220_1133_1_252 (ec5220_1133_1_708 q p (ec5220_1133_1_445 q p) ec5220_1133_1_291 (nat_lit 16) (ec5220_1133_1_702 q p ec5220_1133_1_30 (ec5220_1133_1_445 q p) ec5220_1133_1_295 (ec5220_1133_1_868 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec5220_1133_1_701 q p) ec5220_1133_1_147 ec5220_1133_1_252 (ec5220_1133_1_708 q p ec5220_1133_1_69 ec5220_1133_1_207 (nat_lit 53125) (ec5220_1133_1_702 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 212628)) (ec5220_1133_1_902 q p)))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec5220_1133_1_1046 q p)

private theorem ec5220_1133_1_1056 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec5220_1133_1_520 (ec5220_1133_1_41 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_671 ec5220_1133_1_587) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_959 q p ec5220_1133_1_520 (ec5220_1133_1_41 q p) ec5220_1133_1_671 ec5220_1133_1_587 (ec5220_1133_1_950 q p ec5220_1133_1_514 ec5220_1133_1_520 (ec5220_1133_1_942 q p) (ec5220_1133_1_948 q p)) (ec5220_1133_1_1028 q p)

private theorem ec5220_1133_1_1057 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) ec5220_1133_1_290 (ec5220_1133_1_903 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_949 q p ec5220_1133_1_290 ec5220_1133_1_34 (ec5220_1133_1_903 q p) (ec5220_1133_1_1052 q p)

private theorem ec5220_1133_1_1058 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec5220_1133_1_34) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_518 ec5220_1133_1_290) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_950 q p ec5220_1133_1_290 ec5220_1133_1_34 (ec5220_1133_1_903 q p) (ec5220_1133_1_1052 q p)

private theorem ec5220_1133_1_1059 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) ec5220_1133_1_34 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_518 ec5220_1133_1_290) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_952 q p ec5220_1133_1_290 ec5220_1133_1_34 (ec5220_1133_1_903 q p) (ec5220_1133_1_1052 q p)

private theorem ec5220_1133_1_1060 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_719 q p) (Nat.add ec5220_1133_1_364 ec5220_1133_1_233) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec5220_1133_1_719 q p) (ec5220_1133_1_458 q p) ec5220_1133_1_205 ec5220_1133_1_364 ec5220_1133_1_233 (ec5220_1133_1_724 q p (ec5220_1133_1_445 q p) ec5220_1133_1_328 (nat_lit 16) (ec5220_1133_1_721 q p ec5220_1133_1_54 (ec5220_1133_1_445 q p) (ec5220_1133_1_550 q p) (ec5220_1133_1_720 q p))) (ec5220_1133_1_724 q p ec5220_1133_1_69 ec5220_1133_1_216 (nat_lit 53125) (ec5220_1133_1_721 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 212628)) (ec5220_1133_1_906 q p))) (ec5220_1133_1_1055 q p)

private theorem ec5220_1133_1_1061 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_679 q p) (Nat.add ec5220_1133_1_487 ec5220_1133_1_546) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1041 q p (ec5220_1133_1_692 q p ec5220_1133_1_529 Bool.true (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec5220_1133_1_679 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec5220_1133_1_416 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_404 q p) ec5220_1133_1_145) ec5220_1133_1_372 ec5220_1133_1_427 (ec5220_1133_1_686 q p (ec5220_1133_1_416 q p) ec5220_1133_1_322 (nat_lit 65536) (ec5220_1133_1_676 q p ec5220_1133_1_45 (ec5220_1133_1_416 q p) (ec5220_1133_1_515 q p) (ec5220_1133_1_673 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec5220_1133_1_679 q p) (ec5220_1133_1_404 q p) ec5220_1133_1_145 ec5220_1133_1_234 ec5220_1133_1_283 (ec5220_1133_1_674 q p ec5220_1133_1_16 (ec5220_1133_1_404 q p) ec5220_1133_1_274 (ec5220_1133_1_855 q p)) (ec5220_1133_1_731 q p (nat_lit 1048576) (ec5220_1133_1_913 q p))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.true (ec5220_1133_1_404 q p)).2.1 ((ec5220_1133_1_345 q p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec5220_1133_1_14 q p) (ec5220_1133_1_972 q p))))))

private theorem ec5220_1133_1_1062 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_719 q p) ec5220_1133_1_471 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_719 q p) (Nat.add ec5220_1133_1_469 ec5220_1133_1_471) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec5220_1133_1_719 q p) ec5220_1133_1_469 ec5220_1133_1_471 Bool.false Bool.false (ec5220_1133_1_1060 q p)

private theorem ec5220_1133_1_1063 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec5220_1133_1_473 q p) (ec5220_1133_1_449 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_651 ec5220_1133_1_655) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_994 q p (ec5220_1133_1_984 q p)

private theorem ec5220_1133_1_1064 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) ec5220_1133_1_520 ec5220_1133_1_669 → @Eq Real ec5220_1133_1_520 ec5220_1133_1_34 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_570 ec5220_1133_1_669) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_957 q p ec5220_1133_1_34 ec5220_1133_1_520 ec5220_1133_1_570 ec5220_1133_1_669 (ec5220_1133_1_1058 q p)

private theorem ec5220_1133_1_1065 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_651 ec5220_1133_1_655) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1063 q p (ec5220_1133_1_447 q p)

private theorem ec5220_1133_1_1066 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (ec5220_1133_1_730 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_518 ec5220_1133_1_177) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_952 q p ec5220_1133_1_177 (ec5220_1133_1_730 q p) (ec5220_1133_1_886 q p) (ec5220_1133_1_1057 q p)

private theorem ec5220_1133_1_1067 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec5220_1133_1_730 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_518 ec5220_1133_1_177) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_950 q p ec5220_1133_1_177 (ec5220_1133_1_730 q p) (ec5220_1133_1_886 q p) (ec5220_1133_1_1057 q p)

private theorem ec5220_1133_1_1068 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) ec5220_1133_1_177 (ec5220_1133_1_886 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_949 q p ec5220_1133_1_177 (ec5220_1133_1_730 q p) (ec5220_1133_1_886 q p) (ec5220_1133_1_1057 q p)

private theorem ec5220_1133_1_1069 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT ec5220_1133_1_137 (ec5220_1133_1_404 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 42456055936) ec5220_1133_1_101 (ec5220_1133_1_656 q p) (Nat.add ec5220_1133_1_487 ec5220_1133_1_546) ec5220_1133_1_137 (ec5220_1133_1_404 q p) (Nat.mul (nat_lit 330573824) ec5220_1133_1_185) (ec5220_1133_1_157 ec5220_1133_1_16) (ec5220_1133_1_731 q p (nat_lit 330573824) (ec5220_1133_1_913 q p)) (ec5220_1133_1_676 q p ec5220_1133_1_16 (ec5220_1133_1_404 q p) ec5220_1133_1_274 (ec5220_1133_1_855 q p)) (nat_lit 31) (@Eq.refl Bool Bool.true) (ec5220_1133_1_1061 q p)

private theorem ec5220_1133_1_1070 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (ec5220_1133_1_404 q p) (ec5220_1133_1_742 q p) → @LT.lt Real Real.instLT ec5220_1133_1_137 (ec5220_1133_1_742 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec5220_1133_1_137 (ec5220_1133_1_404 q p) (ec5220_1133_1_742 q p) (ec5220_1133_1_1069 q p)

private theorem ec5220_1133_1_1071 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_719 q p) (Nat.add ec5220_1133_1_469 ec5220_1133_1_471) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1062 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec5220_1133_1_719 q p) ec5220_1133_1_438 Bool.false (nat_lit 15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec5220_1133_1_719 q p) (ec5220_1133_1_449 q p) (ec5220_1133_1_473 q p) ec5220_1133_1_318 ec5220_1133_1_291 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec5220_1133_1_719 q p) (ec5220_1133_1_445 q p) ec5220_1133_1_318 (ec5220_1133_1_722 q p ec5220_1133_1_54 (ec5220_1133_1_445 q p) (ec5220_1133_1_550 q p) (ec5220_1133_1_720 q p))) (ec5220_1133_1_722 q p ec5220_1133_1_30 (ec5220_1133_1_473 q p) ec5220_1133_1_295 (ec5220_1133_1_884 q p)) (ec5220_1133_1_447 q p)))

private theorem ec5220_1133_1_1072 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_671 ec5220_1133_1_587) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1056 q p (ec5220_1133_1_971 q p)

private theorem ec5220_1133_1_1073 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.mul (Nat.succ (nat_lit 63)) ec5220_1133_1_781) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_955 q p ec5220_1133_1_781 Bool.false (nat_lit 63) (ec5220_1133_1_1065 q p)

private theorem ec5220_1133_1_1074 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) ec5220_1133_1_422 ec5220_1133_1_553 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_730 q p) ec5220_1133_1_422) (Nat.add ec5220_1133_1_560 ec5220_1133_1_553) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_961 q p (ec5220_1133_1_730 q p) ec5220_1133_1_422 ec5220_1133_1_560 ec5220_1133_1_553 (ec5220_1133_1_1066 q p)

private theorem ec5220_1133_1_1075 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (ec5220_1133_1_735 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_518 ec5220_1133_1_108) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_952 q p ec5220_1133_1_108 (ec5220_1133_1_735 q p) (ec5220_1133_1_812 q p) (ec5220_1133_1_1068 q p)

private theorem ec5220_1133_1_1076 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) ec5220_1133_1_108 (ec5220_1133_1_812 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_949 q p ec5220_1133_1_108 (ec5220_1133_1_735 q p) (ec5220_1133_1_812 q p) (ec5220_1133_1_1068 q p)

private theorem ec5220_1133_1_1077 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec5220_1133_1_735 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_518 ec5220_1133_1_108) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_950 q p ec5220_1133_1_108 (ec5220_1133_1_735 q p) (ec5220_1133_1_812 q p) (ec5220_1133_1_1068 q p)

private theorem ec5220_1133_1_1078 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (ec5220_1133_1_709 q p) ec5220_1133_1_622 → @Eq Real (ec5220_1133_1_730 q p) (ec5220_1133_1_709 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_561 ec5220_1133_1_622) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_953 q p (ec5220_1133_1_730 q p) (ec5220_1133_1_709 q p) ec5220_1133_1_561 ec5220_1133_1_622 (ec5220_1133_1_1067 q p)

private theorem ec5220_1133_1_1079 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.mul (Nat.succ (nat_lit 63)) ec5220_1133_1_782) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_955 q p ec5220_1133_1_782 Bool.false (nat_lit 63) (ec5220_1133_1_1072 q p)

private theorem ec5220_1133_1_1080 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec5220_1133_1_147 (ec5220_1133_1_492 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_166 (ec5220_1133_1_697 q p) (Nat.add ec5220_1133_1_469 ec5220_1133_1_471) ec5220_1133_1_147 (ec5220_1133_1_492 q p) ec5220_1133_1_252 (Nat.mul (nat_lit 16) ec5220_1133_1_231) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec5220_1133_1_719 q p) ec5220_1133_1_69 ec5220_1133_1_207 (nat_lit 53125) (ec5220_1133_1_722 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 212628)) (ec5220_1133_1_906 q p))) (ec5220_1133_1_724 q p (ec5220_1133_1_473 q p) ec5220_1133_1_231 (nat_lit 16) (ec5220_1133_1_721 q p ec5220_1133_1_30 (ec5220_1133_1_473 q p) ec5220_1133_1_295 (ec5220_1133_1_884 q p))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec5220_1133_1_1071 q p)

private theorem ec5220_1133_1_1081 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec5220_1133_1_415 q p) (ec5220_1133_1_114 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_668 ec5220_1133_1_608) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_953 q p (ec5220_1133_1_415 q p) (ec5220_1133_1_114 q p) ec5220_1133_1_668 ec5220_1133_1_608 (ec5220_1133_1_950 q p ec5220_1133_1_506 (ec5220_1133_1_415 q p) (ec5220_1133_1_941 q p) (ec5220_1133_1_977 q p)) (ec5220_1133_1_1034 q p)

private theorem ec5220_1133_1_1082 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_668 ec5220_1133_1_608) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1081 q p (ec5220_1133_1_355 q p)

private theorem ec5220_1133_1_1083 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) ec5220_1133_1_780 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_794 ec5220_1133_1_780) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_954 q p ec5220_1133_1_794 ec5220_1133_1_780 Bool.false Bool.false (ec5220_1133_1_1073 q p)

private theorem ec5220_1133_1_1084 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec5220_1133_1_411) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_518 ec5220_1133_1_59) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_950 q p ec5220_1133_1_59 ec5220_1133_1_411 (ec5220_1133_1_773 q p) (ec5220_1133_1_1076 q p)

private theorem ec5220_1133_1_1085 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) ec5220_1133_1_411 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_518 ec5220_1133_1_59) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_952 q p ec5220_1133_1_59 ec5220_1133_1_411 (ec5220_1133_1_773 q p) (ec5220_1133_1_1076 q p)

private theorem ec5220_1133_1_1086 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) ec5220_1133_1_59 (ec5220_1133_1_773 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_949 q p ec5220_1133_1_59 ec5220_1133_1_411 (ec5220_1133_1_773 q p) (ec5220_1133_1_1076 q p)

private theorem ec5220_1133_1_1087 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) ec5220_1133_1_422 ec5220_1133_1_553 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_735 q p) ec5220_1133_1_422) (Nat.add ec5220_1133_1_556 ec5220_1133_1_553) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_961 q p (ec5220_1133_1_735 q p) ec5220_1133_1_422 ec5220_1133_1_556 ec5220_1133_1_553 (ec5220_1133_1_1075 q p)

private theorem ec5220_1133_1_1088 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_730 q p) ec5220_1133_1_422) ec5220_1133_1_737 → @LT.lt Real Real.instLT (ec5220_1133_1_735 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_730 q p) ec5220_1133_1_422) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_557 ec5220_1133_1_737) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_956 q p (ec5220_1133_1_735 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_730 q p) ec5220_1133_1_422) ec5220_1133_1_557 ec5220_1133_1_737 (ec5220_1133_1_1077 q p)

private theorem ec5220_1133_1_1089 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.mul (Nat.succ (nat_lit 63)) ec5220_1133_1_783) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_955 q p ec5220_1133_1_783 Bool.false (nat_lit 63) (ec5220_1133_1_1082 q p)

private theorem ec5220_1133_1_1090 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec5220_1133_1_520 ec5220_1133_1_34 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_570 ec5220_1133_1_669) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1064 q p (ec5220_1133_1_952 q p ec5220_1133_1_514 ec5220_1133_1_520 (ec5220_1133_1_942 q p) (ec5220_1133_1_948 q p))

private theorem ec5220_1133_1_1091 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_570 ec5220_1133_1_669) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1090 q p ec5220_1133_1_665

private theorem ec5220_1133_1_1092 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_567 q p) (ec5220_1133_1_473 q p)) (Nat.add ec5220_1133_1_648 ec5220_1133_1_652) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_999 q p (ec5220_1133_1_989 q p)

private theorem ec5220_1133_1_1093 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_811 q p) (Nat.add ec5220_1133_1_509 ec5220_1133_1_572) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1051 q p (ec5220_1133_1_821 q p ec5220_1133_1_563 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec5220_1133_1_811 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_473 q p) (ec5220_1133_1_417 q p)) (ec5220_1133_1_594 q p) ec5220_1133_1_476 ec5220_1133_1_390 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec5220_1133_1_811 q p) (ec5220_1133_1_473 q p) (ec5220_1133_1_417 q p) ec5220_1133_1_309 ec5220_1133_1_381 (ec5220_1133_1_814 q p ec5220_1133_1_1 (ec5220_1133_1_473 q p) ec5220_1133_1_293 (ec5220_1133_1_926 q p)) (ec5220_1133_1_814 q p ec5220_1133_1_57 (ec5220_1133_1_417 q p) (ec5220_1133_1_552 q p) (ec5220_1133_1_916 q p))) (ec5220_1133_1_816 q p ec5220_1133_1_106 (ec5220_1133_1_594 q p) (ec5220_1133_1_670 q p) (ec5220_1133_1_815 q p)) ((ec5220_1133_1_573 q p).2.2.2.2.2.2.1 ((ec5220_1133_1_565 q p).1 (ec5220_1133_1_974 q p) (ec5220_1133_1_973 q p)))))

private theorem ec5220_1133_1_1094 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec5220_1133_1_411)) (Nat.mul (nat_lit 594) ec5220_1133_1_548) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_958 q p ec5220_1133_1_411 ec5220_1133_1_548 (nat_lit 594) (ec5220_1133_1_1084 q p)

private theorem ec5220_1133_1_1095 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec5220_1133_1_411) (Nat.mul (nat_lit 1) ec5220_1133_1_547) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_960 q p ec5220_1133_1_411 ec5220_1133_1_547 (nat_lit 1) (ec5220_1133_1_1085 q p)

private theorem ec5220_1133_1_1096 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) ec5220_1133_1_10 ec5220_1133_1_258 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_949 q p ec5220_1133_1_10 (ec5220_1133_1_745 q p) ec5220_1133_1_258 (ec5220_1133_1_1086 q p)

private theorem ec5220_1133_1_1097 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec5220_1133_1_745 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_518 ec5220_1133_1_10) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_950 q p ec5220_1133_1_10 (ec5220_1133_1_745 q p) ec5220_1133_1_258 (ec5220_1133_1_1086 q p)

private theorem ec5220_1133_1_1098 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (ec5220_1133_1_745 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_518 ec5220_1133_1_10) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_952 q p ec5220_1133_1_10 (ec5220_1133_1_745 q p) ec5220_1133_1_258 (ec5220_1133_1_1086 q p)

private theorem ec5220_1133_1_1099 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) ec5220_1133_1_36 ec5220_1133_1_662 → @Eq Real ec5220_1133_1_36 ec5220_1133_1_411 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_548 ec5220_1133_1_662) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_957 q p ec5220_1133_1_411 ec5220_1133_1_36 ec5220_1133_1_548 ec5220_1133_1_662 (ec5220_1133_1_1084 q p)

private theorem ec5220_1133_1_1100 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_811 q p) (Nat.add ec5220_1133_1_336 ec5220_1133_1_366) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_817 q p ec5220_1133_1_147 (ec5220_1133_1_492 q p) ec5220_1133_1_336 ec5220_1133_1_366 (ec5220_1133_1_832 q p (nat_lit 53125) (ec5220_1133_1_946 q p)) (ec5220_1133_1_819 q p (ec5220_1133_1_473 q p) ec5220_1133_1_313 (nat_lit 16) (ec5220_1133_1_816 q p ec5220_1133_1_1 (ec5220_1133_1_473 q p) ec5220_1133_1_293 (ec5220_1133_1_926 q p))) (ec5220_1133_1_1080 q p)

private theorem ec5220_1133_1_1101 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_811 q p) (Nat.mul (Nat.succ (nat_lit 15)) ec5220_1133_1_477) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_821 q p ec5220_1133_1_477 Bool.false (nat_lit 15) (ec5220_1133_1_1100 q p)

private theorem ec5220_1133_1_1102 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.mul (Nat.succ (nat_lit 63)) ec5220_1133_1_775) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_955 q p ec5220_1133_1_775 Bool.false (nat_lit 63) (ec5220_1133_1_1091 q p)

private theorem ec5220_1133_1_1103 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_811 q p) ec5220_1133_1_718 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_811 q p) (Nat.add ec5220_1133_1_502 ec5220_1133_1_718) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_818 q p ec5220_1133_1_502 ec5220_1133_1_718 Bool.false Bool.false (ec5220_1133_1_1101 q p)

private theorem ec5220_1133_1_1104 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec5220_1133_1_69) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_518 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_950 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108688)) (ec5220_1133_1_1096 q p)

private theorem ec5220_1133_1_1105 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) ec5220_1133_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_518 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_952 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108688)) (ec5220_1133_1_1096 q p)

private theorem ec5220_1133_1_1106 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) ec5220_1133_1_85 ec5220_1133_1_635 → @LE.le Real Real.instLE ec5220_1133_1_421 ec5220_1133_1_85 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_558 ec5220_1133_1_635) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_959 q p ec5220_1133_1_421 ec5220_1133_1_85 ec5220_1133_1_558 ec5220_1133_1_635 (ec5220_1133_1_1094 q p)

private theorem ec5220_1133_1_1107 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_735 q p) ec5220_1133_1_422) ec5220_1133_1_733 → @LE.le Real Real.instLE (ec5220_1133_1_745 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_735 q p) ec5220_1133_1_422) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_539 ec5220_1133_1_733) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_959 q p (ec5220_1133_1_745 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_735 q p) ec5220_1133_1_422) ec5220_1133_1_539 ec5220_1133_1_733 (ec5220_1133_1_1097 q p)

private theorem ec5220_1133_1_1108 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec5220_1133_1_417 q p) (ec5220_1133_1_109 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_659 ec5220_1133_1_602) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_953 q p (ec5220_1133_1_417 q p) (ec5220_1133_1_109 q p) ec5220_1133_1_659 ec5220_1133_1_602 (ec5220_1133_1_950 q p ec5220_1133_1_478 (ec5220_1133_1_417 q p) (ec5220_1133_1_937 q p) (ec5220_1133_1_980 q p)) (ec5220_1133_1_1035 q p)

private theorem ec5220_1133_1_1109 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_659 ec5220_1133_1_602) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1108 q p (ec5220_1133_1_356 q p)

private theorem ec5220_1133_1_1110 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) ec5220_1133_1_839 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_779 ec5220_1133_1_839) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_954 q p ec5220_1133_1_779 ec5220_1133_1_839 Bool.false Bool.false (ec5220_1133_1_1102 q p)

private theorem ec5220_1133_1_1111 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) ec5220_1133_1_411 ec5220_1133_1_547 → @Eq Real ec5220_1133_1_411 ec5220_1133_1_69 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_530 ec5220_1133_1_547) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_957 q p ec5220_1133_1_69 ec5220_1133_1_411 ec5220_1133_1_530 ec5220_1133_1_547 (ec5220_1133_1_1104 q p)

private theorem ec5220_1133_1_1112 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec5220_1133_1_70 ec5220_1133_1_35)) (Nat.add ec5220_1133_1_667 ec5220_1133_1_577) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec5220_1133_1_951 q p) ec5220_1133_1_70 ec5220_1133_1_35 ec5220_1133_1_667 ec5220_1133_1_577 (ec5220_1133_1_958 q p ec5220_1133_1_36 ec5220_1133_1_663 (nat_lit 4) (ec5220_1133_1_950 q p ec5220_1133_1_493 ec5220_1133_1_36 (ec5220_1133_1_939 q p) (ec5220_1133_1_978 q p))) (ec5220_1133_1_1053 q p)

private theorem ec5220_1133_1_1113 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.mul (Nat.succ (nat_lit 63)) ec5220_1133_1_777) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_955 q p ec5220_1133_1_777 Bool.false (nat_lit 63) (ec5220_1133_1_1109 q p)

private theorem ec5220_1133_1_1114 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec5220_1133_1_69 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add (nat_lit 0) ec5220_1133_1_528) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_956 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec5220_1133_1_69 (nat_lit 0) ec5220_1133_1_528 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec5220_1133_1_951 q p)) (ec5220_1133_1_1105 q p)

private theorem ec5220_1133_1_1115 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add (nat_lit 0) ec5220_1133_1_528) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1114 q p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec5220_1133_1_1116 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) ec5220_1133_1_34 ec5220_1133_1_568 → @Eq Real ec5220_1133_1_34 ec5220_1133_1_292 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_776 ec5220_1133_1_568) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_957 q p ec5220_1133_1_292 ec5220_1133_1_34 ec5220_1133_1_776 ec5220_1133_1_568 (ec5220_1133_1_1112 q p)

private theorem ec5220_1133_1_1117 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.mul (Nat.succ (nat_lit 657)) ec5220_1133_1_540) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_955 q p ec5220_1133_1_540 Bool.true (nat_lit 657) (ec5220_1133_1_1115 q p)

private theorem ec5220_1133_1_1118 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec5220_1133_1_567 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_417 q p) ec5220_1133_1_36) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_649 ec5220_1133_1_798) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1000 q p (ec5220_1133_1_1005 q p)

private theorem ec5220_1133_1_1119 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_649 ec5220_1133_1_798) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1118 q p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec5220_1133_1_559 q p) (ec5220_1133_1_401 q p) Bool.false (nat_lit 2) (nat_lit 1) (ec5220_1133_1_555 q p) (@Eq.refl Bool Bool.true)).1 (ec5220_1133_1_973 q p))

private theorem ec5220_1133_1_1120 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec5220_1133_1_36 ec5220_1133_1_411 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_548 ec5220_1133_1_662) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1099 q p (ec5220_1133_1_979 q p)

private theorem ec5220_1133_1_1121 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_548 ec5220_1133_1_662) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1120 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

private theorem ec5220_1133_1_1122 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.mul (Nat.succ (nat_lit 63)) ec5220_1133_1_843) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_955 q p ec5220_1133_1_843 Bool.false (nat_lit 63) (ec5220_1133_1_1119 q p)

private theorem ec5220_1133_1_1123 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.mul (Nat.succ (nat_lit 191)) ec5220_1133_1_765) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_955 q p ec5220_1133_1_765 Bool.false (nat_lit 191) (ec5220_1133_1_1121 q p)

private theorem ec5220_1133_1_1124 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) ec5220_1133_1_792 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_770 ec5220_1133_1_792) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_954 q p ec5220_1133_1_770 ec5220_1133_1_792 Bool.false Bool.false (ec5220_1133_1_1123 q p)

private theorem ec5220_1133_1_1125 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec5220_1133_1_35 ec5220_1133_1_77 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_634 ec5220_1133_1_578) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1033 q p (ec5220_1133_1_1054 q p)

private theorem ec5220_1133_1_1126 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_634 ec5220_1133_1_578) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1125 q p ec5220_1133_1_154

private theorem ec5220_1133_1_1127 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec5220_1133_1_416 q p) (ec5220_1133_1_103 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_603 ec5220_1133_1_584) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1047 q p (ec5220_1133_1_1042 q p)

private theorem ec5220_1133_1_1128 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_603 ec5220_1133_1_584) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1127 q p (ec5220_1133_1_357 q p)

private theorem ec5220_1133_1_1129 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec5220_1133_1_730 q p) (ec5220_1133_1_709 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_561 ec5220_1133_1_622) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1078 q p (ec5220_1133_1_1001 q p)

private theorem ec5220_1133_1_1130 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.mul (Nat.succ (nat_lit 63)) ec5220_1133_1_760) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_955 q p ec5220_1133_1_760 Bool.false (nat_lit 63) (ec5220_1133_1_1126 q p)

private theorem ec5220_1133_1_1131 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.mul (Nat.succ (nat_lit 63)) ec5220_1133_1_758) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_955 q p ec5220_1133_1_758 Bool.false (nat_lit 63) (ec5220_1133_1_1128 q p)

private theorem ec5220_1133_1_1132 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) ec5220_1133_1_875 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_766 ec5220_1133_1_875) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_954 q p ec5220_1133_1_766 ec5220_1133_1_875 Bool.false Bool.false (ec5220_1133_1_1130 q p)

private theorem ec5220_1133_1_1133 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_561 ec5220_1133_1_622) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1129 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec5220_1133_1_727 q p) (ec5220_1133_1_706 q p) (ec5220_1133_1_976 q p))

private theorem ec5220_1133_1_1134 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec5220_1133_1_709 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_567 q p) (ec5220_1133_1_473 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_631 ec5220_1133_1_778) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1009 q p (ec5220_1133_1_1092 q p)

private theorem ec5220_1133_1_1135 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.mul (Nat.succ (nat_lit 63)) ec5220_1133_1_751) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_955 q p ec5220_1133_1_751 Bool.false (nat_lit 63) (ec5220_1133_1_1133 q p)

private theorem ec5220_1133_1_1136 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) ec5220_1133_1_900 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_757 ec5220_1133_1_900) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_954 q p ec5220_1133_1_757 ec5220_1133_1_900 Bool.false Bool.false (ec5220_1133_1_1135 q p)

private theorem ec5220_1133_1_1137 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec5220_1133_1_421 ec5220_1133_1_85 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_558 ec5220_1133_1_635) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1106 q p (ec5220_1133_1_1025 q p)

private theorem ec5220_1133_1_1138 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_558 ec5220_1133_1_635) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1137 q p ec5220_1133_1_306

private theorem ec5220_1133_1_1139 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) ec5220_1133_1_793 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_746 ec5220_1133_1_793) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_954 q p ec5220_1133_1_746 ec5220_1133_1_793 Bool.false Bool.false (ec5220_1133_1_1138 q p)

private theorem ec5220_1133_1_1140 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (ec5220_1133_1_416 q p) (ec5220_1133_1_745 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_583 ec5220_1133_1_538) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1050 q p (ec5220_1133_1_1098 q p)

private theorem ec5220_1133_1_1141 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_631 ec5220_1133_1_778) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1134 q p ((ec5220_1133_1_696 q p).2.2.2.2.2.2.1 ((ec5220_1133_1_678 q p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec5220_1133_1_52 (ec5220_1133_1_694 q p) ec5220_1133_1_508 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec5220_1133_1_559 q p) (nat_lit 0) ec5220_1133_1_116 (ec5220_1133_1_716 q p) (ec5220_1133_1_907 q p) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec5220_1133_1_771 q p Bool.true Bool.false (ec5220_1133_1_739 q p Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec5220_1133_1_712 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec5220_1133_1_401 q p) (nat_lit 0) ec5220_1133_1_172 (ec5220_1133_1_717 q p) (ec5220_1133_1_876 q p) (ec5220_1133_1_973 q p))) (ec5220_1133_1_947 q p))) (ec5220_1133_1_974 q p)))

private theorem ec5220_1133_1_1142 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.mul (Nat.succ (nat_lit 63)) ec5220_1133_1_840) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_955 q p ec5220_1133_1_840 Bool.false (nat_lit 63) (ec5220_1133_1_1141 q p)

private theorem ec5220_1133_1_1143 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) ec5220_1133_1_796 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_842 ec5220_1133_1_796) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_954 q p ec5220_1133_1_842 ec5220_1133_1_796 Bool.false Bool.false (ec5220_1133_1_1142 q p)

private theorem ec5220_1133_1_1144 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_730 q p) ec5220_1133_1_422) (Nat.add ec5220_1133_1_560 ec5220_1133_1_553) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1074 q p (ec5220_1133_1_1095 q p)

private theorem ec5220_1133_1_1145 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_735 q p) ec5220_1133_1_422) (Nat.add ec5220_1133_1_556 ec5220_1133_1_553) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1087 q p (ec5220_1133_1_1095 q p)

private theorem ec5220_1133_1_1146 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec5220_1133_1_34 ec5220_1133_1_292 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_776 ec5220_1133_1_568) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1116 q p (ec5220_1133_1_1059 q p)

private theorem ec5220_1133_1_1147 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_776 ec5220_1133_1_568) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1146 q p ec5220_1133_1_298

private theorem ec5220_1133_1_1148 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.mul (Nat.succ (nat_lit 63)) ec5220_1133_1_838) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_955 q p ec5220_1133_1_838 Bool.false (nat_lit 63) (ec5220_1133_1_1147 q p)

private theorem ec5220_1133_1_1149 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_811 q p) (Nat.add ec5220_1133_1_502 ec5220_1133_1_718) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1103 q p (ec5220_1133_1_1093 q p)

private theorem ec5220_1133_1_1150 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec5220_1133_1_411 ec5220_1133_1_69 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_530 ec5220_1133_1_547) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1111 q p (ec5220_1133_1_1085 q p)

private theorem ec5220_1133_1_1151 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_530 ec5220_1133_1_547) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1150 q p ec5220_1133_1_503

private theorem ec5220_1133_1_1152 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_794 ec5220_1133_1_780) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1083 q p (ec5220_1133_1_1113 q p)

private theorem ec5220_1133_1_1153 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.mul (Nat.succ (nat_lit 657)) ec5220_1133_1_711) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_955 q p ec5220_1133_1_711 Bool.false (nat_lit 657) (ec5220_1133_1_1151 q p)

private theorem ec5220_1133_1_1154 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec5220_1133_1_139 (ec5220_1133_1_601 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 5171072) ec5220_1133_1_187 (ec5220_1133_1_799 q p) (Nat.add ec5220_1133_1_502 ec5220_1133_1_718) ec5220_1133_1_139 (ec5220_1133_1_601 q p) (Nat.mul (nat_lit 40375) ec5220_1133_1_269) (Nat.mul (nat_lit 8) ec5220_1133_1_389) (ec5220_1133_1_819 q p ec5220_1133_1_69 ec5220_1133_1_269 (nat_lit 40375) (ec5220_1133_1_816 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5171072)) (ec5220_1133_1_940 q p))) (ec5220_1133_1_820 q p (ec5220_1133_1_594 q p) ec5220_1133_1_389 (nat_lit 8) (ec5220_1133_1_814 q p ec5220_1133_1_106 (ec5220_1133_1_594 q p) (ec5220_1133_1_670 q p) (ec5220_1133_1_815 q p))) (nat_lit 31) (@Eq.refl Bool Bool.true) Bool.false (ec5220_1133_1_1149 q p)

private theorem ec5220_1133_1_1155 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) ec5220_1133_1_912 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_892 ec5220_1133_1_912) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_954 q p ec5220_1133_1_892 ec5220_1133_1_912 Bool.false Bool.false (ec5220_1133_1_1152 q p)

private theorem ec5220_1133_1_1156 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) ec5220_1133_1_767 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_726 ec5220_1133_1_767) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_954 q p ec5220_1133_1_726 ec5220_1133_1_767 Bool.false Bool.false (ec5220_1133_1_1153 q p)

private theorem ec5220_1133_1_1157 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_804 q p) (Nat.add ec5220_1133_1_282 ec5220_1133_1_373) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec5220_1133_1_804 q p) ec5220_1133_1_139 (ec5220_1133_1_601 q p) ec5220_1133_1_282 ec5220_1133_1_373 (ec5220_1133_1_808 q p ec5220_1133_1_69 ec5220_1133_1_175 (nat_lit 40375) (ec5220_1133_1_802 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10586161184)) (ec5220_1133_1_925 q p))) (ec5220_1133_1_809 q p (ec5220_1133_1_594 q p) ec5220_1133_1_311 (nat_lit 8) (ec5220_1133_1_801 q p ec5220_1133_1_64 (ec5220_1133_1_594 q p) (ec5220_1133_1_661 q p) (ec5220_1133_1_806 q p))) (ec5220_1133_1_1154 q p)

private theorem ec5220_1133_1_1158 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_804 q p) (Nat.mul (Nat.succ (nat_lit 65535)) ec5220_1133_1_456) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_807 q p ec5220_1133_1_456 Bool.false (nat_lit 65535) (ec5220_1133_1_1157 q p)

private theorem ec5220_1133_1_1159 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_804 q p) ec5220_1133_1_545 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_804 q p) (Nat.add ec5220_1133_1_485 ec5220_1133_1_545) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec5220_1133_1_804 q p) ec5220_1133_1_485 ec5220_1133_1_545 Bool.false Bool.true (ec5220_1133_1_1158 q p)

private theorem ec5220_1133_1_1160 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_804 q p) (Nat.add ec5220_1133_1_485 ec5220_1133_1_545) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1159 q p (ec5220_1133_1_807 q p ec5220_1133_1_526 Bool.true (nat_lit 7) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec5220_1133_1_804 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec5220_1133_1_594 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_582 q p) ec5220_1133_1_145) ec5220_1133_1_369 ec5220_1133_1_420 (ec5220_1133_1_808 q p (ec5220_1133_1_594 q p) ec5220_1133_1_335 (nat_lit 65536) (ec5220_1133_1_802 q p ec5220_1133_1_64 (ec5220_1133_1_594 q p) (ec5220_1133_1_661 q p) (ec5220_1133_1_806 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec5220_1133_1_804 q p) (ec5220_1133_1_582 q p) ec5220_1133_1_145 ec5220_1133_1_256 ec5220_1133_1_237 (ec5220_1133_1_801 q p ec5220_1133_1_12 (ec5220_1133_1_582 q p) ec5220_1133_1_266 (ec5220_1133_1_914 q p)) (ec5220_1133_1_824 q p (nat_lit 1048576) (ec5220_1133_1_938 q p))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.true (ec5220_1133_1_582 q p)).2.1 ((ec5220_1133_1_573 q p).1 (ec5220_1133_1_650 q p) (ec5220_1133_1_297 q p)))))

private theorem ec5220_1133_1_1161 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_770 ec5220_1133_1_792) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1124 q p (ec5220_1133_1_1089 q p)

private theorem ec5220_1133_1_1162 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT ec5220_1133_1_143 (ec5220_1133_1_582 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 10586161184) ec5220_1133_1_99 (ec5220_1133_1_791 q p) (Nat.add ec5220_1133_1_485 ec5220_1133_1_545) ec5220_1133_1_143 (ec5220_1133_1_582 q p) (Nat.mul (nat_lit 329703424) ec5220_1133_1_170) (ec5220_1133_1_121 ec5220_1133_1_12) (ec5220_1133_1_824 q p (nat_lit 329703424) (ec5220_1133_1_938 q p)) (ec5220_1133_1_802 q p ec5220_1133_1_12 (ec5220_1133_1_582 q p) ec5220_1133_1_266 (ec5220_1133_1_914 q p)) (nat_lit 7) (@Eq.refl Bool Bool.true) (ec5220_1133_1_1160 q p)

private theorem ec5220_1133_1_1163 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_829 q p) (Nat.add ec5220_1133_1_260 ec5220_1133_1_229) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec5220_1133_1_829 q p) ec5220_1133_1_143 (ec5220_1133_1_582 q p) ec5220_1133_1_260 ec5220_1133_1_229 (ec5220_1133_1_831 q p ec5220_1133_1_69 ec5220_1133_1_195 (nat_lit 329703424) (ec5220_1133_1_830 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2637627404)) (ec5220_1133_1_933 q p))) (ec5220_1133_1_826 q p ec5220_1133_1_29 (ec5220_1133_1_582 q p) ec5220_1133_1_257 (ec5220_1133_1_921 q p)) (ec5220_1133_1_1162 q p)

private theorem ec5220_1133_1_1164 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_829 q p) (Nat.mul (Nat.succ (nat_lit 1)) ec5220_1133_1_424) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec5220_1133_1_829 q p) ec5220_1133_1_424 Bool.true (nat_lit 1) (ec5220_1133_1_1163 q p)

private theorem ec5220_1133_1_1165 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_829 q p) ec5220_1133_1_454 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_829 q p) (Nat.add ec5220_1133_1_450 ec5220_1133_1_454) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec5220_1133_1_829 q p) ec5220_1133_1_450 ec5220_1133_1_454 Bool.true Bool.false (ec5220_1133_1_1164 q p)

private theorem ec5220_1133_1_1166 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_829 q p) (Nat.add ec5220_1133_1_450 ec5220_1133_1_454) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1165 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec5220_1133_1_829 q p) (ec5220_1133_1_593 q p) (ec5220_1133_1_706 q p) ec5220_1133_1_321 ec5220_1133_1_327 (ec5220_1133_1_831 q p (ec5220_1133_1_582 q p) ec5220_1133_1_243 (nat_lit 2) (ec5220_1133_1_830 q p ec5220_1133_1_29 (ec5220_1133_1_582 q p) ec5220_1133_1_257 (ec5220_1133_1_921 q p))) (ec5220_1133_1_826 q p ec5220_1133_1_53 (ec5220_1133_1_706 q p) (ec5220_1133_1_660 q p) (ec5220_1133_1_828 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec5220_1133_1_451 q p) (ec5220_1133_1_559 q p) (ec5220_1133_1_414 q p) (ec5220_1133_1_706 q p) (ec5220_1133_1_593 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec5220_1133_1_507 q p (ec5220_1133_1_559 q p)) (ec5220_1133_1_706 q p) (ec5220_1133_1_734 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec5220_1133_1_451 q p) (ec5220_1133_1_559 q p) (ec5220_1133_1_527 q p) (ec5220_1133_1_621 q p) (ec5220_1133_1_734 q p) (ec5220_1133_1_460 q p) (ec5220_1133_1_564 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec5220_1133_1_559 q p) (ec5220_1133_1_527 q p) ec5220_1133_1_69 (ec5220_1133_1_527 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec5220_1133_1_527 q p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p) (ec5220_1133_1_621 q p) (ec5220_1133_1_527 q p) (ec5220_1133_1_734 q p) (ec5220_1133_1_564 q p) (ec5220_1133_1_460 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec5220_1133_1_559 q p) ec5220_1133_1_69 (ec5220_1133_1_527 q p) (ec5220_1133_1_527 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec5220_1133_1_527 q p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec5220_1133_1_451 q p) (nat_lit 2) (ec5220_1133_1_401 q p) (ec5220_1133_1_582 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec5220_1133_1_582 q p))) (ec5220_1133_1_769 q p)))

private theorem ec5220_1133_1_1167 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT ec5220_1133_1_142 (ec5220_1133_1_706 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 2637627404) ec5220_1133_1_120 (ec5220_1133_1_823 q p) (Nat.add ec5220_1133_1_450 ec5220_1133_1_454) ec5220_1133_1_142 (ec5220_1133_1_706 q p) (Nat.mul (nat_lit 659406848) ec5220_1133_1_211) (ec5220_1133_1_156 ec5220_1133_1_53) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec5220_1133_1_829 q p) ec5220_1133_1_69 ec5220_1133_1_211 (nat_lit 659406848) (ec5220_1133_1_826 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2637627404)) (ec5220_1133_1_933 q p))) (ec5220_1133_1_830 q p ec5220_1133_1_53 (ec5220_1133_1_706 q p) (ec5220_1133_1_660 q p) (ec5220_1133_1_828 q p)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec5220_1133_1_1166 q p)

private theorem ec5220_1133_1_1168 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (ec5220_1133_1_706 q p) (ec5220_1133_1_727 q p) → @LT.lt Real Real.instLT ec5220_1133_1_142 (ec5220_1133_1_727 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_729 q p (ec5220_1133_1_727 q p) (ec5220_1133_1_1167 q p)

private theorem ec5220_1133_1_1169 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (ec5220_1133_1_706 q p) (ec5220_1133_1_732 q p) → @LT.lt Real Real.instLT ec5220_1133_1_142 (ec5220_1133_1_732 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_729 q p (ec5220_1133_1_732 q p) (ec5220_1133_1_1167 q p)

private theorem ec5220_1133_1_1170 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT ec5220_1133_1_142 (ec5220_1133_1_732 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1169 q p (ec5220_1133_1_707 q p).1

private theorem ec5220_1133_1_1171 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_746 ec5220_1133_1_793) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1139 q p (ec5220_1133_1_1079 q p)

private theorem ec5220_1133_1_1172 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_788 q p) (Nat.add ec5220_1133_1_259 ec5220_1133_1_261) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_789 q p ec5220_1133_1_142 (ec5220_1133_1_732 q p) ec5220_1133_1_259 ec5220_1133_1_261 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec5220_1133_1_788 q p) ec5220_1133_1_69 ec5220_1133_1_161 (nat_lit 659406848) (ec5220_1133_1_787 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2637627400)) (ec5220_1133_1_923 q p))) (ec5220_1133_1_784 q p ec5220_1133_1_26 (ec5220_1133_1_732 q p) ec5220_1133_1_267 (ec5220_1133_1_909 q p)) (ec5220_1133_1_1170 q p)

private theorem ec5220_1133_1_1173 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_788 q p) ec5220_1133_1_353 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_788 q p) (Nat.add ec5220_1133_1_423 ec5220_1133_1_353) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_790 q p ec5220_1133_1_423 ec5220_1133_1_353 Bool.true Bool.true (ec5220_1133_1_1172 q p)

private theorem ec5220_1133_1_1174 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT ec5220_1133_1_142 (ec5220_1133_1_727 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1168 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec5220_1133_1_727 q p) (ec5220_1133_1_706 q p) (ec5220_1133_1_976 q p))

private theorem ec5220_1133_1_1175 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_788 q p) (Nat.add ec5220_1133_1_423 ec5220_1133_1_353) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1173 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec5220_1133_1_788 q p) ec5220_1133_1_264 Bool.true (nat_lit 659406844) (ec5220_1133_1_789 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec5220_1133_1_69 (nat_lit 0) ec5220_1133_1_203 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec5220_1133_1_788 q p)) (ec5220_1133_1_936 q p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec5220_1133_1_1176 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_754 q p) (Nat.add ec5220_1133_1_183 ec5220_1133_1_168) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_759 q p ec5220_1133_1_142 (ec5220_1133_1_727 q p) ec5220_1133_1_183 ec5220_1133_1_168 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec5220_1133_1_754 q p) ec5220_1133_1_69 ec5220_1133_1_111 (nat_lit 659406848) (ec5220_1133_1_756 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2637627396)) (ec5220_1133_1_899 q p))) (ec5220_1133_1_753 q p ec5220_1133_1_27 (ec5220_1133_1_727 q p) ec5220_1133_1_277 (ec5220_1133_1_755 q p)) (ec5220_1133_1_1174 q p)

private theorem ec5220_1133_1_1177 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_754 q p) ec5220_1133_1_305 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_754 q p) (Nat.add ec5220_1133_1_392 ec5220_1133_1_305) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec5220_1133_1_754 q p) ec5220_1133_1_392 ec5220_1133_1_305 Bool.true Bool.true (ec5220_1133_1_1176 q p)

private theorem ec5220_1133_1_1178 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_754 q p) (Nat.add ec5220_1133_1_392 ec5220_1133_1_305) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1177 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec5220_1133_1_754 q p) ec5220_1133_1_204 Bool.true (nat_lit 659406846) (ec5220_1133_1_759 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec5220_1133_1_69 (nat_lit 0) ec5220_1133_1_88 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec5220_1133_1_754 q p)) (ec5220_1133_1_918 q p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec5220_1133_1_1179 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_788 q p) (Nat.add ec5220_1133_1_435 ec5220_1133_1_524) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_790 q p ec5220_1133_1_435 ec5220_1133_1_524 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec5220_1133_1_788 q p) ec5220_1133_1_135 ec5220_1133_1_131 ec5220_1133_1_333 ec5220_1133_1_268 (ec5220_1133_1_787 q p ec5220_1133_1_38 ec5220_1133_1_135 (ec5220_1133_1_747 q p) (ec5220_1133_1_785 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec5220_1133_1_788 q p) ec5220_1133_1_69 ec5220_1133_1_203 (nat_lit 3) (ec5220_1133_1_936 q p)) ec5220_1133_1_543) (ec5220_1133_1_1175 q p)

private theorem ec5220_1133_1_1180 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec5220_1133_1_69 (ec5220_1133_1_727 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 2637627396) ec5220_1133_1_66 (ec5220_1133_1_743 q p) (Nat.add ec5220_1133_1_392 ec5220_1133_1_305) ec5220_1133_1_69 (ec5220_1133_1_727 q p) ec5220_1133_1_88 (ec5220_1133_1_73 ec5220_1133_1_27) (ec5220_1133_1_918 q p) (ec5220_1133_1_756 q p ec5220_1133_1_27 (ec5220_1133_1_727 q p) ec5220_1133_1_277 (ec5220_1133_1_755 q p)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.true (ec5220_1133_1_1178 q p)

private theorem ec5220_1133_1_1181 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec5220_1133_1_135 (ec5220_1133_1_732 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 2637627400) ec5220_1133_1_112 (ec5220_1133_1_774 q p) (Nat.add ec5220_1133_1_435 ec5220_1133_1_524) ec5220_1133_1_135 (ec5220_1133_1_732 q p) (ec5220_1133_1_155 ec5220_1133_1_38) (ec5220_1133_1_129 ec5220_1133_1_26) (ec5220_1133_1_784 q p ec5220_1133_1_38 ec5220_1133_1_135 (ec5220_1133_1_747 q p) (ec5220_1133_1_785 q p)) (ec5220_1133_1_787 q p ec5220_1133_1_26 (ec5220_1133_1_732 q p) ec5220_1133_1_267 (ec5220_1133_1_909 q p)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.true (ec5220_1133_1_1179 q p)

private theorem ec5220_1133_1_1182 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (ec5220_1133_1_735 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_730 q p) ec5220_1133_1_422) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_557 ec5220_1133_1_737) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1088 q p (ec5220_1133_1_1144 q p)

private theorem ec5220_1133_1_1183 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_849 q p) (Nat.add ec5220_1133_1_163 ec5220_1133_1_280) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec5220_1133_1_849 q p) ec5220_1133_1_69 (ec5220_1133_1_727 q p) ec5220_1133_1_163 ec5220_1133_1_280 (ec5220_1133_1_851 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec5220_1133_1_944 q p)) (ec5220_1133_1_943 q p) (ec5220_1133_1_1180 q p)

private theorem ec5220_1133_1_1184 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_867 q p) (Nat.add ec5220_1133_1_344 ec5220_1133_1_280) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec5220_1133_1_867 q p) ec5220_1133_1_135 (ec5220_1133_1_732 q p) ec5220_1133_1_344 ec5220_1133_1_280 (ec5220_1133_1_869 q p ec5220_1133_1_68 ec5220_1133_1_135 (ec5220_1133_1_847 q p) (ec5220_1133_1_860 q p)) (ec5220_1133_1_965 q p) (ec5220_1133_1_1181 q p)

private theorem ec5220_1133_1_1185 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (ec5220_1133_1_745 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_735 q p) ec5220_1133_1_422) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_539 ec5220_1133_1_733) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1107 q p (ec5220_1133_1_1145 q p)

private theorem ec5220_1133_1_1186 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_805 ec5220_1133_1_885) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1045 q p (ec5220_1133_1_1161 q p)

private theorem ec5220_1133_1_1187 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_779 ec5220_1133_1_839) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1110 q p (ec5220_1133_1_1148 q p)

private theorem ec5220_1133_1_1188 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_849 q p) (Nat.add ec5220_1133_1_511 ec5220_1133_1_409) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec5220_1133_1_849 q p) ec5220_1133_1_511 ec5220_1133_1_409 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec5220_1133_1_849 q p) (ec5220_1133_1_732 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_727 q p) ec5220_1133_1_69) ec5220_1133_1_344 ec5220_1133_1_410 (ec5220_1133_1_851 q p ec5220_1133_1_68 (ec5220_1133_1_732 q p) (ec5220_1133_1_744 q p) (ec5220_1133_1_850 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec5220_1133_1_849 q p) (ec5220_1133_1_727 q p) ec5220_1133_1_69 ec5220_1133_1_280 ec5220_1133_1_217 (ec5220_1133_1_943 q p) (ec5220_1133_1_852 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec5220_1133_1_944 q p))) (ec5220_1133_1_707 q p).2.1) (ec5220_1133_1_1183 q p)

private theorem ec5220_1133_1_1189 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_867 q p) (Nat.add ec5220_1133_1_510 ec5220_1133_1_436) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec5220_1133_1_867 q p) ec5220_1133_1_510 ec5220_1133_1_436 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec5220_1133_1_867 q p) (ec5220_1133_1_742 q p) (ec5220_1133_1_741 q p) ec5220_1133_1_163 ec5220_1133_1_446 (ec5220_1133_1_869 q p (nat_lit 1) (ec5220_1133_1_742 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec5220_1133_1_966 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec5220_1133_1_867 q p) (ec5220_1133_1_732 q p) ec5220_1133_1_135 ec5220_1133_1_280 ec5220_1133_1_347 (ec5220_1133_1_965 q p) (ec5220_1133_1_861 q p ec5220_1133_1_68 ec5220_1133_1_135 (ec5220_1133_1_847 q p) (ec5220_1133_1_860 q p))) (ec5220_1133_1_736 q p)) (ec5220_1133_1_1184 q p)

private theorem ec5220_1133_1_1190 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) ec5220_1133_1_904 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_895 ec5220_1133_1_904) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_954 q p ec5220_1133_1_895 ec5220_1133_1_904 Bool.false Bool.false (ec5220_1133_1_1187 q p)

private theorem ec5220_1133_1_1191 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (ec5220_1133_1_732 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec5220_1133_1_727 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_844 q p) (Nat.add ec5220_1133_1_511 ec5220_1133_1_409) (ec5220_1133_1_732 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec5220_1133_1_727 q p)) ec5220_1133_1_347 ec5220_1133_1_332 (ec5220_1133_1_852 q p ec5220_1133_1_68 (ec5220_1133_1_732 q p) (ec5220_1133_1_744 q p) (ec5220_1133_1_850 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec5220_1133_1_849 q p) (ec5220_1133_1_727 q p) ec5220_1133_1_273 (nat_lit 2) (ec5220_1133_1_851 q p ec5220_1133_1_8 (ec5220_1133_1_727 q p) ec5220_1133_1_236 (ec5220_1133_1_924 q p))) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec5220_1133_1_1188 q p)

private theorem ec5220_1133_1_1192 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (ec5220_1133_1_742 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec5220_1133_1_732 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_859 q p) (Nat.add ec5220_1133_1_510 ec5220_1133_1_436) (ec5220_1133_1_742 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec5220_1133_1_732 q p)) ec5220_1133_1_217 ec5220_1133_1_332 (ec5220_1133_1_861 q p (nat_lit 1) (ec5220_1133_1_742 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec5220_1133_1_966 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec5220_1133_1_867 q p) (ec5220_1133_1_732 q p) ec5220_1133_1_273 (nat_lit 2) (ec5220_1133_1_869 q p ec5220_1133_1_8 (ec5220_1133_1_732 q p) (ec5220_1133_1_750 q p) (ec5220_1133_1_930 q p))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec5220_1133_1_1189 q p)

private theorem ec5220_1133_1_1193 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec5220_1133_1_742 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) (ec5220_1133_1_732 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_987 q p (ec5220_1133_1_1192 q p)

private theorem ec5220_1133_1_1194 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_726 ec5220_1133_1_767) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1156 q p (ec5220_1133_1_1131 q p)

private theorem ec5220_1133_1_1195 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_766 ec5220_1133_1_875) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1132 q p (ec5220_1133_1_1171 q p)

private theorem ec5220_1133_1_1196 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_892 ec5220_1133_1_912) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1155 q p (ec5220_1133_1_1186 q p)

private theorem ec5220_1133_1_1197 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_539 ec5220_1133_1_733) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1185 q p (ec5220_1133_1_1193 q p)

private theorem ec5220_1133_1_1198 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.mul (Nat.succ (nat_lit 63)) ec5220_1133_1_795) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_955 q p ec5220_1133_1_795 Bool.false (nat_lit 63) (ec5220_1133_1_1197 q p)

private theorem ec5220_1133_1_1199 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_895 ec5220_1133_1_904) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1190 q p (ec5220_1133_1_1195 q p)

private theorem ec5220_1133_1_1200 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) ec5220_1133_1_935 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_929 ec5220_1133_1_935) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_954 q p ec5220_1133_1_929 ec5220_1133_1_935 Bool.false Bool.true (ec5220_1133_1_1199 q p)

private theorem ec5220_1133_1_1201 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_842 ec5220_1133_1_796) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1143 q p (ec5220_1133_1_1198 q p)

private theorem ec5220_1133_1_1202 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_757 ec5220_1133_1_900) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1136 q p (ec5220_1133_1_1201 q p)

private theorem ec5220_1133_1_1203 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p) ec5220_1133_1_98 (ec5220_1133_1_857 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_934 q p

private theorem ec5220_1133_1_1206 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_879 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_879 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_879 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_883 q p

private theorem ec5220_1133_1_1207 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1322295288) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1322295288) ec5220_1133_1_42 (ec5220_1133_1_748 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1322295288) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1322295288) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1322295288) ec5220_1133_1_42 (ec5220_1133_1_748 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_42 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_764 q p

private theorem ec5220_1133_1_1209 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_954 q p

private theorem ec5220_1133_1_1210 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_879 q p) ec5220_1133_1_69 ec5220_1133_1_281 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_879 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec5220_1133_1_69) (Nat.mul n ec5220_1133_1_281) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_891 q p

private theorem ec5220_1133_1_1211 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1322295308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1322295308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1322295308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_221 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_880 q p

private theorem ec5220_1133_1_1213 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1322295288) ec5220_1133_1_42 (ec5220_1133_1_748 q p) ec5220_1133_1_42 (ec5220_1133_1_748 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_761 q p

private theorem ec5220_1133_1_1214 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p) ec5220_1133_1_221 (ec5220_1133_1_873 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_878 q p

private theorem ec5220_1133_1_1215 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1322295308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1322295308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1322295308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_221 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_882 q p

private theorem ec5220_1133_1_1216 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1322295288) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1322295288) ec5220_1133_1_42 (ec5220_1133_1_748 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1322295288) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1322295288) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1322295288) ec5220_1133_1_42 (ec5220_1133_1_748 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_42 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_762 q p

private theorem ec5220_1133_1_1217 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1322295288) ec5220_1133_1_42 (ec5220_1133_1_748 q p) ec5220_1133_1_0 ec5220_1133_1_288 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_901 q p

private theorem ec5220_1133_1_1218 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p) ec5220_1133_1_40 (ec5220_1133_1_772 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_967 q p

private theorem ec5220_1133_1_1219 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_955 q p

private theorem ec5220_1133_1_1220 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_763 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_763 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_763 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_768 q p

private theorem ec5220_1133_1_1222 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p)) ec5220_1133_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_221 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_975 q p

private theorem ec5220_1133_1_1225 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), Not (@LE.le Real Real.instLE (ec5220_1133_1_742 q p) (ec5220_1133_1_404 q p)) → @LT.lt Real Real.instLT (ec5220_1133_1_1223 q p) (ec5220_1133_1_1208 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Not (@LE.le Real Real.instLE (ec5220_1133_1_742 q p) (ec5220_1133_1_404 q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec5220_1133_1_1208 q p) (ec5220_1133_1_1223 q p) h

private theorem ec5220_1133_1_1226 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), Not (@LE.le Real Real.instLE (ec5220_1133_1_742 q p) (ec5220_1133_1_404 q p)) → False :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Not (@LE.le Real Real.instLE (ec5220_1133_1_742 q p) (ec5220_1133_1_404 q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) (Nat.add ec5220_1133_1_962 ec5220_1133_1_968) (ec5220_1133_1_1209 q p ec5220_1133_1_962 ec5220_1133_1_968 Bool.true Bool.true (ec5220_1133_1_1209 q p ec5220_1133_1_911 ec5220_1133_1_928 Bool.true Bool.false (ec5220_1133_1_1209 q p ec5220_1133_1_841 ec5220_1133_1_845 Bool.true Bool.false (ec5220_1133_1_1209 q p ec5220_1133_1_810 ec5220_1133_1_549 Bool.true Bool.true (ec5220_1133_1_1219 q p ec5220_1133_1_800 Bool.true (nat_lit 63) (ec5220_1133_1_1182 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.true Bool.false Bool.false (nat_lit 0) (nat_lit 1) (ec5220_1133_1_1221 q p) (ec5220_1133_1_727 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1322295288) ec5220_1133_1_42 (ec5220_1133_1_748 q p) (Nat.add ec5220_1133_1_394 ec5220_1133_1_300) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec5220_1133_1_1221 q p) (nat_lit 0) (ec5220_1133_1_81 ec5220_1133_1_0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec5220_1133_1_1212 q p)) (ec5220_1133_1_1207 q p ec5220_1133_1_0 (ec5220_1133_1_1221 q p) ec5220_1133_1_288 (ec5220_1133_1_1213 q p)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec5220_1133_1_1212 q p) ec5220_1133_1_394 ec5220_1133_1_300 Bool.true Bool.true (ec5220_1133_1_1220 q p ec5220_1133_1_150 (ec5220_1133_1_1221 q p) ec5220_1133_1_210 ec5220_1133_1_174 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec5220_1133_1_1212 q p) ec5220_1133_1_69 ec5220_1133_1_100 (nat_lit 330573821) (ec5220_1133_1_1207 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1322295288)) (ec5220_1133_1_1217 q p))) (ec5220_1133_1_1216 q p ec5220_1133_1_0 (ec5220_1133_1_1221 q p) ec5220_1133_1_288 (ec5220_1133_1_1213 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p) (Nat.add ec5220_1133_1_497 ec5220_1133_1_684) ec5220_1133_1_150 (ec5220_1133_1_1221 q p) (Nat.mul (nat_lit 330573821) ec5220_1133_1_281) (ec5220_1133_1_226 ec5220_1133_1_40) (ec5220_1133_1_1210 q p (nat_lit 330573821) (ec5220_1133_1_1222 q p)) (ec5220_1133_1_1211 q p ec5220_1133_1_40 (ec5220_1133_1_1221 q p) (ec5220_1133_1_1204 q p) (ec5220_1133_1_1203 q p)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec5220_1133_1_1206 q p ec5220_1133_1_497 ec5220_1133_1_684 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec5220_1133_1_1224 q p) ec5220_1133_1_135 ec5220_1133_1_131 ec5220_1133_1_387 ec5220_1133_1_326 (ec5220_1133_1_1211 q p ec5220_1133_1_98 ec5220_1133_1_135 (ec5220_1133_1_1205 q p) (ec5220_1133_1_1214 q p)) (ec5220_1133_1_1210 q p (nat_lit 3) (ec5220_1133_1_1222 q p)) ec5220_1133_1_543) (ec5220_1133_1_1206 q p ec5220_1133_1_462 ec5220_1133_1_562 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec5220_1133_1_1224 q p) ec5220_1133_1_137 (ec5220_1133_1_1208 q p) ec5220_1133_1_307 ec5220_1133_1_340 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec5220_1133_1_1224 q p) ec5220_1133_1_69 ec5220_1133_1_235 (nat_lit 330573824) (ec5220_1133_1_1211 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1322295308)) (ec5220_1133_1_969 q p))) (ec5220_1133_1_1215 q p ec5220_1133_1_19 (ec5220_1133_1_1208 q p) ec5220_1133_1_232 (ec5220_1133_1_1218 q p)) (ec5220_1133_1_1070 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken (ec5220_1133_1_1223 q p) (ec5220_1133_1_1208 q p) (ec5220_1133_1_1225 q p h)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec5220_1133_1_1224 q p) (ec5220_1133_1_1208 q p) (ec5220_1133_1_741 q p) ec5220_1133_1_339 ec5220_1133_1_504 (ec5220_1133_1_1211 q p ec5220_1133_1_19 (ec5220_1133_1_1208 q p) ec5220_1133_1_232 (ec5220_1133_1_1218 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec5220_1133_1_1224 q p) (ec5220_1133_1_1221 q p) ec5220_1133_1_135 ec5220_1133_1_359 ec5220_1133_1_386 (ec5220_1133_1_1215 q p ec5220_1133_1_40 (ec5220_1133_1_1221 q p) (ec5220_1133_1_1204 q p) (ec5220_1133_1_1203 q p)) (ec5220_1133_1_1215 q p ec5220_1133_1_98 ec5220_1133_1_135 (ec5220_1133_1_1205 q p) (ec5220_1133_1_1214 q p))) (ec5220_1133_1_736 q p)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec5220_1133_1_1212 q p) ec5220_1133_1_218 Bool.true (nat_lit 330573820) (ec5220_1133_1_1220 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec5220_1133_1_69 (nat_lit 0) ec5220_1133_1_115 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec5220_1133_1_1212 q p)) (ec5220_1133_1_1216 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1322295288)) (ec5220_1133_1_1217 q p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))) (ec5220_1133_1_1191 q p)))) (ec5220_1133_1_1117 q p)) (ec5220_1133_1_1194 q p)) (ec5220_1133_1_1196 q p)) (ec5220_1133_1_1200 q p (ec5220_1133_1_1209 q p ec5220_1133_1_893 ec5220_1133_1_917 Bool.true Bool.false (ec5220_1133_1_1209 q p ec5220_1133_1_740 ec5220_1133_1_846 Bool.true Bool.false (ec5220_1133_1_1219 q p ec5220_1133_1_738 Bool.true (nat_lit 63) (ec5220_1133_1_1140 q p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec5220_1133_1_1223 q p) (ec5220_1133_1_1208 q p) (ec5220_1133_1_1225 q p h) ((ec5220_1133_1_350 q p).1 (ec5220_1133_1_972 q p))))) (ec5220_1133_1_1122 q p)) (ec5220_1133_1_1202 q p)))) (@Eq.refl Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem card_bin_le : (Fintype.card p.Bin : ℝ) ≤ p.B ^ 381 := by
  rw [p.card_bin, count_eq]
  exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec5220_1133_1_742 q p) (ec5220_1133_1_404 q p)) (ec5220_1133_1_1226 q p))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Construct_Pulse
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_toPL _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.cell_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Window.trims_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Building the filtered multiplication circuit

This proves the construction step of the pulse theorem
(`Construction`), using the integer split theorem.
See "The circuit" and t:born. We follow the algorithm and reason
compositionally about birth cost using `Birth.Can`. In particular,
the results of earlier steps are available at all later stages of
the construction.

Order:

* Set up budgets for log widths and birth errors.
* Derive vector fan and gap split rules (`Toolkit`).
* Construct a branch with small-width factor packets, then the
  two-branch multiplication step (`fork`).
* Iterate, bounding log widths linearly in degree times `log⁴ B`.

We need just two copies of the computation: lead and full (rather
than operating coefficientwise on polynomials). They are run as
a single circuit over the product ring. In particular, the two
have common geometry.
-/

noncomputable section

open NumberField

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
namespace Build

/-!
### Budgets for the circuit construction

We use **integer** budgets for log widths: one unit is
`(log B)⁴ / 10`, enough to cover a split (fan or gap), a sum
over all bins, or a subtraction. This gives simple width
bookkeeping as we follow the pulse algorithm; ten units per
stage suffice.

Similarly `fee` is our unit for birth error, namely the allowance
for one gap split on a paired signal (`2n` scalars). A fee also
suffices for all fan splits of a branch. Thus a stage incurs
at most three fees.
-/

section

variable {q : ℕ} (p : Params q)

theorem step_nonneg : 0 ≤ step p := by
  unfold step
  positivity

variable {p}

namespace Room
variable (h : Room p)
include h

omit h in
theorem _root_.ec51394_2693_1_58 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec51394_2693_1_44 ec51394_2693_1_13) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec51394_2693_1_13) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec51394_2693_1_13) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec51394_2693_1_44 ec51394_2693_1_13 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

omit h in
theorem _root_.ec51394_2693_1_95 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000004) ec51394_2693_1_15 ec51394_2693_1_94 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 400000004) ec51394_2693_1_15 ec51394_2693_1_94) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec51394_2693_1_15 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 400000004) ec51394_2693_1_15 ec51394_2693_1_94

omit h in
theorem _root_.ec51394_2693_1_96 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000004) ec51394_2693_1_15 ec51394_2693_1_94 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 400000004) ec51394_2693_1_15 ec51394_2693_1_94) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec51394_2693_1_15 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 400000004) ec51394_2693_1_15 ec51394_2693_1_94

omit h in
theorem _root_.ec51394_2693_1_97 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000004) ec51394_2693_1_15 ec51394_2693_1_94 ec51394_2693_1_15 ec51394_2693_1_94 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 400000004) ec51394_2693_1_15 ec51394_2693_1_94

omit h in
theorem _root_.ec51394_2693_1_129 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000004) ec51394_2693_1_15 ec51394_2693_1_94 ec51394_2693_1_3 ec51394_2693_1_35 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 400000004) ec51394_2693_1_15 ec51394_2693_1_94 ec51394_2693_1_3 ec51394_2693_1_72 ec51394_2693_1_35 ec51394_2693_1_97

omit h in
theorem _root_.ec51394_2693_1_139 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_2693_1_72 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 400000004) ec51394_2693_1_15 ec51394_2693_1_94 (Nat.add ec51394_2693_1_39 ec51394_2693_1_46) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_2693_1_72 (nat_lit 0) (ec51394_2693_1_18 ec51394_2693_1_3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec51394_2693_1_98) (ec51394_2693_1_96 ec51394_2693_1_3 ec51394_2693_1_72 ec51394_2693_1_35 ec51394_2693_1_97) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec51394_2693_1_98 ec51394_2693_1_39 ec51394_2693_1_46 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec51394_2693_1_98 ec51394_2693_1_29 Bool.true (nat_lit 99999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec51394_2693_1_98 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_2693_1_16 (nat_lit 0) ec51394_2693_1_24 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec51394_2693_1_98) (ec51394_2693_1_95 (nat_lit 1) ec51394_2693_1_16 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 400000004)) ec51394_2693_1_129) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec51394_2693_1_98 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100000000) ec51394_2693_1_16) ec51394_2693_1_72 ec51394_2693_1_28 ec51394_2693_1_31 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec51394_2693_1_98 ec51394_2693_1_16 ec51394_2693_1_26 (nat_lit 100000000) (ec51394_2693_1_96 (nat_lit 1) ec51394_2693_1_16 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 400000004)) ec51394_2693_1_129)) (ec51394_2693_1_95 ec51394_2693_1_3 ec51394_2693_1_72 ec51394_2693_1_35 ec51394_2693_1_97) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec51394_2693_1_72 ec51394_2693_1_16 Bool.false (nat_lit 100000000) (nat_lit 0) ec51394_2693_1_58)))

set_option maxRecDepth 4000000 in
theorem log : Real.log p.B ≤ step p := by
  exact (let cse_0 := @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p;
let cse_1 := Real.log cse_0;
let cse_2 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_0;
let cse_3 := ec51394_2693_1_38 cse_1 ec51394_2693_1_14;
let cse_4 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_2;
let cse_5 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_3;
let cse_6 := (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false cse_1 ec51394_2693_1_14 ((by decide +kernel))).2;
let cse_7 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 397436) ec51394_2693_1_37 cse_5 ec51394_2693_1_105;
let cse_8 := @HMul.hMul Real Real Real (@instHMul Real Real.instMul) cse_3 ec51394_2693_1_50;
let cse_9 := @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) cse_3 ec51394_2693_1_44;
let cse_10 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_8;
let cse_11 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right cse_3 ec51394_2693_1_50 Bool.false (nat_lit 1) (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec51394_2693_1_44 Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10)));
let cse_12 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) cse_8 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44));
let cse_13 := cse_6.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_2693_1_72 cse_2 ec51394_2693_1_139 h);
let cse_14 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 397436) ec51394_2693_1_40 cse_4 cse_7;
let cse_15 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 397436) ec51394_2693_1_41 ec51394_2693_1_77 cse_14;
let cse_16 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec51394_2693_1_4 cse_3 cse_12;
let cse_17 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 44) ec51394_2693_1_11 cse_16;
let cse_18 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 44) ec51394_2693_1_11 cse_16;
let cse_19 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec51394_2693_1_11 cse_16;
let cse_20 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 44) ec51394_2693_1_11 cse_16;
let cse_21 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 397436) ec51394_2693_1_42 cse_10 cse_15;
let cse_22 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 397436) ec51394_2693_1_45 ec51394_2693_1_6 cse_21;
let cse_23 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 397436) ec51394_2693_1_48 ec51394_2693_1_5 cse_22;
let cse_24 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 397436) ec51394_2693_1_51 ec51394_2693_1_7 cse_23;
let cse_25 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 397436) ec51394_2693_1_52 cse_24;
let cse_26 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 397436) ec51394_2693_1_52 cse_24;
let cse_27 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 397436) ec51394_2693_1_52 cse_24;
let cse_28 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 397436) ec51394_2693_1_52 cse_24;
let cse_29 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 397436) ec51394_2693_1_52 cse_24;
let cse_30 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_25;
let cse_31 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM cse_25;
let cse_32 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_25;
let cse_33 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_25;
let cse_34 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_25;
let cse_35 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev cse_25;
let cse_36 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul cse_25;
let cse_37 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE cse_25;
let cse_38 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 44) ec51394_2693_1_11 cse_16 ec51394_2693_1_4 cse_3 cse_12 cse_20;
let cse_39 := cse_28 ec51394_2693_1_51 ec51394_2693_1_7 cse_23 cse_29;
let cse_40 := cse_26 ec51394_2693_1_51 ec51394_2693_1_7 cse_23 cse_29;
let cse_41 := cse_26 ec51394_2693_1_48 ec51394_2693_1_5 cse_22 cse_40;
let cse_42 := cse_26 ec51394_2693_1_45 ec51394_2693_1_6 cse_21 cse_41;
let cse_43 := cse_26 ec51394_2693_1_42 cse_10 cse_15 cse_42;
let cse_44 := cse_26 ec51394_2693_1_41 ec51394_2693_1_77 cse_14 cse_43;
let cse_45 := cse_26 ec51394_2693_1_40 cse_4 cse_7 cse_44;
let cse_46 := cse_28 ec51394_2693_1_40 cse_4 cse_7 cse_44;
let cse_47 := cse_26 ec51394_2693_1_37 cse_5 ec51394_2693_1_105 cse_45;
let cse_48 := cse_26 ec51394_2693_1_27 ec51394_2693_1_49 ec51394_2693_1_85 cse_47;
let cse_49 := cse_27 ec51394_2693_1_27 ec51394_2693_1_49 ec51394_2693_1_85 cse_47;
let cse_50 := cse_26 ec51394_2693_1_23 ec51394_2693_1_10 ec51394_2693_1_61 cse_48;
let cse_51 := cse_28 ec51394_2693_1_23 ec51394_2693_1_10 ec51394_2693_1_61 cse_48;
let cse_52 := cse_26 ec51394_2693_1_12 ec51394_2693_1_8 ec51394_2693_1_47 cse_50;
let cse_53 := cse_26 ec51394_2693_1_0 ec51394_2693_1_16 ec51394_2693_1_33 cse_52;
@Classical.byContradiction (@LE.le Real Real.instLE cse_1 cse_9) fun (h_1 : Not (@LE.le Real Real.instLE cse_1 cse_9)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 397436) ec51394_2693_1_52 cse_24 (Nat.add ec51394_2693_1_137 ec51394_2693_1_138) (cse_32 ec51394_2693_1_137 ec51394_2693_1_138 Bool.true Bool.false (cse_32 ec51394_2693_1_130 ec51394_2693_1_135 Bool.true Bool.false (cse_32 ec51394_2693_1_117 ec51394_2693_1_121 Bool.true Bool.true (cse_36 ec51394_2693_1_112 Bool.true (nat_lit 511) (cse_30 cse_10 cse_4 ec51394_2693_1_84 ec51394_2693_1_79 (cse_27 ec51394_2693_1_42 cse_10 cse_15 cse_42) cse_46 (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false cse_8 cse_2 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe cse_1 cse_9 h_1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 44) ec51394_2693_1_11 cse_16 (Nat.add ec51394_2693_1_36 ec51394_2693_1_43) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_8 (nat_lit 0) (ec51394_2693_1_20 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP cse_19) (cse_18 (nat_lit 1) cse_8 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) cse_38) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_19 ec51394_2693_1_36 ec51394_2693_1_43 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_19 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_3 (nat_lit 0) ec51394_2693_1_34 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM cse_19) (cse_17 ec51394_2693_1_4 cse_3 cse_12 cse_20) cse_13) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev cse_19 cse_3 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) cse_8) ec51394_2693_1_30 ec51394_2693_1_32 (cse_18 ec51394_2693_1_4 cse_3 cse_12 cse_20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_19 cse_8 ec51394_2693_1_25 (nat_lit 10) (cse_17 (nat_lit 1) cse_8 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) cse_38)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear cse_8 cse_3 Bool.false (nat_lit 1) (nat_lit 9) cse_11))))))) (cse_32 ec51394_2693_1_67 ec51394_2693_1_102 Bool.true Bool.true (cse_36 ec51394_2693_1_60 Bool.true (nat_lit 26978) (cse_30 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_2693_1_16 (nat_lit 0) ec51394_2693_1_59 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM cse_25) (cse_28 ec51394_2693_1_0 ec51394_2693_1_16 ec51394_2693_1_33 cse_52) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (cse_36 ec51394_2693_1_101 Bool.true (nat_lit 390) (cse_30 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec51394_2693_1_16) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec51394_2693_1_49) ec51394_2693_1_63 ec51394_2693_1_76 (cse_34 ec51394_2693_1_16 ec51394_2693_1_57 (nat_lit 69) (cse_27 ec51394_2693_1_0 ec51394_2693_1_16 ec51394_2693_1_33 cse_52)) (cse_33 ec51394_2693_1_49 ec51394_2693_1_69 (nat_lit 100) (cse_28 ec51394_2693_1_27 ec51394_2693_1_49 ec51394_2693_1_85 cse_47)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)))) (cse_32 ec51394_2693_1_110 ec51394_2693_1_133 Bool.false Bool.false (cse_36 ec51394_2693_1_108 Bool.false (nat_lit 511) (cse_35 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) cse_4) cse_5 ec51394_2693_1_81 ec51394_2693_1_73 (cse_34 cse_4 ec51394_2693_1_78 (nat_lit 4) (cse_27 ec51394_2693_1_40 cse_4 cse_7 cse_44)) (cse_28 ec51394_2693_1_37 cse_5 ec51394_2693_1_105 cse_45) cse_6.2.1)) (cse_32 ec51394_2693_1_120 ec51394_2693_1_125 Bool.false Bool.false (cse_36 ec51394_2693_1_118 Bool.false (nat_lit 1535) (cse_35 ec51394_2693_1_6 ec51394_2693_1_77 ec51394_2693_1_86 ec51394_2693_1_80 (cse_27 ec51394_2693_1_45 ec51394_2693_1_6 cse_21 cse_41) (cse_28 ec51394_2693_1_41 ec51394_2693_1_77 cse_14 cse_43) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec51394_2693_1_72 Bool.false (nat_lit 100000000) (nat_lit 1) ec51394_2693_1_58))) (cse_36 ec51394_2693_1_124 Bool.false (nat_lit 1535) (cse_35 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec51394_2693_1_19 ec51394_2693_1_9) ec51394_2693_1_6 ec51394_2693_1_106 ec51394_2693_1_87 (cse_31 ec51394_2693_1_19 ec51394_2693_1_9 ec51394_2693_1_93 ec51394_2693_1_56 (cse_34 ec51394_2693_1_7 ec51394_2693_1_91 (nat_lit 8) (cse_27 ec51394_2693_1_51 ec51394_2693_1_7 cse_23 cse_29)) (cse_27 (nat_lit 1) ec51394_2693_1_9 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 397436)) cse_53)) (cse_28 ec51394_2693_1_45 ec51394_2693_1_6 cse_21 cse_41) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 100000000) (nat_lit 8) (nat_lit 2) (nat_lit 390625) ((by decide +kernel)) ((by decide +kernel)))))))) (cse_32 ec51394_2693_1_134 ec51394_2693_1_136 Bool.false Bool.false (cse_32 ec51394_2693_1_111 ec51394_2693_1_128 Bool.false Bool.false (cse_36 ec51394_2693_1_107 Bool.false (nat_lit 511) (cse_35 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec51394_2693_1_8) ec51394_2693_1_5 ec51394_2693_1_62 ec51394_2693_1_89 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM cse_25 ec51394_2693_1_8 ec51394_2693_1_62 (cse_28 ec51394_2693_1_12 ec51394_2693_1_8 ec51394_2693_1_47 cse_50)) (cse_28 ec51394_2693_1_48 ec51394_2693_1_5 cse_22 cse_40) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv Bool.false (nat_lit 10)))) (cse_32 ec51394_2693_1_119 ec51394_2693_1_100 Bool.false Bool.false (cse_36 ec51394_2693_1_115 Bool.false (nat_lit 11775) (cse_35 ec51394_2693_1_49 ec51394_2693_1_7 ec51394_2693_1_70 ec51394_2693_1_90 cse_49 cse_39 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))) (cse_36 ec51394_2693_1_99 Bool.false (nat_lit 1535) (cse_35 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) ec51394_2693_1_10) ec51394_2693_1_9 ec51394_2693_1_68 ec51394_2693_1_55 (cse_34 ec51394_2693_1_10 ec51394_2693_1_66 (nat_lit 8) (cse_27 ec51394_2693_1_23 ec51394_2693_1_10 ec51394_2693_1_61 cse_48)) (cse_28 (nat_lit 1) ec51394_2693_1_9 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 397436)) cse_53) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 390625) (nat_lit 8) (nat_lit 5) ((by decide +kernel))))))) (cse_32 ec51394_2693_1_131 ec51394_2693_1_132 Bool.false Bool.false (cse_32 ec51394_2693_1_123 ec51394_2693_1_104 Bool.false Bool.false (cse_36 ec51394_2693_1_122 Bool.false (nat_lit 511) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq cse_25 ec51394_2693_1_8 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec51394_2693_1_22 ec51394_2693_1_10) ec51394_2693_1_64 ec51394_2693_1_116 (cse_27 ec51394_2693_1_12 ec51394_2693_1_8 ec51394_2693_1_47 cse_50) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP cse_25 ec51394_2693_1_22 ec51394_2693_1_10 ec51394_2693_1_92 ec51394_2693_1_65 (cse_33 ec51394_2693_1_7 ec51394_2693_1_90 (nat_lit 1) cse_39) cse_51) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5) ((by decide +kernel)) ((by decide +kernel))))) (cse_36 ec51394_2693_1_103 Bool.false (nat_lit 45) (cse_37 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec51394_2693_1_49) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec51394_2693_1_10) ec51394_2693_1_75 ec51394_2693_1_71 (cse_34 ec51394_2693_1_49 ec51394_2693_1_70 (nat_lit 594) cse_49) (cse_33 ec51394_2693_1_10 ec51394_2693_1_65 (nat_lit 256) cse_51) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1))) (cse_32 ec51394_2693_1_113 ec51394_2693_1_127 Bool.false Bool.false (cse_36 ec51394_2693_1_109 Bool.false (nat_lit 1535) (cse_37 ec51394_2693_1_77 cse_4 ec51394_2693_1_82 ec51394_2693_1_79 (cse_27 ec51394_2693_1_41 ec51394_2693_1_77 cse_14 cse_43) cse_46 (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec51394_2693_1_72 cse_2 h ec51394_2693_1_139))) (cse_36 ec51394_2693_1_126 Bool.false (nat_lit 511) (cse_35 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_5 ec51394_2693_1_5) cse_10 ec51394_2693_1_114 ec51394_2693_1_83 (cse_31 cse_5 ec51394_2693_1_5 ec51394_2693_1_74 ec51394_2693_1_88 (cse_27 ec51394_2693_1_37 cse_5 ec51394_2693_1_105 cse_45) (cse_27 ec51394_2693_1_48 ec51394_2693_1_5 cse_22 cse_40)) (cse_28 ec51394_2693_1_42 cse_10 cse_15 cse_42) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false cse_8 cse_3 Bool.false (nat_lit 1) (nat_lit 10) cse_11 ((by decide +kernel))).1 cse_13))))))) ((by decide +kernel)))

omit h in
theorem _root_.ec51394_3108_1_41 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

omit h in
theorem _root_.ec51394_3108_1_114 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 390625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 390625) (nat_lit 8) (nat_lit 5) (@Eq.refl Bool Bool.true)

omit h in
theorem _root_.ec51394_3108_1_140 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5204) ec51394_3108_1_81) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5204) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5204) ec51394_3108_1_81 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5204) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5204) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5204) ec51394_3108_1_81 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec51394_3108_1_81 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5204) ec51394_3108_1_81

omit h in
theorem _root_.ec51394_3108_1_143 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5204) ec51394_3108_1_81) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5204) ec51394_3108_1_81 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5204) ec51394_3108_1_81 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 5204) ec51394_3108_1_81 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5204) ec51394_3108_1_81 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 5204) ec51394_3108_1_81

omit h in
theorem _root_.ec51394_3108_1_147 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5204) ec51394_3108_1_81), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5204) ec51394_3108_1_81 s ec51394_3108_1_81 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5204) ec51394_3108_1_81

omit h in
theorem _root_.ec51394_3108_1_153 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5204) ec51394_3108_1_81) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5204) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5204) ec51394_3108_1_81 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5204) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5204) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5204) ec51394_3108_1_81 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec51394_3108_1_81 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5204) ec51394_3108_1_81

omit h in
theorem _root_.ec51394_3108_1_157 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5204) ec51394_3108_1_81) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5204) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5204) ec51394_3108_1_81 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5204) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5204) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5204) ec51394_3108_1_81 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5204) ec51394_3108_1_81

omit h in
theorem _root_.ec51394_3108_1_216 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 100000000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 390625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 100000000) (nat_lit 8) (nat_lit 2) (nat_lit 390625) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)

omit h in
theorem _root_.ec51394_3108_1_217 :
    And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)

omit h in
theorem _root_.ec51394_3108_1_220 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  ec51394_3108_1_217.1

omit h in
theorem _root_.ec51394_3108_1_376 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec51394_3108_1_304 ec51394_3108_1_46) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec51394_3108_1_46) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec51394_3108_1_46) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec51394_3108_1_304 ec51394_3108_1_46 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

omit h in
theorem _root_.ec51394_3108_1_429 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44308) ec51394_3108_1_85 ec51394_3108_1_394 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44308) ec51394_3108_1_85 ec51394_3108_1_394) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec51394_3108_1_85 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 44308) ec51394_3108_1_85 ec51394_3108_1_394

omit h in
theorem _root_.ec51394_3108_1_430 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1116576) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1116576) ec51394_3108_1_87 ec51394_3108_1_391 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1116576) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1116576) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1116576) ec51394_3108_1_87 ec51394_3108_1_391) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec51394_3108_1_87 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1116576) ec51394_3108_1_87 ec51394_3108_1_391

omit h in
theorem _root_.ec51394_3108_1_432 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44308) ec51394_3108_1_85 ec51394_3108_1_394 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44308) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44308) ec51394_3108_1_85 ec51394_3108_1_394 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 44308) ec51394_3108_1_85 ec51394_3108_1_394

omit h in
theorem _root_.ec51394_3108_1_433 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1116576) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1116576) ec51394_3108_1_87 ec51394_3108_1_391 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1116576) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1116576) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1116576) ec51394_3108_1_87 ec51394_3108_1_391) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec51394_3108_1_87 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1116576) ec51394_3108_1_87 ec51394_3108_1_391

omit h in
theorem _root_.ec51394_3108_1_434 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1116576) ec51394_3108_1_87 ec51394_3108_1_391 ec51394_3108_1_87 ec51394_3108_1_391 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1116576) ec51394_3108_1_87 ec51394_3108_1_391

omit h in
theorem _root_.ec51394_3108_1_435 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44308) ec51394_3108_1_85 ec51394_3108_1_394 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44308) ec51394_3108_1_85 ec51394_3108_1_394) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec51394_3108_1_85 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 44308) ec51394_3108_1_85 ec51394_3108_1_394

omit h in
theorem _root_.ec51394_3108_1_437 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1116576) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1116576) ec51394_3108_1_87 ec51394_3108_1_391 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1116576) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1116576) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1116576) ec51394_3108_1_87 ec51394_3108_1_391 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1116576) ec51394_3108_1_87 ec51394_3108_1_391

omit h in
theorem _root_.ec51394_3108_1_438 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44308) ec51394_3108_1_85 ec51394_3108_1_394 ec51394_3108_1_85 ec51394_3108_1_394 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 44308) ec51394_3108_1_85 ec51394_3108_1_394

omit h in
theorem _root_.ec51394_3108_1_439 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec51394_3108_1_428 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec51394_3108_1_428 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec51394_3108_1_428

omit h in
theorem _root_.ec51394_3108_1_440 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_3108_1_428 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_3108_1_428 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec51394_3108_1_428

omit h in
theorem _root_.ec51394_3108_1_441 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_3108_1_431 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_3108_1_431 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec51394_3108_1_431

omit h in
theorem _root_.ec51394_3108_1_442 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_3108_1_428 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_3108_1_428 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec51394_3108_1_428

omit h in
theorem _root_.ec51394_3108_1_445 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec51394_3108_1_33 ec51394_3108_1_422 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec51394_3108_1_33 ec51394_3108_1_422) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec51394_3108_1_33 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec51394_3108_1_33 ec51394_3108_1_422

omit h in
theorem _root_.ec51394_3108_1_447 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec51394_3108_1_33 ec51394_3108_1_422 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec51394_3108_1_33 ec51394_3108_1_422) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec51394_3108_1_33 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec51394_3108_1_33 ec51394_3108_1_422

omit h in
theorem _root_.ec51394_3108_1_449 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec51394_3108_1_33 ec51394_3108_1_422 ec51394_3108_1_33 ec51394_3108_1_422 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec51394_3108_1_33 ec51394_3108_1_422

omit h in
theorem _root_.ec51394_3108_1_452 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_3108_1_451 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_3108_1_451 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec51394_3108_1_451

omit h in
theorem _root_.ec51394_3108_1_454 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_3108_1_451 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_3108_1_451 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec51394_3108_1_451

omit h in
theorem _root_.ec51394_3108_1_478 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 109096) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109096) ec51394_3108_1_139 ec51394_3108_1_450 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109096) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 109096) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 109096) ec51394_3108_1_139 ec51394_3108_1_450) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec51394_3108_1_139 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 109096) ec51394_3108_1_139 ec51394_3108_1_450

omit h in
theorem _root_.ec51394_3108_1_479 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109096) ec51394_3108_1_139 ec51394_3108_1_450 ec51394_3108_1_139 ec51394_3108_1_450 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 109096) ec51394_3108_1_139 ec51394_3108_1_450

omit h in
theorem _root_.ec51394_3108_1_480 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18130000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18130000) ec51394_3108_1_123 ec51394_3108_1_446 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18130000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18130000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18130000) ec51394_3108_1_123 ec51394_3108_1_446) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec51394_3108_1_123 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 18130000) ec51394_3108_1_123 ec51394_3108_1_446

omit h in
theorem _root_.ec51394_3108_1_481 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 109096) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109096) ec51394_3108_1_139 ec51394_3108_1_450 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109096) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 109096) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 109096) ec51394_3108_1_139 ec51394_3108_1_450) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec51394_3108_1_139 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 109096) ec51394_3108_1_139 ec51394_3108_1_450

omit h in
theorem _root_.ec51394_3108_1_482 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18130000) ec51394_3108_1_123 ec51394_3108_1_446 ec51394_3108_1_123 ec51394_3108_1_446 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 18130000) ec51394_3108_1_123 ec51394_3108_1_446

omit h in
theorem _root_.ec51394_3108_1_483 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 109096) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109096) ec51394_3108_1_139 ec51394_3108_1_450 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109096) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 109096) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109096) ec51394_3108_1_139 ec51394_3108_1_450 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 109096) ec51394_3108_1_139 ec51394_3108_1_450

omit h in
theorem _root_.ec51394_3108_1_485 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18130000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18130000) ec51394_3108_1_123 ec51394_3108_1_446 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18130000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18130000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18130000) ec51394_3108_1_123 ec51394_3108_1_446 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 18130000) ec51394_3108_1_123 ec51394_3108_1_446

omit h in
theorem _root_.ec51394_3108_1_487 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18130000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18130000) ec51394_3108_1_123 ec51394_3108_1_446 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18130000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18130000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18130000) ec51394_3108_1_123 ec51394_3108_1_446) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec51394_3108_1_123 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 18130000) ec51394_3108_1_123 ec51394_3108_1_446

omit h in
theorem _root_.ec51394_3108_1_488 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_3108_1_486 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_3108_1_486 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec51394_3108_1_486

omit h in
theorem _root_.ec51394_3108_1_489 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_3108_1_486 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_3108_1_486 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec51394_3108_1_486 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec51394_3108_1_486

omit h in
theorem _root_.ec51394_3108_1_490 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec51394_3108_1_484 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec51394_3108_1_484 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec51394_3108_1_484

omit h in
theorem _root_.ec51394_3108_1_491 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_3108_1_484 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_3108_1_484 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec51394_3108_1_484 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec51394_3108_1_484

omit h in
theorem _root_.ec51394_3108_1_492 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_3108_1_484 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_3108_1_484 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec51394_3108_1_484

omit h in
theorem _root_.ec51394_3108_1_494 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec51394_3108_1_484 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec51394_3108_1_484 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec51394_3108_1_484 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec51394_3108_1_484

omit h in
theorem _root_.ec51394_3108_1_495 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec51394_3108_1_486 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec51394_3108_1_486 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec51394_3108_1_486 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec51394_3108_1_486

omit h in
theorem _root_.ec51394_3108_1_496 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_3108_1_484 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_3108_1_484 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec51394_3108_1_484

omit h in
theorem _root_.ec51394_3108_1_497 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_3108_1_486 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_3108_1_486 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec51394_3108_1_486

omit h in
theorem _root_.ec51394_3108_1_498 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec51394_3108_1_486 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec51394_3108_1_486 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec51394_3108_1_486

omit h in
theorem _root_.ec51394_3108_1_499 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec51394_3108_1_90 ec51394_3108_1_461 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec51394_3108_1_90 ec51394_3108_1_461) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec51394_3108_1_90 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 108) ec51394_3108_1_90 ec51394_3108_1_461

omit h in
theorem _root_.ec51394_3108_1_500 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec51394_3108_1_79 ec51394_3108_1_460 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50700) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 50700) ec51394_3108_1_79 ec51394_3108_1_460) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec51394_3108_1_79 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 50700) ec51394_3108_1_79 ec51394_3108_1_460

omit h in
theorem _root_.ec51394_3108_1_501 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec51394_3108_1_79 ec51394_3108_1_460 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50700) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 50700) ec51394_3108_1_79 ec51394_3108_1_460) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec51394_3108_1_79 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 50700) ec51394_3108_1_79 ec51394_3108_1_460

omit h in
theorem _root_.ec51394_3108_1_502 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec51394_3108_1_77 ec51394_3108_1_463 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec51394_3108_1_77 ec51394_3108_1_463) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec51394_3108_1_77 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1076) ec51394_3108_1_77 ec51394_3108_1_463

omit h in
theorem _root_.ec51394_3108_1_503 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec51394_3108_1_90 ec51394_3108_1_461 ec51394_3108_1_90 ec51394_3108_1_461 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 108) ec51394_3108_1_90 ec51394_3108_1_461

omit h in
theorem _root_.ec51394_3108_1_504 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec51394_3108_1_90 ec51394_3108_1_461 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec51394_3108_1_90 ec51394_3108_1_461 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 108) ec51394_3108_1_90 ec51394_3108_1_461

omit h in
theorem _root_.ec51394_3108_1_505 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec51394_3108_1_79 ec51394_3108_1_460 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50700) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec51394_3108_1_79 ec51394_3108_1_460 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 50700) ec51394_3108_1_79 ec51394_3108_1_460

omit h in
theorem _root_.ec51394_3108_1_506 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec51394_3108_1_77 ec51394_3108_1_463 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec51394_3108_1_77 ec51394_3108_1_463) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec51394_3108_1_77 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1076) ec51394_3108_1_77 ec51394_3108_1_463

omit h in
theorem _root_.ec51394_3108_1_507 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec51394_3108_1_77 ec51394_3108_1_463 ec51394_3108_1_77 ec51394_3108_1_463 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1076) ec51394_3108_1_77 ec51394_3108_1_463

omit h in
theorem _root_.ec51394_3108_1_508 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec51394_3108_1_79 ec51394_3108_1_460 ec51394_3108_1_79 ec51394_3108_1_460 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 50700) ec51394_3108_1_79 ec51394_3108_1_460

omit h in
theorem _root_.ec51394_3108_1_511 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec51394_3108_1_74 ec51394_3108_1_464 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec51394_3108_1_74 ec51394_3108_1_464) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec51394_3108_1_74 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 503944) ec51394_3108_1_74 ec51394_3108_1_464

omit h in
theorem _root_.ec51394_3108_1_514 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec51394_3108_1_90 ec51394_3108_1_461 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec51394_3108_1_90 ec51394_3108_1_461) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec51394_3108_1_90 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 108) ec51394_3108_1_90 ec51394_3108_1_461

omit h in
theorem _root_.ec51394_3108_1_515 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec51394_3108_1_74 ec51394_3108_1_464 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec51394_3108_1_74 ec51394_3108_1_464) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec51394_3108_1_74 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 503944) ec51394_3108_1_74 ec51394_3108_1_464

omit h in
theorem _root_.ec51394_3108_1_517 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec51394_3108_1_77 ec51394_3108_1_463 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec51394_3108_1_77 ec51394_3108_1_463 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1076) ec51394_3108_1_77 ec51394_3108_1_463

omit h in
theorem _root_.ec51394_3108_1_518 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec51394_3108_1_74 ec51394_3108_1_464 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec51394_3108_1_74 ec51394_3108_1_464 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 503944) ec51394_3108_1_74 ec51394_3108_1_464

omit h in
theorem _root_.ec51394_3108_1_519 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec51394_3108_1_74 ec51394_3108_1_464 ec51394_3108_1_74 ec51394_3108_1_464 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 503944) ec51394_3108_1_74 ec51394_3108_1_464

omit h in
theorem _root_.ec51394_3108_1_520 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec51394_3108_1_510 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec51394_3108_1_510 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec51394_3108_1_510

omit h in
theorem _root_.ec51394_3108_1_521 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_3108_1_510 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_3108_1_510 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec51394_3108_1_510

omit h in
theorem _root_.ec51394_3108_1_522 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec51394_3108_1_516 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec51394_3108_1_516 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec51394_3108_1_516

omit h in
theorem _root_.ec51394_3108_1_523 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_3108_1_512 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_3108_1_512 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec51394_3108_1_512

omit h in
theorem _root_.ec51394_3108_1_524 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_3108_1_516 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_3108_1_516 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec51394_3108_1_516

omit h in
theorem _root_.ec51394_3108_1_525 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_3108_1_516 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_3108_1_516 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec51394_3108_1_516

omit h in
theorem _root_.ec51394_3108_1_526 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_3108_1_512 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_3108_1_512 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec51394_3108_1_512

omit h in
theorem _root_.ec51394_3108_1_527 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_3108_1_509 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_3108_1_509 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec51394_3108_1_509

omit h in
theorem _root_.ec51394_3108_1_528 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_3108_1_509 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_3108_1_509 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec51394_3108_1_509

omit h in
theorem _root_.ec51394_3108_1_529 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_3108_1_510 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_3108_1_510 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec51394_3108_1_510

omit h in
theorem _root_.ec51394_3108_1_530 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000004) ec51394_3108_1_42 ec51394_3108_1_471 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 400000004) ec51394_3108_1_42 ec51394_3108_1_471) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec51394_3108_1_42 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 400000004) ec51394_3108_1_42 ec51394_3108_1_471

omit h in
theorem _root_.ec51394_3108_1_531 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000004) ec51394_3108_1_42 ec51394_3108_1_471 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 400000004) ec51394_3108_1_42 ec51394_3108_1_471) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec51394_3108_1_42 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 400000004) ec51394_3108_1_42 ec51394_3108_1_471

omit h in
theorem _root_.ec51394_3108_1_532 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000004) ec51394_3108_1_42 ec51394_3108_1_471 ec51394_3108_1_42 ec51394_3108_1_471 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 400000004) ec51394_3108_1_42 ec51394_3108_1_471

omit h in
theorem _root_.ec51394_3108_1_546 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec51394_3108_1_418) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 100000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec51394_3108_1_418 Bool.false (nat_lit 100000000) (nat_lit 1) ec51394_3108_1_376

omit h in
theorem _root_.ec51394_3108_1_550 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_3108_1_486 ec51394_3108_1_56 ec51394_3108_1_215 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_3108_1_486 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec51394_3108_1_56) (Nat.mul n ec51394_3108_1_215) :=
  ec51394_3108_1_488 ec51394_3108_1_56 ec51394_3108_1_215

omit h in
theorem _root_.ec51394_3108_1_551 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5204) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5204) ec51394_3108_1_81 ec51394_3108_1_541 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5204) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5204) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5204) ec51394_3108_1_81 ec51394_3108_1_541 d t :=
  ec51394_3108_1_157 ec51394_3108_1_541

omit h in
theorem _root_.ec51394_3108_1_552 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5204) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5204) ec51394_3108_1_81 ec51394_3108_1_541 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5204) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5204) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5204) ec51394_3108_1_81 ec51394_3108_1_541) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec51394_3108_1_81 d) :=
  ec51394_3108_1_153 ec51394_3108_1_541

omit h in
theorem _root_.ec51394_3108_1_554 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5204) ec51394_3108_1_81 ec51394_3108_1_541 ec51394_3108_1_81 ec51394_3108_1_541 :=
  ec51394_3108_1_147 ec51394_3108_1_541

omit h in
theorem _root_.ec51394_3108_1_555 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5204) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5204) ec51394_3108_1_81 ec51394_3108_1_541 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5204) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5204) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5204) ec51394_3108_1_81 ec51394_3108_1_541) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec51394_3108_1_81 d) :=
  ec51394_3108_1_140 ec51394_3108_1_541

omit h in
theorem _root_.ec51394_3108_1_556 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_3108_1_553 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_3108_1_553 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec51394_3108_1_553

omit h in
theorem _root_.ec51394_3108_1_557 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_3108_1_484 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec51394_3108_1_56) ec51394_3108_1_258 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_3108_1_484 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec51394_3108_1_56)) (Nat.mul n ec51394_3108_1_258) :=
  ec51394_3108_1_496 ec51394_3108_1_56 ec51394_3108_1_258

omit h in
theorem _root_.ec51394_3108_1_558 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_3108_1_553 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec51394_3108_1_553 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec51394_3108_1_553

omit h in
theorem _root_.ec51394_3108_1_568 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44308) ec51394_3108_1_85 ec51394_3108_1_394 ec51394_3108_1_36 ec51394_3108_1_322 :=
  ec51394_3108_1_432 ec51394_3108_1_36 ec51394_3108_1_28 ec51394_3108_1_322 ec51394_3108_1_438

omit h in
theorem _root_.ec51394_3108_1_569 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1116576) ec51394_3108_1_87 ec51394_3108_1_391 ec51394_3108_1_39 ec51394_3108_1_317 :=
  ec51394_3108_1_437 ec51394_3108_1_39 ec51394_3108_1_29 ec51394_3108_1_317 ec51394_3108_1_434

omit h in
theorem _root_.ec51394_3108_1_571 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec51394_3108_1_33 ec51394_3108_1_422 ec51394_3108_1_22 ec51394_3108_1_191 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec51394_3108_1_33 ec51394_3108_1_422 ec51394_3108_1_22 ec51394_3108_1_325 ec51394_3108_1_191 ec51394_3108_1_449

omit h in
theorem _root_.ec51394_3108_1_574 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18130000) ec51394_3108_1_123 ec51394_3108_1_446 ec51394_3108_1_78 ec51394_3108_1_393 :=
  ec51394_3108_1_485 ec51394_3108_1_78 ec51394_3108_1_25 ec51394_3108_1_393 ec51394_3108_1_482

omit h in
theorem _root_.ec51394_3108_1_575 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109096) ec51394_3108_1_139 ec51394_3108_1_450 ec51394_3108_1_72 ec51394_3108_1_395 :=
  ec51394_3108_1_483 ec51394_3108_1_72 ec51394_3108_1_25 ec51394_3108_1_395 ec51394_3108_1_479

omit h in
theorem _root_.ec51394_3108_1_577 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec51394_3108_1_90 ec51394_3108_1_461 ec51394_3108_1_52 ec51394_3108_1_420 :=
  ec51394_3108_1_504 ec51394_3108_1_52 ec51394_3108_1_25 ec51394_3108_1_420 ec51394_3108_1_503

omit h in
theorem _root_.ec51394_3108_1_578 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec51394_3108_1_79 ec51394_3108_1_460 ec51394_3108_1_50 ec51394_3108_1_320 :=
  ec51394_3108_1_505 ec51394_3108_1_50 ec51394_3108_1_325 ec51394_3108_1_320 ec51394_3108_1_508

omit h in
theorem _root_.ec51394_3108_1_579 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec51394_3108_1_74 ec51394_3108_1_464 ec51394_3108_1_44 ec51394_3108_1_319 :=
  ec51394_3108_1_518 ec51394_3108_1_44 ec51394_3108_1_325 ec51394_3108_1_319 ec51394_3108_1_519

omit h in
theorem _root_.ec51394_3108_1_580 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec51394_3108_1_77 ec51394_3108_1_463 ec51394_3108_1_40 ec51394_3108_1_423 :=
  ec51394_3108_1_517 ec51394_3108_1_40 ec51394_3108_1_25 ec51394_3108_1_423 ec51394_3108_1_507

omit h in
theorem _root_.ec51394_3108_1_581 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44308) ec51394_3108_1_85 ec51394_3108_1_394 ec51394_3108_1_8 ec51394_3108_1_180 :=
  ec51394_3108_1_432 ec51394_3108_1_8 ec51394_3108_1_27 ec51394_3108_1_180 ec51394_3108_1_568

omit h in
theorem _root_.ec51394_3108_1_582 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1116576) ec51394_3108_1_87 ec51394_3108_1_391 ec51394_3108_1_1 ec51394_3108_1_133 :=
  ec51394_3108_1_437 ec51394_3108_1_1 ec51394_3108_1_56 ec51394_3108_1_133 ec51394_3108_1_569

omit h in
theorem _root_.ec51394_3108_1_583 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000004) ec51394_3108_1_42 ec51394_3108_1_471 ec51394_3108_1_2 ec51394_3108_1_177 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 400000004) ec51394_3108_1_42 ec51394_3108_1_471 ec51394_3108_1_2 ec51394_3108_1_418 ec51394_3108_1_177 ec51394_3108_1_532

omit h in
theorem _root_.ec51394_3108_1_585 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5204) ec51394_3108_1_81 ec51394_3108_1_541 ec51394_3108_1_37 ec51394_3108_1_476 :=
  ec51394_3108_1_551 ec51394_3108_1_37 ec51394_3108_1_30 ec51394_3108_1_476 ec51394_3108_1_554

omit h in
theorem _root_.ec51394_3108_1_588 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec51394_3108_1_79 ec51394_3108_1_460 ec51394_3108_1_6 ec51394_3108_1_178 :=
  ec51394_3108_1_505 ec51394_3108_1_6 ec51394_3108_1_29 ec51394_3108_1_178 ec51394_3108_1_578

omit h in
theorem _root_.ec51394_3108_1_589 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec51394_3108_1_74 ec51394_3108_1_464 ec51394_3108_1_17 ec51394_3108_1_204 :=
  ec51394_3108_1_518 ec51394_3108_1_17 ec51394_3108_1_29 ec51394_3108_1_204 ec51394_3108_1_579

omit h in
theorem _root_.ec51394_3108_1_590 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109096) ec51394_3108_1_139 ec51394_3108_1_450 ec51394_3108_1_31 ec51394_3108_1_321 :=
  ec51394_3108_1_483 ec51394_3108_1_31 ec51394_3108_1_29 ec51394_3108_1_321 ec51394_3108_1_575

omit h in
theorem _root_.ec51394_3108_1_591 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18130000) ec51394_3108_1_123 ec51394_3108_1_446 ec51394_3108_1_45 ec51394_3108_1_316 :=
  ec51394_3108_1_485 ec51394_3108_1_45 ec51394_3108_1_30 ec51394_3108_1_316 ec51394_3108_1_574

omit h in
theorem _root_.ec51394_3108_1_592 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec51394_3108_1_77 ec51394_3108_1_463 ec51394_3108_1_11 ec51394_3108_1_198 :=
  ec51394_3108_1_517 ec51394_3108_1_11 ec51394_3108_1_325 ec51394_3108_1_198 ec51394_3108_1_580

omit h in
theorem _root_.ec51394_3108_1_593 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec51394_3108_1_90 ec51394_3108_1_461 ec51394_3108_1_18 ec51394_3108_1_213 :=
  ec51394_3108_1_504 ec51394_3108_1_18 ec51394_3108_1_325 ec51394_3108_1_213 ec51394_3108_1_577

omit h in
theorem _root_.ec51394_3108_1_594 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109096) ec51394_3108_1_139 ec51394_3108_1_450 ec51394_3108_1_0 ec51394_3108_1_195 :=
  ec51394_3108_1_483 ec51394_3108_1_0 ec51394_3108_1_27 ec51394_3108_1_195 ec51394_3108_1_590

omit h in
theorem _root_.ec51394_3108_1_595 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18130000) ec51394_3108_1_123 ec51394_3108_1_446) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec51394_3108_1_56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec51394_3108_1_123 ec51394_3108_1_21) :=
  ec51394_3108_1_480 ec51394_3108_1_21 ec51394_3108_1_56 ec51394_3108_1_129 ec51394_3108_1_591

omit h in
theorem _root_.ec51394_3108_1_596 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18130000) ec51394_3108_1_123 ec51394_3108_1_446 ec51394_3108_1_21 ec51394_3108_1_129 :=
  ec51394_3108_1_485 ec51394_3108_1_21 ec51394_3108_1_56 ec51394_3108_1_129 ec51394_3108_1_591

omit h in
theorem _root_.ec51394_3108_1_598 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5204) ec51394_3108_1_81 ec51394_3108_1_541 ec51394_3108_1_24 ec51394_3108_1_199 :=
  ec51394_3108_1_551 ec51394_3108_1_24 ec51394_3108_1_425 ec51394_3108_1_199 ec51394_3108_1_585

omit h in
theorem _root_.ec51394_3108_1_600 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 109096) ec51394_3108_1_139 ec51394_3108_1_450) ec51394_3108_1_56 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec51394_3108_1_139 (nat_lit 1)) :=
  ec51394_3108_1_481 (nat_lit 1) ec51394_3108_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 109096)) ec51394_3108_1_594

omit h in
theorem _root_.ec51394_3108_1_601 :
    @LT.lt Real Real.instLT ec51394_3108_1_334 ec51394_3108_1_102 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec51394_3108_1_33 ec51394_3108_1_422 (Nat.add ec51394_3108_1_211 ec51394_3108_1_124) ec51394_3108_1_334 ec51394_3108_1_102 (Nat.mul (nat_lit 10) ec51394_3108_1_151) (Nat.mul (nat_lit 7) ec51394_3108_1_73) (ec51394_3108_1_452 ec51394_3108_1_325 ec51394_3108_1_151 (nat_lit 10) (ec51394_3108_1_445 ec51394_3108_1_22 ec51394_3108_1_325 ec51394_3108_1_191 ec51394_3108_1_449)) (ec51394_3108_1_454 ec51394_3108_1_56 ec51394_3108_1_73 (nat_lit 7) (ec51394_3108_1_447 (nat_lit 1) ec51394_3108_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec51394_3108_1_571)) (nat_lit 9) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec51394_3108_1_451 ec51394_3108_1_338 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec51394_3108_1_56) ec51394_3108_1_211 ec51394_3108_1_124 (ec51394_3108_1_454 ec51394_3108_1_325 ec51394_3108_1_150 (nat_lit 100) (ec51394_3108_1_447 ec51394_3108_1_22 ec51394_3108_1_325 ec51394_3108_1_191 ec51394_3108_1_449)) (ec51394_3108_1_452 ec51394_3108_1_56 ec51394_3108_1_83 (nat_lit 70) (ec51394_3108_1_445 (nat_lit 1) ec51394_3108_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec51394_3108_1_571)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)

omit h in
theorem _root_.ec51394_3108_1_602 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_3108_1_418 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 400000004) ec51394_3108_1_42 ec51394_3108_1_471 (Nat.add ec51394_3108_1_219 ec51394_3108_1_311) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_3108_1_418 (nat_lit 0) (ec51394_3108_1_53 ec51394_3108_1_2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec51394_3108_1_534) (ec51394_3108_1_530 ec51394_3108_1_2 ec51394_3108_1_418 ec51394_3108_1_177 ec51394_3108_1_532) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec51394_3108_1_534 ec51394_3108_1_219 ec51394_3108_1_311 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec51394_3108_1_534 ec51394_3108_1_120 Bool.true (nat_lit 99999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec51394_3108_1_534 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_3108_1_56 (nat_lit 0) ec51394_3108_1_89 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec51394_3108_1_534) (ec51394_3108_1_531 (nat_lit 1) ec51394_3108_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 400000004)) ec51394_3108_1_583) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec51394_3108_1_534 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100000000) ec51394_3108_1_56) ec51394_3108_1_418 ec51394_3108_1_144 ec51394_3108_1_158 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec51394_3108_1_534 ec51394_3108_1_56 ec51394_3108_1_75 (nat_lit 100000000) (ec51394_3108_1_530 (nat_lit 1) ec51394_3108_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 400000004)) ec51394_3108_1_583)) (ec51394_3108_1_531 ec51394_3108_1_2 ec51394_3108_1_418 ec51394_3108_1_177 ec51394_3108_1_532) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec51394_3108_1_418 ec51394_3108_1_56 Bool.false (nat_lit 100000000) (nat_lit 0) ec51394_3108_1_376)))

set_option maxRecDepth 4000000 in
theorem bins : Fintype.card p.Bin ≤ Real.exp (step p) := by
  exact p.card_bin_le.trans (by 
                                  exact (let cse_0 := @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p;
let cse_1 := Real.log cse_0;
let cse_2 := ec51394_3108_1_218 cse_0 ec51394_3108_1_43;
let cse_3 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_0;
let cse_4 := ec51394_3108_1_218 cse_1 ec51394_3108_1_48;
let cse_5 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_2;
let cse_6 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_3;
let cse_7 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_4;
let cse_8 := ec51394_3108_1_38 cse_6 ec51394_3108_1_199;
let cse_9 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) cse_6;
let cse_10 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) cse_6;
let cse_11 := OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec51394_3108_1_418 cse_3 h ec51394_3108_1_602;
let cse_12 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) cse_7;
let cse_13 := (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false cse_1 ec51394_3108_1_48 (@Eq.refl Bool Bool.true)).2;
let cse_14 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21103075220323733341684) (nat_lit 1) cse_4 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 21103075220323733341684));
let cse_15 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) cse_4 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44));
let cse_16 := ec51394_3108_1_92 ec51394_3108_1_425 cse_8;
let cse_17 := cse_13.2.1;
let cse_18 := ec51394_3108_1_153 cse_16;
let cse_19 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20048) ec51394_3108_1_15 cse_7 ec51394_3108_1_193;
let cse_20 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12503040) ec51394_3108_1_3 cse_7 ec51394_3108_1_203;
let cse_21 := ec51394_3108_1_147 cse_16;
let cse_22 := ec51394_3108_1_149 cse_16;
let cse_23 := ec51394_3108_1_157 cse_16;
let cse_24 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1205708) ec51394_3108_1_51 cse_7 ec51394_3108_1_318;
let cse_25 := ec51394_3108_1_140 cse_16;
let cse_26 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_22;
let cse_27 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_22;
let cse_28 := @HMul.hMul Real Real Real (@instHMul Real Real.instMul) cse_4 ec51394_3108_1_332;
let cse_29 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21103075220323733341684) ec51394_3108_1_14 ec51394_3108_1_56 cse_14;
let cse_30 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) cse_28;
let cse_31 := @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) cse_4 ec51394_3108_1_304;
let cse_32 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_28;
let cse_33 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1205708) ec51394_3108_1_80 ec51394_3108_1_29 cse_24;
let cse_34 := Real.exp cse_31;
let cse_35 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false cse_31;
let cse_36 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right cse_4 ec51394_3108_1_332 Bool.false (nat_lit 1) (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec51394_3108_1_304 Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10)));
let cse_37 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2560) cse_32;
let cse_38 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_34;
let cse_39 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14027320) ec51394_3108_1_86 cse_32 ec51394_3108_1_473;
let cse_40 := cse_13.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_3108_1_418 cse_3 ec51394_3108_1_602 h);
let cse_41 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20048) ec51394_3108_1_49 cse_6 cse_19;
let cse_42 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21103075220323733341684) ec51394_3108_1_32 cse_3 cse_29;
let cse_43 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 14027320) ec51394_3108_1_142 cse_39;
let cse_44 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 14027320) ec51394_3108_1_142 cse_39;
let cse_45 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14027320) ec51394_3108_1_142 cse_39;
let cse_46 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 14027320) ec51394_3108_1_142 cse_39;
let cse_47 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 14027320) ec51394_3108_1_142 cse_39;
let cse_48 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul cse_45;
let cse_49 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_45;
let cse_50 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_45;
let cse_51 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_45;
let cse_52 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_45;
let cse_53 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20048) ec51394_3108_1_88 cse_41;
let cse_54 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20048) ec51394_3108_1_88 cse_41;
let cse_55 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20048) ec51394_3108_1_88 cse_41;
let cse_56 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20048) ec51394_3108_1_88 cse_41;
let cse_57 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20048) ec51394_3108_1_88 cse_41;
let cse_58 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_54;
let cse_59 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_54;
let cse_60 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1205708) ec51394_3108_1_132 cse_6 cse_33;
let cse_61 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul cse_54;
let cse_62 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec51394_3108_1_20 cse_28 cse_15;
let cse_63 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1205708) ec51394_3108_1_194 ec51394_3108_1_325 cse_60;
let cse_64 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12503040) ec51394_3108_1_47 cse_32 cse_20;
let cse_65 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 44) ec51394_3108_1_34 cse_62;
let cse_66 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 44) ec51394_3108_1_34 cse_62;
let cse_67 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 44) ec51394_3108_1_34 cse_62;
let cse_68 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec51394_3108_1_34 cse_62;
let cse_69 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1205708) ec51394_3108_1_221 ec51394_3108_1_425 cse_63;
let cse_70 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12503040) ec51394_3108_1_76 ec51394_3108_1_28 cse_64;
let cse_71 := cse_23 ec51394_3108_1_37 ec51394_3108_1_425 cse_8 cse_21;
let cse_72 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12503040) ec51394_3108_1_135 cse_70;
let cse_73 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12503040) ec51394_3108_1_135 cse_70;
let cse_74 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1205708) ec51394_3108_1_273 ec51394_3108_1_30 cse_69;
let cse_75 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12503040) ec51394_3108_1_135 cse_70;
let cse_76 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12503040) ec51394_3108_1_135 cse_70;
let cse_77 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12503040) ec51394_3108_1_135 cse_70;
let cse_78 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul cse_73;
let cse_79 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_73;
let cse_80 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_73;
let cse_81 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_73;
let cse_82 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_73;
let cse_83 := cse_82 ec51394_3108_1_56 ec51394_3108_1_212;
let cse_84 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear cse_28 cse_4 Bool.false (nat_lit 1) (nat_lit 9) cse_36;
let cse_85 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1205708) ec51394_3108_1_295 ec51394_3108_1_25 cse_74;
let cse_86 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1205708) ec51394_3108_1_302 cse_85;
let cse_87 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1205708) ec51394_3108_1_302 cse_85;
let cse_88 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1205708) ec51394_3108_1_302 cse_85;
let cse_89 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21103075220323733341684) ec51394_3108_1_91 cse_38 cse_42;
let cse_90 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1205708) ec51394_3108_1_302 cse_85;
let cse_91 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1205708) ec51394_3108_1_302 cse_85;
let cse_92 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE cse_87;
let cse_93 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_87;
let cse_94 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul cse_87;
let cse_95 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev cse_87;
let cse_96 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_87;
let cse_97 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_87;
let cse_98 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_87;
let cse_99 := cse_93 ec51394_3108_1_325 ec51394_3108_1_387;
let cse_100 := cse_23 ec51394_3108_1_24 cse_6 ec51394_3108_1_199 cse_71;
let cse_101 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21103075220323733341684) ec51394_3108_1_148 cse_28 cse_89;
let cse_102 := cse_46 ec51394_3108_1_86 cse_32 ec51394_3108_1_473 cse_47;
let cse_103 := cse_57 ec51394_3108_1_49 cse_6 cse_19 cse_56;
let cse_104 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21103075220323733341684) ec51394_3108_1_200 cse_5 cse_101;
let cse_105 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 21103075220323733341684) ec51394_3108_1_242 cse_104;
let cse_106 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 21103075220323733341684) ec51394_3108_1_242 cse_104;
let cse_107 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21103075220323733341684) ec51394_3108_1_242 cse_104;
let cse_108 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 21103075220323733341684) ec51394_3108_1_242 cse_104;
let cse_109 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 21103075220323733341684) ec51394_3108_1_242 cse_104;
let cse_110 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul cse_107;
let cse_111 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev cse_107;
let cse_112 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_107;
let cse_113 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_107;
let cse_114 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_107;
let cse_115 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_107;
let cse_116 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 44) ec51394_3108_1_34 cse_62 ec51394_3108_1_20 cse_28 cse_15 cse_65;
let cse_117 := cse_46 ec51394_3108_1_35 ec51394_3108_1_325 ec51394_3108_1_342 cse_102;
let cse_118 := cse_57 ec51394_3108_1_15 cse_7 ec51394_3108_1_193 cse_103;
let cse_119 := cse_75 ec51394_3108_1_76 ec51394_3108_1_28 cse_64 cse_76;
let cse_120 := cse_46 ec51394_3108_1_4 ec51394_3108_1_110 ec51394_3108_1_209 cse_117;
let cse_121 := cse_90 ec51394_3108_1_295 ec51394_3108_1_25 cse_74 cse_91;
let cse_122 := cse_44 (nat_lit 1) ec51394_3108_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14027320)) cse_120;
let cse_123 := cse_75 ec51394_3108_1_47 cse_32 cse_20 cse_119;
let cse_124 := cse_90 ec51394_3108_1_273 ec51394_3108_1_30 cse_69 cse_121;
let cse_125 := cse_108 ec51394_3108_1_200 cse_5 cse_101 cse_105;
let cse_126 := cse_75 ec51394_3108_1_3 cse_7 ec51394_3108_1_203 cse_123;
let cse_127 := cse_72 (nat_lit 1) ec51394_3108_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12503040)) cse_126;
let cse_128 := cse_90 ec51394_3108_1_221 ec51394_3108_1_425 cse_63 cse_124;
let cse_129 := cse_106 ec51394_3108_1_148 cse_28 cse_89 cse_125;
let cse_130 := cse_108 ec51394_3108_1_148 cse_28 cse_89 cse_125;
let cse_131 := cse_88 ec51394_3108_1_194 ec51394_3108_1_325 cse_60 cse_128;
let cse_132 := cse_86 ec51394_3108_1_194 ec51394_3108_1_325 cse_60 cse_128;
let cse_133 := cse_90 ec51394_3108_1_194 ec51394_3108_1_325 cse_60 cse_128;
let cse_134 := cse_90 ec51394_3108_1_132 cse_6 cse_33 cse_133;
let cse_135 := cse_86 ec51394_3108_1_132 cse_6 cse_33 cse_133;
let cse_136 := cse_108 ec51394_3108_1_91 cse_38 cse_42 cse_130;
let cse_137 := cse_90 ec51394_3108_1_80 ec51394_3108_1_29 cse_24 cse_134;
let cse_138 := cse_90 ec51394_3108_1_51 cse_7 ec51394_3108_1_318 cse_137;
let cse_139 := cse_108 ec51394_3108_1_32 cse_3 cse_29 cse_136;
let cse_140 := cse_90 ec51394_3108_1_10 ec51394_3108_1_56 ec51394_3108_1_154 cse_138;
let cse_141 := cse_108 ec51394_3108_1_14 ec51394_3108_1_56 cse_14 cse_139;
@Classical.byContradiction (@LE.le Real (@Preorder.toLE Real Real.instPreorder) cse_2 cse_34) fun (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) cse_2 cse_34)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 1205708) ec51394_3108_1_302 cse_85 (Nat.add ec51394_3108_1_597 ec51394_3108_1_599) (cse_98 ec51394_3108_1_597 ec51394_3108_1_599 Bool.true Bool.false (cse_98 ec51394_3108_1_564 ec51394_3108_1_587 Bool.true Bool.false (cse_98 ec51394_3108_1_537 ec51394_3108_1_370 Bool.true Bool.true (cse_94 ec51394_3108_1_533 Bool.true (nat_lit 1082) (cse_96 ec51394_3108_1_117 ec51394_3108_1_338 ec51394_3108_1_344 ec51394_3108_1_405 (cse_97 ec51394_3108_1_56 ec51394_3108_1_333 (nat_lit 69) (cse_88 ec51394_3108_1_10 ec51394_3108_1_56 ec51394_3108_1_154 cse_138)) (cse_99 (nat_lit 100) cse_132) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (cse_94 ec51394_3108_1_349 Bool.true (nat_lit 74726) (cse_96 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_3108_1_56 (nat_lit 0) ec51394_3108_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM cse_87) (cse_86 ec51394_3108_1_10 ec51394_3108_1_56 ec51394_3108_1_154 cse_138) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (cse_98 ec51394_3108_1_535 ec51394_3108_1_584 Bool.false Bool.false (cse_94 ec51394_3108_1_513 Bool.false (nat_lit 1599) (cse_95 cse_9 cse_7 ec51394_3108_1_389 ec51394_3108_1_346 (cse_97 cse_6 ec51394_3108_1_371 (nat_lit 4) (cse_88 ec51394_3108_1_132 cse_6 cse_33 cse_133))
    (cse_86 ec51394_3108_1_51 cse_7 ec51394_3108_1_318 cse_137) cse_17)) (cse_98 ec51394_3108_1_549 ec51394_3108_1_567 Bool.false Bool.false (cse_94 ec51394_3108_1_544 Bool.false (nat_lit 4799) (cse_95 ec51394_3108_1_30 ec51394_3108_1_425 ec51394_3108_1_412 ec51394_3108_1_406 (cse_88 ec51394_3108_1_273 ec51394_3108_1_30 cse_69 cse_121) (cse_86 ec51394_3108_1_221 ec51394_3108_1_425 cse_63 cse_124) ec51394_3108_1_546)) (cse_94 ec51394_3108_1_566 Bool.false (nat_lit 4799) (cse_95 ec51394_3108_1_172 ec51394_3108_1_30 ec51394_3108_1_536 ec51394_3108_1_415 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM cse_87 ec51394_3108_1_62 ec51394_3108_1_26 ec51394_3108_1_427 ec51394_3108_1_329 (cse_97 ec51394_3108_1_25 ec51394_3108_1_424 (nat_lit 8) (cse_88 ec51394_3108_1_295 ec51394_3108_1_25 cse_74 cse_91)) (cse_88 (nat_lit 1) ec51394_3108_1_26 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1205708)) cse_140)) (cse_86 ec51394_3108_1_273 ec51394_3108_1_30 cse_69 cse_121) ec51394_3108_1_216))))) (cse_98 ec51394_3108_1_572 ec51394_3108_1_586 Bool.false Bool.false (cse_98 ec51394_3108_1_548 ec51394_3108_1_477 Bool.false Bool.false (cse_94 ec51394_3108_1_545 Bool.false (nat_lit 38399) (cse_95 ec51394_3108_1_325 ec51394_3108_1_25 ec51394_3108_1_390 ec51394_3108_1_421 cse_131 (cse_86 ec51394_3108_1_295 ec51394_3108_1_25 cse_74 cse_91) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))) (cse_94 ec51394_3108_1_470 Bool.false (nat_lit 4799) (cse_95 ec51394_3108_1_71 ec51394_3108_1_26 ec51394_3108_1_379 ec51394_3108_1_326
    (cse_97 ec51394_3108_1_29 ec51394_3108_1_359 (nat_lit 8) (cse_88 ec51394_3108_1_80 ec51394_3108_1_29 cse_24 cse_134)) (cse_86 (nat_lit 1) ec51394_3108_1_26 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1205708)) cse_140) ec51394_3108_1_114))) (cse_98 ec51394_3108_1_542 ec51394_3108_1_576 Bool.false Bool.false (cse_94 ec51394_3108_1_539 Bool.false (nat_lit 149) (cse_92 ec51394_3108_1_340 ec51394_3108_1_61 ec51394_3108_1_409 ec51394_3108_1_373 (cse_97 ec51394_3108_1_325 ec51394_3108_1_390 (nat_lit 594) cse_131) (cse_93 ec51394_3108_1_29 ec51394_3108_1_363 (nat_lit 256) (cse_86 ec51394_3108_1_80 ec51394_3108_1_29 cse_24 cse_134)) ec51394_3108_1_220)) (cse_98 ec51394_3108_1_543 ec51394_3108_1_565 Bool.false Bool.false (cse_94 ec51394_3108_1_538 Bool.false (nat_lit 4799) (cse_92 ec51394_3108_1_425 cse_6 ec51394_3108_1_408 ec51394_3108_1_377 (cse_88 ec51394_3108_1_221 ec51394_3108_1_425 cse_63 cse_124) cse_135 cse_11)) (cse_94 ec51394_3108_1_562 Bool.false (nat_lit 1599) (cse_92 cse_7 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_6 ec51394_3108_1_336) ec51394_3108_1_350 ec51394_3108_1_540 (cse_88 ec51394_3108_1_51 cse_7 ec51394_3108_1_318 cse_137) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP cse_87 cse_6 ec51394_3108_1_336 ec51394_3108_1_377 ec51394_3108_1_403 cse_135 (cse_99 (nat_lit 12) cse_132)) (ec51394_3108_1_41 (nat_lit 12) cse_4 cse_3 cse_40 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 21103075220323733341684) ec51394_3108_1_242 cse_104
    (Nat.add ec51394_3108_1_570 ec51394_3108_1_573) cse_4 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4096) cse_3) (ec51394_3108_1_262 (nat_lit 1)) (Nat.mul (nat_lit 4096) ec51394_3108_1_313) (cse_106 (nat_lit 1) cse_4 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 21103075220323733341684)) cse_141) (cse_114 cse_3 ec51394_3108_1_313 (nat_lit 4096) (cse_109 ec51394_3108_1_32 cse_3 cse_29 cse_136)) (nat_lit 380) (@Eq.refl Bool Bool.true) Bool.true (cse_112 ec51394_3108_1_570 ec51394_3108_1_573 Bool.true Bool.true (cse_112 ec51394_3108_1_468 ec51394_3108_1_547 Bool.true Bool.true (cse_110 ec51394_3108_1_456 Bool.true (nat_lit 4095) (cse_113 cse_38 cse_5 ec51394_3108_1_327 ec51394_3108_1_348 (cse_109 ec51394_3108_1_91 cse_38 cse_42 cse_130) (cse_106 ec51394_3108_1_200 cse_5 cse_101 cse_105) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false cse_34 cse_2 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe cse_2 cse_34 h) cse_35.1))) (cse_112 ec51394_3108_1_331 ec51394_3108_1_462 Bool.true Bool.false (cse_110 ec51394_3108_1_310 Bool.true (nat_lit 5275768805080931762175) (cse_113 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_3108_1_56 (nat_lit 0) ec51394_3108_1_297 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM cse_107) (cse_106 ec51394_3108_1_14 ec51394_3108_1_56 cse_14 cse_139) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (cse_110 ec51394_3108_1_453 Bool.false (nat_lit 4095) (cse_111 cse_28 cse_38 ec51394_3108_1_337 ec51394_3108_1_328
    (cse_109 ec51394_3108_1_148 cse_28 cse_89 cse_125) (cse_106 ec51394_3108_1_91 cse_38 cse_42 cse_130) cse_35.2)))) (cse_112 ec51394_3108_1_466 ec51394_3108_1_563 Bool.false Bool.true (cse_110 ec51394_3108_1_458 Bool.false (nat_lit 4095) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq cse_107 cse_5 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 381) cse_3) ec51394_3108_1_353 ec51394_3108_1_330 (cse_109 ec51394_3108_1_200 cse_5 cse_101 cse_105) (cse_115 cse_3 ec51394_3108_1_303 (nat_lit 381) (cse_106 ec51394_3108_1_32 cse_3 cse_29 cse_136)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false cse_0 ec51394_3108_1_43 (@Eq.refl Bool Bool.true)).2.2.1)) (cse_112 ec51394_3108_1_448 ec51394_3108_1_455 Bool.false Bool.true (cse_110 ec51394_3108_1_443 Bool.false (nat_lit 380) (cse_111 cse_4 cse_30 ec51394_3108_1_278 ec51394_3108_1_343 (cse_109 (nat_lit 1) cse_4 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 21103075220323733341684)) cse_141) (cse_115 cse_28 ec51394_3108_1_341 (nat_lit 10) cse_129) cse_84)) (cse_110 ec51394_3108_1_444 Bool.true (nat_lit 285) (cse_113 ec51394_3108_1_93 cse_28 ec51394_3108_1_314 ec51394_3108_1_341 (cse_114 ec51394_3108_1_56 ec51394_3108_1_300 (nat_lit 18446744073709551616) (cse_109 ec51394_3108_1_14 ec51394_3108_1_56 cse_14 cse_139)) cse_129 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe cse_28 ec51394_3108_1_93 (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le cse_28 ec51394_3108_1_93) cse_32 ec51394_3108_1_397
    (ec51394_3108_1_41 (nat_lit 64) cse_28 ec51394_3108_1_56 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 44) ec51394_3108_1_34 cse_62 (Nat.add ec51394_3108_1_128 ec51394_3108_1_315) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_28 (nat_lit 0) (ec51394_3108_1_65 ec51394_3108_1_20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP cse_68) (cse_66 ec51394_3108_1_20 cse_28 cse_15 cse_65) (nat_lit 9) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_68 ec51394_3108_1_128 ec51394_3108_1_315 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_68 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_4 (nat_lit 0) ec51394_3108_1_84 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM cse_68) (cse_67 (nat_lit 1) cse_4 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) cse_116) cse_40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev cse_68 cse_4 cse_30 ec51394_3108_1_82 ec51394_3108_1_182 (cse_66 (nat_lit 1) cse_4 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) cse_116) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_68 cse_28 ec51394_3108_1_141 (nat_lit 10) (cse_67 ec51394_3108_1_20 cse_28 cse_15 cse_65)) cse_84)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 14027320) ec51394_3108_1_142 cse_39 (Nat.add ec51394_3108_1_475 ec51394_3108_1_474) ec51394_3108_1_397 cse_32 (Nat.add ec51394_3108_1_223 ec51394_3108_1_289)
    (ec51394_3108_1_161 ec51394_3108_1_86) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP cse_45 ec51394_3108_1_110 ec51394_3108_1_339 ec51394_3108_1_223 ec51394_3108_1_289 (cse_44 ec51394_3108_1_4 ec51394_3108_1_110 ec51394_3108_1_209 cse_117) (cse_52 ec51394_3108_1_325 ec51394_3108_1_279 (nat_lit 64) (cse_44 ec51394_3108_1_35 ec51394_3108_1_325 ec51394_3108_1_342 cse_102))) (cse_43 ec51394_3108_1_86 cse_32 ec51394_3108_1_473 cse_47) (nat_lit 25599) (@Eq.refl Bool Bool.true) (cse_49 ec51394_3108_1_475 ec51394_3108_1_474 Bool.true Bool.true (cse_49 ec51394_3108_1_301 ec51394_3108_1_410 Bool.false Bool.true (cse_48 ec51394_3108_1_265 Bool.false (nat_lit 25599) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE cse_45 ec51394_3108_1_110 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_3108_1_225 (nat_lit 0) (cse_43 ec51394_3108_1_4 ec51394_3108_1_110 ec51394_3108_1_209 cse_117) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP cse_45) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec51394_3108_1_110 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))) (cse_48 ec51394_3108_1_392 Bool.true (nat_lit 163839) (cse_51 ec51394_3108_1_334 ec51394_3108_1_102 ec51394_3108_1_291 ec51394_3108_1_260 (cse_50 ec51394_3108_1_325 ec51394_3108_1_276 (nat_lit 10) (cse_43 ec51394_3108_1_35 ec51394_3108_1_325 ec51394_3108_1_342 cse_102)) (cse_52 ec51394_3108_1_56 ec51394_3108_1_187 (nat_lit 7) cse_122) ec51394_3108_1_601)))
    (cse_49 ec51394_3108_1_417 ec51394_3108_1_287 Bool.true Bool.true (cse_48 ec51394_3108_1_402 Bool.true (nat_lit 9) (cse_51 ec51394_3108_1_118 cse_37 ec51394_3108_1_248 ec51394_3108_1_309 (cse_50 ec51394_3108_1_56 ec51394_3108_1_190 (nat_lit 181723) (cse_43 (nat_lit 1) ec51394_3108_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14027320)) cse_120)) (cse_52 cse_32 ec51394_3108_1_294 (nat_lit 2560) (cse_44 ec51394_3108_1_86 cse_32 ec51394_3108_1_473 cse_47)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12503040) ec51394_3108_1_135 cse_70 (Nat.add ec51394_3108_1_399 ec51394_3108_1_560) ec51394_3108_1_118 cse_37 (Nat.mul (nat_lit 181723) ec51394_3108_1_212) (Nat.mul (nat_lit 2560) ec51394_3108_1_282) (cse_83 (nat_lit 181723) cse_127) (cse_80 cse_32 ec51394_3108_1_282 (nat_lit 2560) (cse_77 ec51394_3108_1_47 cse_32 cse_20 cse_119)) (nat_lit 15) (@Eq.refl Bool Bool.true) (cse_81 ec51394_3108_1_399 ec51394_3108_1_560 Bool.true Bool.true (cse_78 ec51394_3108_1_372 Bool.true (nat_lit 2559) (cse_79 ec51394_3108_1_100 cse_12 ec51394_3108_1_245 ec51394_3108_1_283 (cse_80 ec51394_3108_1_56 ec51394_3108_1_186 (nat_lit 1173) (cse_77 (nat_lit 1) ec51394_3108_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12503040)) cse_126)) (cse_82 cse_7 ec51394_3108_1_234 (nat_lit 16) (cse_72 ec51394_3108_1_3 cse_7 ec51394_3108_1_203 cse_123)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 20048) ec51394_3108_1_88 cse_41
    (Nat.add ec51394_3108_1_383 ec51394_3108_1_384) ec51394_3108_1_100 cse_12 (Nat.mul (nat_lit 1173) ec51394_3108_1_155) (Nat.mul (nat_lit 16) ec51394_3108_1_192) (cse_58 ec51394_3108_1_56 ec51394_3108_1_155 (nat_lit 1173) (cse_53 (nat_lit 1) ec51394_3108_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20048)) cse_118)) (cse_59 cse_7 ec51394_3108_1_192 (nat_lit 16) (cse_55 ec51394_3108_1_15 cse_7 ec51394_3108_1_193 cse_103)) (nat_lit 3) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_54 ec51394_3108_1_383 ec51394_3108_1_384 Bool.true Bool.false (cse_61 ec51394_3108_1_364 Bool.true (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_54 ec51394_3108_1_100 cse_10 ec51394_3108_1_214 ec51394_3108_1_267 (cse_59 ec51394_3108_1_56 ec51394_3108_1_146 (nat_lit 1173) (cse_55 (nat_lit 1) ec51394_3108_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20048)) cse_118)) (cse_58 cse_6 ec51394_3108_1_247 (nat_lit 64) (cse_53 ec51394_3108_1_49 cse_6 cse_19 cse_56)) (ec51394_3108_1_143 cse_16 ec51394_3108_1_493 ec51394_3108_1_100 cse_10 ec51394_3108_1_179 ec51394_3108_1_236 (cse_27 ec51394_3108_1_56 ec51394_3108_1_119 (nat_lit 1173) (cse_25 (nat_lit 1) ec51394_3108_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5204)) cse_100)) (cse_26 cse_6 ec51394_3108_1_169 (nat_lit 64) (cse_18 ec51394_3108_1_24 cse_6 ec51394_3108_1_199 cse_71)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_22 ec51394_3108_1_360 ec51394_3108_1_369 Bool.true Bool.false
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_22 ec51394_3108_1_100 ec51394_3108_1_436 ec51394_3108_1_189 ec51394_3108_1_271 (cse_26 ec51394_3108_1_56 ec51394_3108_1_145 (nat_lit 1173) (cse_18 (nat_lit 1) ec51394_3108_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5204)) cse_100)) (cse_27 ec51394_3108_1_425 ec51394_3108_1_227 (nat_lit 64) (cse_25 ec51394_3108_1_37 ec51394_3108_1_425 cse_8 cse_21)) (ec51394_3108_1_143 ec51394_3108_1_541 ec51394_3108_1_493 ec51394_3108_1_100 ec51394_3108_1_436 ec51394_3108_1_179 ec51394_3108_1_236 (ec51394_3108_1_558 ec51394_3108_1_56 ec51394_3108_1_119 (nat_lit 1173) (ec51394_3108_1_555 (nat_lit 1) ec51394_3108_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5204)) ec51394_3108_1_598)) (ec51394_3108_1_556 ec51394_3108_1_425 ec51394_3108_1_169 (nat_lit 64) (ec51394_3108_1_552 ec51394_3108_1_24 ec51394_3108_1_425 ec51394_3108_1_199 ec51394_3108_1_585)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec51394_3108_1_553 ec51394_3108_1_360 ec51394_3108_1_369 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec51394_3108_1_553 ec51394_3108_1_100 ec51394_3108_1_54 ec51394_3108_1_189 ec51394_3108_1_271 (ec51394_3108_1_556 ec51394_3108_1_56 ec51394_3108_1_145 (nat_lit 1173) (ec51394_3108_1_552 (nat_lit 1) ec51394_3108_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5204)) ec51394_3108_1_598)) (ec51394_3108_1_558 ec51394_3108_1_30 ec51394_3108_1_227
    (nat_lit 64) (ec51394_3108_1_555 ec51394_3108_1_37 ec51394_3108_1_30 ec51394_3108_1_476 ec51394_3108_1_554)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 18130000) ec51394_3108_1_123 ec51394_3108_1_446 (Nat.add ec51394_3108_1_426 ec51394_3108_1_559) ec51394_3108_1_100 ec51394_3108_1_54 (Nat.mul (nat_lit 1173) ec51394_3108_1_253) (Nat.mul (nat_lit 64) ec51394_3108_1_275) (ec51394_3108_1_492 ec51394_3108_1_56 ec51394_3108_1_253 (nat_lit 1173) (ec51394_3108_1_487 ec51394_3108_1_21 ec51394_3108_1_56 ec51394_3108_1_129 ec51394_3108_1_591)) (ec51394_3108_1_496 ec51394_3108_1_30 ec51394_3108_1_275 (nat_lit 64) (ec51394_3108_1_480 ec51394_3108_1_45 ec51394_3108_1_30 ec51394_3108_1_316 ec51394_3108_1_574)) (nat_lit 2499) (@Eq.refl Bool Bool.true) (ec51394_3108_1_494 ec51394_3108_1_426 ec51394_3108_1_559 Bool.true Bool.true (ec51394_3108_1_490 ec51394_3108_1_414 Bool.true (nat_lit 12799) (ec51394_3108_1_491 ec51394_3108_1_117 ec51394_3108_1_69 ec51394_3108_1_286 ec51394_3108_1_306 (ec51394_3108_1_557 (nat_lit 69) ec51394_3108_1_595) (ec51394_3108_1_492 ec51394_3108_1_25 ec51394_3108_1_299 (nat_lit 100) (ec51394_3108_1_487 ec51394_3108_1_78 ec51394_3108_1_25 ec51394_3108_1_393 ec51394_3108_1_482)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1076) ec51394_3108_1_77 ec51394_3108_1_463 (Nat.add ec51394_3108_1_355 ec51394_3108_1_365) ec51394_3108_1_117 ec51394_3108_1_69 (Nat.mul (nat_lit 69) ec51394_3108_1_131) (Nat.mul (nat_lit 100) ec51394_3108_1_244)
    (ec51394_3108_1_527 ec51394_3108_1_56 ec51394_3108_1_131 (nat_lit 69) (ec51394_3108_1_506 (nat_lit 1) ec51394_3108_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec51394_3108_1_592)) (ec51394_3108_1_528 ec51394_3108_1_25 ec51394_3108_1_244 (nat_lit 100) (ec51394_3108_1_502 ec51394_3108_1_40 ec51394_3108_1_25 ec51394_3108_1_423 ec51394_3108_1_507)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec51394_3108_1_509 ec51394_3108_1_355 ec51394_3108_1_365 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec51394_3108_1_509 ec51394_3108_1_117 ec51394_3108_1_338 ec51394_3108_1_207 ec51394_3108_1_257 (ec51394_3108_1_528 ec51394_3108_1_56 ec51394_3108_1_152 (nat_lit 69) (ec51394_3108_1_502 (nat_lit 1) ec51394_3108_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec51394_3108_1_592)) (ec51394_3108_1_527 ec51394_3108_1_325 ec51394_3108_1_170 (nat_lit 100) (ec51394_3108_1_506 ec51394_3108_1_11 ec51394_3108_1_325 ec51394_3108_1_198 ec51394_3108_1_580)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec51394_3108_1_509 ec51394_3108_1_347 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec51394_3108_1_509 ec51394_3108_1_325 ec51394_3108_1_25 ec51394_3108_1_201 ec51394_3108_1_222 (ec51394_3108_1_502 ec51394_3108_1_11 ec51394_3108_1_325 ec51394_3108_1_198 ec51394_3108_1_580)
    (ec51394_3108_1_506 ec51394_3108_1_40 ec51394_3108_1_25 ec51394_3108_1_423 ec51394_3108_1_507) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))))) (ec51394_3108_1_494 ec51394_3108_1_401 ec51394_3108_1_469 Bool.true Bool.false (ec51394_3108_1_490 ec51394_3108_1_375 Bool.true (nat_lit 99) (ec51394_3108_1_491 ec51394_3108_1_115 ec51394_3108_1_68 ec51394_3108_1_285 ec51394_3108_1_251 (ec51394_3108_1_557 (nat_lit 20493) ec51394_3108_1_595) (ec51394_3108_1_492 ec51394_3108_1_26 ec51394_3108_1_168 (nat_lit 1600) (ec51394_3108_1_487 (nat_lit 1) ec51394_3108_1_26 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18130000)) ec51394_3108_1_596)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1116576) ec51394_3108_1_87 ec51394_3108_1_391 (Nat.add ec51394_3108_1_400 ec51394_3108_1_368) ec51394_3108_1_115 ec51394_3108_1_68 (Nat.mul (nat_lit 20493) ec51394_3108_1_174) (Nat.mul (nat_lit 1600) ec51394_3108_1_127) (ec51394_3108_1_442 ec51394_3108_1_56 ec51394_3108_1_174 (nat_lit 20493) (ec51394_3108_1_433 ec51394_3108_1_1 ec51394_3108_1_56 ec51394_3108_1_133 ec51394_3108_1_569)) (ec51394_3108_1_440 ec51394_3108_1_26 ec51394_3108_1_127 (nat_lit 1600) (ec51394_3108_1_430 (nat_lit 1) ec51394_3108_1_26 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1116576)) ec51394_3108_1_582)) (nat_lit 7) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec51394_3108_1_428 ec51394_3108_1_400 ec51394_3108_1_368 Bool.true Bool.false
    (ec51394_3108_1_439 ec51394_3108_1_378 Bool.true (nat_lit 7) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec51394_3108_1_428 ec51394_3108_1_115 ec51394_3108_1_63 ec51394_3108_1_255 ec51394_3108_1_280 (ec51394_3108_1_440 ec51394_3108_1_56 ec51394_3108_1_171 (nat_lit 20493) (ec51394_3108_1_430 ec51394_3108_1_1 ec51394_3108_1_56 ec51394_3108_1_133 ec51394_3108_1_569)) (ec51394_3108_1_442 ec51394_3108_1_29 ec51394_3108_1_250 (nat_lit 12800) (ec51394_3108_1_433 ec51394_3108_1_39 ec51394_3108_1_29 ec51394_3108_1_317 ec51394_3108_1_434)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 503944) ec51394_3108_1_74 ec51394_3108_1_464 (Nat.add ec51394_3108_1_381 ec51394_3108_1_396) ec51394_3108_1_115 ec51394_3108_1_63 (Nat.mul (nat_lit 20493) ec51394_3108_1_125) (Nat.mul (nat_lit 12800) ec51394_3108_1_210) (ec51394_3108_1_529 ec51394_3108_1_56 ec51394_3108_1_125 (nat_lit 20493) (ec51394_3108_1_511 (nat_lit 1) ec51394_3108_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec51394_3108_1_589)) (ec51394_3108_1_521 ec51394_3108_1_29 ec51394_3108_1_210 (nat_lit 12800) (ec51394_3108_1_515 ec51394_3108_1_17 ec51394_3108_1_29 ec51394_3108_1_204 ec51394_3108_1_579)) (nat_lit 1) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec51394_3108_1_510 ec51394_3108_1_381 ec51394_3108_1_396 Bool.true Bool.false (ec51394_3108_1_520 ec51394_3108_1_362 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec51394_3108_1_510 ec51394_3108_1_117 ec51394_3108_1_338 ec51394_3108_1_202 ec51394_3108_1_272
    (ec51394_3108_1_521 ec51394_3108_1_56 ec51394_3108_1_126 (nat_lit 69) (ec51394_3108_1_515 (nat_lit 1) ec51394_3108_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec51394_3108_1_589)) (ec51394_3108_1_529 ec51394_3108_1_325 ec51394_3108_1_259 (nat_lit 100) (ec51394_3108_1_511 ec51394_3108_1_44 ec51394_3108_1_325 ec51394_3108_1_319 ec51394_3108_1_519)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec51394_3108_1_520 ec51394_3108_1_374 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec51394_3108_1_510 ec51394_3108_1_340 ec51394_3108_1_61 ec51394_3108_1_281 ec51394_3108_1_232 (ec51394_3108_1_521 ec51394_3108_1_325 ec51394_3108_1_230 (nat_lit 594) (ec51394_3108_1_515 ec51394_3108_1_44 ec51394_3108_1_325 ec51394_3108_1_319 ec51394_3108_1_519)) (ec51394_3108_1_529 ec51394_3108_1_29 ec51394_3108_1_197 (nat_lit 256) (ec51394_3108_1_511 ec51394_3108_1_17 ec51394_3108_1_29 ec51394_3108_1_204 ec51394_3108_1_579)) ec51394_3108_1_220)))))) (ec51394_3108_1_439 ec51394_3108_1_357 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec51394_3108_1_428 ec51394_3108_1_71 ec51394_3108_1_26 ec51394_3108_1_284 ec51394_3108_1_136 (ec51394_3108_1_440 ec51394_3108_1_29 ec51394_3108_1_226 (nat_lit 8) (ec51394_3108_1_430 ec51394_3108_1_39 ec51394_3108_1_29 ec51394_3108_1_317 ec51394_3108_1_434)) (ec51394_3108_1_433 (nat_lit 1) ec51394_3108_1_26 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil
    (nat_lit 1116576)) ec51394_3108_1_582) ec51394_3108_1_114)))))) (ec51394_3108_1_490 ec51394_3108_1_457 Bool.false (nat_lit 159999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec51394_3108_1_484 ec51394_3108_1_172 ec51394_3108_1_30 ec51394_3108_1_388 ec51394_3108_1_270 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec51394_3108_1_484 ec51394_3108_1_62 ec51394_3108_1_26 ec51394_3108_1_308 ec51394_3108_1_206 (ec51394_3108_1_496 ec51394_3108_1_25 ec51394_3108_1_290 (nat_lit 8) (ec51394_3108_1_480 ec51394_3108_1_78 ec51394_3108_1_25 ec51394_3108_1_393 ec51394_3108_1_482)) (ec51394_3108_1_480 (nat_lit 1) ec51394_3108_1_26 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18130000)) ec51394_3108_1_596)) (ec51394_3108_1_487 ec51394_3108_1_45 ec51394_3108_1_30 ec51394_3108_1_316 ec51394_3108_1_574) ec51394_3108_1_216)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec51394_3108_1_553 ec51394_3108_1_351 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec51394_3108_1_553 ec51394_3108_1_30 ec51394_3108_1_425 ec51394_3108_1_228 ec51394_3108_1_208 (ec51394_3108_1_552 ec51394_3108_1_37 ec51394_3108_1_30 ec51394_3108_1_476 ec51394_3108_1_554) (ec51394_3108_1_555 ec51394_3108_1_24 ec51394_3108_1_425 ec51394_3108_1_199 ec51394_3108_1_585) ec51394_3108_1_546))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul cse_22 ec51394_3108_1_351 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE cse_22 ec51394_3108_1_425 cse_6 ec51394_3108_1_228 ec51394_3108_1_208
    (cse_18 ec51394_3108_1_37 ec51394_3108_1_425 cse_8 cse_21) (cse_25 ec51394_3108_1_24 cse_6 ec51394_3108_1_199 cse_71) cse_11)))))) (cse_61 ec51394_3108_1_358 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev cse_54 cse_9 cse_7 ec51394_3108_1_264 ec51394_3108_1_185 (cse_59 cse_6 ec51394_3108_1_238 (nat_lit 4) (cse_55 ec51394_3108_1_49 cse_6 cse_19 cse_56)) (cse_53 ec51394_3108_1_15 cse_7 ec51394_3108_1_193 cse_103) cse_17)))))) (cse_81 ec51394_3108_1_419 ec51394_3108_1_467 Bool.true Bool.false (cse_78 ec51394_3108_1_404 Bool.true (nat_lit 15) (cse_79 ec51394_3108_1_130 ec51394_3108_1_64 ec51394_3108_1_237 ec51394_3108_1_307 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM cse_73 ec51394_3108_1_107 ec51394_3108_1_237 (cse_83 (nat_lit 5957) cse_127)) (cse_82 ec51394_3108_1_28 ec51394_3108_1_293 (nat_lit 2560) (cse_72 ec51394_3108_1_76 ec51394_3108_1_28 cse_64 cse_76)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 44308) ec51394_3108_1_85 ec51394_3108_1_394 (Nat.add ec51394_3108_1_356 ec51394_3108_1_366) ec51394_3108_1_130 ec51394_3108_1_64 (Nat.mul (nat_lit 5957) ec51394_3108_1_156) (Nat.mul (nat_lit 2560) ec51394_3108_1_224) (ec51394_3108_1_441 ec51394_3108_1_56 ec51394_3108_1_156 (nat_lit 5957) (ec51394_3108_1_435 (nat_lit 1) ec51394_3108_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44308)) ec51394_3108_1_581)) (ec51394_3108_1_441 ec51394_3108_1_28 ec51394_3108_1_224 (nat_lit 2560) (ec51394_3108_1_435 ec51394_3108_1_36 ec51394_3108_1_28 ec51394_3108_1_322 ec51394_3108_1_438))
    (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec51394_3108_1_431 ec51394_3108_1_356 ec51394_3108_1_366 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec51394_3108_1_431 ec51394_3108_1_60 ec51394_3108_1_107 ec51394_3108_1_239 ec51394_3108_1_183 (ec51394_3108_1_441 ec51394_3108_1_27 ec51394_3108_1_184 (nat_lit 2560) (ec51394_3108_1_435 ec51394_3108_1_8 ec51394_3108_1_27 ec51394_3108_1_180 ec51394_3108_1_568)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec51394_3108_1_431 ec51394_3108_1_56 ec51394_3108_1_138 (nat_lit 5957) (ec51394_3108_1_429 (nat_lit 1) ec51394_3108_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44308)) ec51394_3108_1_581)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 109096) ec51394_3108_1_139 ec51394_3108_1_450 (Nat.add ec51394_3108_1_416 ec51394_3108_1_561) ec51394_3108_1_60 ec51394_3108_1_107 (Nat.mul (nat_lit 2560) ec51394_3108_1_243) (Nat.mul (nat_lit 5957) ec51394_3108_1_176) (ec51394_3108_1_488 ec51394_3108_1_27 ec51394_3108_1_243 (nat_lit 2560) (ec51394_3108_1_481 ec51394_3108_1_0 ec51394_3108_1_27 ec51394_3108_1_195 ec51394_3108_1_590)) (ec51394_3108_1_497 ec51394_3108_1_56 ec51394_3108_1_176 (nat_lit 5957) (ec51394_3108_1_478 (nat_lit 1) ec51394_3108_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 109096)) ec51394_3108_1_594)) (nat_lit 1) (@Eq.refl Bool Bool.true) (ec51394_3108_1_495 ec51394_3108_1_416 ec51394_3108_1_561 Bool.true Bool.true
    (ec51394_3108_1_498 ec51394_3108_1_407 Bool.true (nat_lit 511) (ec51394_3108_1_489 ec51394_3108_1_55 ec51394_3108_1_102 ec51394_3108_1_305 ec51394_3108_1_252 (ec51394_3108_1_497 ec51394_3108_1_25 ec51394_3108_1_288 (nat_lit 10) (ec51394_3108_1_478 ec51394_3108_1_72 ec51394_3108_1_25 ec51394_3108_1_395 ec51394_3108_1_479)) (ec51394_3108_1_550 (nat_lit 7) ec51394_3108_1_600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 108) ec51394_3108_1_90 ec51394_3108_1_461 (Nat.add ec51394_3108_1_352 ec51394_3108_1_367) ec51394_3108_1_55 ec51394_3108_1_102 (Nat.mul (nat_lit 10) ec51394_3108_1_261) (Nat.mul (nat_lit 7) ec51394_3108_1_121) (ec51394_3108_1_526 ec51394_3108_1_25 ec51394_3108_1_261 (nat_lit 10) (ec51394_3108_1_514 ec51394_3108_1_52 ec51394_3108_1_25 ec51394_3108_1_420 ec51394_3108_1_503)) (ec51394_3108_1_523 ec51394_3108_1_56 ec51394_3108_1_121 (nat_lit 7) (ec51394_3108_1_499 (nat_lit 1) ec51394_3108_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108)) ec51394_3108_1_593)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec51394_3108_1_512 ec51394_3108_1_352 ec51394_3108_1_367 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec51394_3108_1_512 ec51394_3108_1_334 ec51394_3108_1_102 ec51394_3108_1_240 ec51394_3108_1_188 (ec51394_3108_1_523 ec51394_3108_1_325 ec51394_3108_1_175 (nat_lit 10) (ec51394_3108_1_499 ec51394_3108_1_18 ec51394_3108_1_325 ec51394_3108_1_213 ec51394_3108_1_577))
    (ec51394_3108_1_526 ec51394_3108_1_56 ec51394_3108_1_137 (nat_lit 7) (ec51394_3108_1_514 (nat_lit 1) ec51394_3108_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108)) ec51394_3108_1_593)) ec51394_3108_1_601) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec51394_3108_1_512 ec51394_3108_1_345 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq ec51394_3108_1_512 ec51394_3108_1_25 ec51394_3108_1_325 ec51394_3108_1_241 ec51394_3108_1_196 (ec51394_3108_1_499 ec51394_3108_1_52 ec51394_3108_1_25 ec51394_3108_1_420 ec51394_3108_1_503) (ec51394_3108_1_514 ec51394_3108_1_18 ec51394_3108_1_325 ec51394_3108_1_213 ec51394_3108_1_577) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))))) (ec51394_3108_1_495 ec51394_3108_1_411 ec51394_3108_1_472 Bool.true Bool.false (ec51394_3108_1_498 ec51394_3108_1_385 Bool.true (nat_lit 9) (ec51394_3108_1_489 ec51394_3108_1_66 ec51394_3108_1_96 ec51394_3108_1_298 ec51394_3108_1_231 (ec51394_3108_1_497 ec51394_3108_1_29 ec51394_3108_1_268 (nat_lit 512) (ec51394_3108_1_478 ec51394_3108_1_31 ec51394_3108_1_29 ec51394_3108_1_321 ec51394_3108_1_575)) (ec51394_3108_1_550 (nat_lit 833) ec51394_3108_1_600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 50700) ec51394_3108_1_79 ec51394_3108_1_460 (Nat.add ec51394_3108_1_382 ec51394_3108_1_398) ec51394_3108_1_66 ec51394_3108_1_96 (Nat.mul (nat_lit 512) ec51394_3108_1_167) (Nat.mul (nat_lit 833) ec51394_3108_1_134) (ec51394_3108_1_524 ec51394_3108_1_29 ec51394_3108_1_167
    (nat_lit 512) (ec51394_3108_1_500 ec51394_3108_1_6 ec51394_3108_1_29 ec51394_3108_1_178 ec51394_3108_1_578)) (ec51394_3108_1_525 ec51394_3108_1_56 ec51394_3108_1_134 (nat_lit 833) (ec51394_3108_1_501 (nat_lit 1) ec51394_3108_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 50700)) ec51394_3108_1_588)) (nat_lit 4) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec51394_3108_1_516 ec51394_3108_1_382 ec51394_3108_1_398 Bool.true Bool.false (ec51394_3108_1_522 ec51394_3108_1_361 Bool.true (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec51394_3108_1_516 ec51394_3108_1_334 ec51394_3108_1_102 ec51394_3108_1_269 ec51394_3108_1_173 (ec51394_3108_1_525 ec51394_3108_1_325 ec51394_3108_1_229 (nat_lit 10) (ec51394_3108_1_501 ec51394_3108_1_50 ec51394_3108_1_325 ec51394_3108_1_320 ec51394_3108_1_508)) (ec51394_3108_1_524 ec51394_3108_1_56 ec51394_3108_1_122 (nat_lit 7) (ec51394_3108_1_500 (nat_lit 1) ec51394_3108_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 50700)) ec51394_3108_1_588)) ec51394_3108_1_601)) (ec51394_3108_1_522 ec51394_3108_1_380 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec51394_3108_1_516 ec51394_3108_1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec51394_3108_1_325) ec51394_3108_1_256 ec51394_3108_1_277 (ec51394_3108_1_525 ec51394_3108_1_29 ec51394_3108_1_205 (nat_lit 256) (ec51394_3108_1_501 ec51394_3108_1_6 ec51394_3108_1_29 ec51394_3108_1_178 ec51394_3108_1_578))
    (ec51394_3108_1_524 ec51394_3108_1_325 ec51394_3108_1_249 (nat_lit 595) (ec51394_3108_1_500 ec51394_3108_1_50 ec51394_3108_1_325 ec51394_3108_1_320 ec51394_3108_1_508)) ec51394_3108_1_217.2)))))) (ec51394_3108_1_498 ec51394_3108_1_465 Bool.false (nat_lit 5119) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq ec51394_3108_1_486 ec51394_3108_1_27 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec51394_3108_1_57 ec51394_3108_1_29) ec51394_3108_1_233 ec51394_3108_1_413 (ec51394_3108_1_478 ec51394_3108_1_0 ec51394_3108_1_27 ec51394_3108_1_195 ec51394_3108_1_590) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP ec51394_3108_1_486 ec51394_3108_1_57 ec51394_3108_1_29 ec51394_3108_1_312 ec51394_3108_1_274 (ec51394_3108_1_488 ec51394_3108_1_25 ec51394_3108_1_296 (nat_lit 1) (ec51394_3108_1_481 ec51394_3108_1_72 ec51394_3108_1_25 ec51394_3108_1_395 ec51394_3108_1_479)) (ec51394_3108_1_481 ec51394_3108_1_31 ec51394_3108_1_29 ec51394_3108_1_321 ec51394_3108_1_575)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec51394_3108_1_431 ec51394_3108_1_354 Bool.false (nat_lit 2559) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec51394_3108_1_431 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec51394_3108_1_27) ec51394_3108_1_28 ec51394_3108_1_181 ec51394_3108_1_246 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM ec51394_3108_1_431 ec51394_3108_1_27 ec51394_3108_1_181
    (ec51394_3108_1_429 ec51394_3108_1_8 ec51394_3108_1_27 ec51394_3108_1_180 ec51394_3108_1_568)) (ec51394_3108_1_429 ec51394_3108_1_36 ec51394_3108_1_28 ec51394_3108_1_322 ec51394_3108_1_438) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv Bool.false (nat_lit 10)))))))) (cse_78 ec51394_3108_1_459 Bool.false (nat_lit 40959) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev cse_73 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_7 ec51394_3108_1_28) cse_32 ec51394_3108_1_386 ec51394_3108_1_266 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM cse_73 cse_7 ec51394_3108_1_28 ec51394_3108_1_254 ec51394_3108_1_292 (cse_77 ec51394_3108_1_3 cse_7 ec51394_3108_1_203 cse_123) (cse_77 ec51394_3108_1_76 ec51394_3108_1_28 cse_64 cse_76)) (cse_72 ec51394_3108_1_47 cse_32 cse_20 cse_119) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false cse_28 cse_4 Bool.false (nat_lit 1) (nat_lit 10) cse_36 (@Eq.refl Bool Bool.true)).1 cse_40)))))))) (cse_48 ec51394_3108_1_235 Bool.true (nat_lit 670349) (cse_51 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_3108_1_56 (nat_lit 0) ec51394_3108_1_187 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM cse_45) cse_122 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))))))))))))))))))) (@Eq.refl Bool Bool.true)))

end Room

variable (p)

theorem fee_nonneg (n : ℕ) : 0 ≤ fee p n := by
  have := p.B_pos
  unfold fee
  positivity

theorem _root_.ec51394_3539_1_33 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.true Bool.false Bool.false (nat_lit 0)

theorem _root_.ec51394_3539_1_50 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec51394_3539_1_30) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec51394_3539_1_30 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec51394_3539_1_30 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec51394_3539_1_30 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec51394_3539_1_30

theorem _root_.ec51394_3539_1_51 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec51394_3539_1_30), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec51394_3539_1_30 s ec51394_3539_1_30 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec51394_3539_1_30

theorem _root_.ec51394_3539_1_53 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec51394_3539_1_30) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec51394_3539_1_30 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec51394_3539_1_30 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec51394_3539_1_30

theorem _root_.ec51394_3539_1_54 :
    ∀ (y : Real) (s : Bool) (n d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale ec51394_3539_1_38 (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) s n d → OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec51394_3539_1_38 y) y s n d :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec51394_3539_1_38

theorem _root_.ec51394_3539_1_59 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec51394_3539_1_30) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec51394_3539_1_30 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec51394_3539_1_30 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec51394_3539_1_30 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec51394_3539_1_30 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12) ec51394_3539_1_30

theorem _root_.ec51394_3539_1_63 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec51394_3539_1_30) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec51394_3539_1_30 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec51394_3539_1_30 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec51394_3539_1_30 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec51394_3539_1_30 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec51394_3539_1_30

theorem _root_.ec51394_3539_1_66 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec51394_3539_1_30) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec51394_3539_1_30 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec51394_3539_1_30 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec51394_3539_1_30 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec51394_3539_1_30

theorem _root_.ec51394_3539_1_73 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 625) (nat_lit 4) (nat_lit 5) (@Eq.refl Bool Bool.true)

theorem _root_.ec51394_3539_1_115 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)

theorem _root_.ec51394_3539_1_117 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)).1

theorem _root_.ec51394_3539_1_195 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec51394_3539_1_149 ec51394_3539_1_35) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec51394_3539_1_35) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec51394_3539_1_35) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec51394_3539_1_149 ec51394_3539_1_35 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

theorem _root_.ec51394_3539_1_206 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec51394_3539_1_156) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec51394_3539_1_38)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec51394_3539_1_156 ec51394_3539_1_38 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo

theorem _root_.ec51394_3539_1_240 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec51394_3539_1_30 ec51394_3539_1_218 ec51394_3539_1_30 ec51394_3539_1_218 :=
  ec51394_3539_1_51 ec51394_3539_1_218

theorem _root_.ec51394_3539_1_241 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec51394_3539_1_30 ec51394_3539_1_218 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec51394_3539_1_30 ec51394_3539_1_218) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec51394_3539_1_30 d) :=
  ec51394_3539_1_50 ec51394_3539_1_218

theorem _root_.ec51394_3539_1_243 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec51394_3539_1_30 ec51394_3539_1_218 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec51394_3539_1_30 ec51394_3539_1_218) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec51394_3539_1_30 d) :=
  ec51394_3539_1_66 ec51394_3539_1_218

theorem _root_.ec51394_3539_1_298 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec51394_3539_1_26 ec51394_3539_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec51394_3539_1_26 ec51394_3539_1_276) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec51394_3539_1_26 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40004) ec51394_3539_1_26 ec51394_3539_1_276

theorem _root_.ec51394_3539_1_304 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec51394_3539_1_26 ec51394_3539_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec51394_3539_1_26 ec51394_3539_1_276) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec51394_3539_1_26 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40004) ec51394_3539_1_26 ec51394_3539_1_276

theorem _root_.ec51394_3539_1_309 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec51394_3539_1_26 ec51394_3539_1_276 ec51394_3539_1_26 ec51394_3539_1_276 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40004) ec51394_3539_1_26 ec51394_3539_1_276

theorem _root_.ec51394_3539_1_342 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec51394_3539_1_222) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec51394_3539_1_222 Bool.false (nat_lit 10000) (nat_lit 1) ec51394_3539_1_195

theorem _root_.ec51394_3539_1_409 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec51394_3539_1_30 ec51394_3539_1_218 ec51394_3539_1_17 ec51394_3539_1_98 :=
  ec51394_3539_1_53 ec51394_3539_1_218 ec51394_3539_1_17 ec51394_3539_1_143 ec51394_3539_1_98 ec51394_3539_1_240

theorem _root_.ec51394_3539_1_460 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec51394_3539_1_26 ec51394_3539_1_276 ec51394_3539_1_12 ec51394_3539_1_105 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40004) ec51394_3539_1_26 ec51394_3539_1_276 ec51394_3539_1_12 ec51394_3539_1_222 ec51394_3539_1_105 ec51394_3539_1_309

theorem _root_.ec51394_3539_1_517 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_3539_1_143 :=
  ec51394_3539_1_63 ec51394_3539_1_218 (Nat.add ec51394_3539_1_116 ec51394_3539_1_150) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_3539_1_143 (nat_lit 0) ec51394_3539_1_84 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec51394_3539_1_242) (ec51394_3539_1_241 ec51394_3539_1_17 ec51394_3539_1_143 ec51394_3539_1_98 ec51394_3539_1_240) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec51394_3539_1_242 ec51394_3539_1_116 ec51394_3539_1_150 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec51394_3539_1_242 ec51394_3539_1_86 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec51394_3539_1_242 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_3539_1_38 (nat_lit 0) ec51394_3539_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec51394_3539_1_242) (ec51394_3539_1_243 (nat_lit 1) ec51394_3539_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec51394_3539_1_409) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec51394_3539_1_242 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec51394_3539_1_38) ec51394_3539_1_143 ec51394_3539_1_75 ec51394_3539_1_77 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec51394_3539_1_242 ec51394_3539_1_38 ec51394_3539_1_64 (nat_lit 2) (ec51394_3539_1_241 (nat_lit 1) ec51394_3539_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec51394_3539_1_409)) (ec51394_3539_1_243 ec51394_3539_1_17 ec51394_3539_1_143 ec51394_3539_1_98 ec51394_3539_1_240) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec51394_3539_1_143 ec51394_3539_1_38 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))

theorem _root_.ec51394_3539_1_521 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_3539_1_222 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40004) ec51394_3539_1_26 ec51394_3539_1_276 (Nat.add ec51394_3539_1_113 ec51394_3539_1_144) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_3539_1_222 (nat_lit 0) (ec51394_3539_1_40 ec51394_3539_1_12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec51394_3539_1_303) (ec51394_3539_1_298 ec51394_3539_1_12 ec51394_3539_1_222 ec51394_3539_1_105 ec51394_3539_1_309) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec51394_3539_1_303 ec51394_3539_1_113 ec51394_3539_1_144 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec51394_3539_1_303 ec51394_3539_1_89 Bool.true (nat_lit 9999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec51394_3539_1_303 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_3539_1_38 (nat_lit 0) ec51394_3539_1_65 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec51394_3539_1_303) (ec51394_3539_1_304 (nat_lit 1) ec51394_3539_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec51394_3539_1_460) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec51394_3539_1_303 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) ec51394_3539_1_38) ec51394_3539_1_222 ec51394_3539_1_81 ec51394_3539_1_83 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec51394_3539_1_303 ec51394_3539_1_38 ec51394_3539_1_57 (nat_lit 10000) (ec51394_3539_1_298 (nat_lit 1) ec51394_3539_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec51394_3539_1_460)) (ec51394_3539_1_304 ec51394_3539_1_12 ec51394_3539_1_222 ec51394_3539_1_105 ec51394_3539_1_309) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec51394_3539_1_222 ec51394_3539_1_38 Bool.false (nat_lit 10000) (nat_lit 0) ec51394_3539_1_195)))

set_option maxRecDepth 4000000 in
theorem fee_branch (n : ℕ) :
    (Fintype.card p.Bin : ℝ) * Fintype.card p.Bin * fanFee p n ≤
      fee p n - (fanFee p n + fanFee p n) := by
  exact (let cse_0 := OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec51394_3539_1_14 n);
let cse_1 := @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B_ge q p;
let cse_2 := OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.add (ec51394_3539_1_14 n);
let cse_3 := @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p;
let cse_4 := ec51394_3539_1_48 (ec51394_3539_1_14 n);
let cse_5 := @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p;
let cse_6 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules cse_5;
let cse_7 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec51394_3539_1_14 n);
let cse_8 := ec51394_3539_1_112 cse_5;
let cse_9 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec51394_3539_1_14 n);
let cse_10 := ec51394_3539_1_14 cse_3;
let cse_11 := cse_8 ec51394_3539_1_25;
let cse_12 := cse_8 ec51394_3539_1_27;
let cse_13 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_5;
let cse_14 := cse_8 ec51394_3539_1_29;
let cse_15 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true cse_5;
let cse_16 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_7;
let cse_17 := ec51394_3539_1_134 cse_12;
let cse_18 := ec51394_3539_1_13 cse_11;
let cse_19 := ec51394_3539_1_13 cse_12;
let cse_20 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_10;
let cse_21 := ec51394_3539_1_134 cse_11;
let cse_22 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_14;
let cse_23 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true cse_11;
let cse_24 := @Fintype.card (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.Bin q p) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instFintypeBin q p);
let cse_25 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_11;
let cse_26 := ec51394_3539_1_124 cse_19;
let cse_27 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true cse_12;
let cse_28 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 160) cse_13;
let cse_29 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_12;
let cse_30 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5000) cse_13;
let cse_31 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 381) cse_13;
let cse_32 := ec51394_3539_1_124 cse_18;
let cse_33 := cse_23.2;
let cse_34 := cse_27.1;
let cse_35 := cse_23.1;
let cse_36 := cse_27.2;
let cse_37 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_19;
let cse_38 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg cse_29;
let cse_39 := ec51394_3539_1_14 cse_24;
let cse_40 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg cse_25;
let cse_41 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_18;
let cse_42 := (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules cse_24).1;
let cse_43 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_32;
let cse_44 := cse_4 cse_18;
let cse_45 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_26;
let cse_46 := cse_4 cse_19;
let cse_47 := (cse_15 ec51394_3539_1_27 (@Eq.refl Bool Bool.true)).2;
let cse_48 := (cse_15 ec51394_3539_1_25 (@Eq.refl Bool Bool.true)).2;
let cse_49 := cse_4 cse_26;
let cse_50 := OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_3539_1_222 cse_5 ec51394_3539_1_521 cse_1;
let cse_51 := cse_4 cse_32;
let cse_52 := cse_9 cse_19;
let cse_53 := OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec51394_3539_1_222 cse_5 cse_1 ec51394_3539_1_521;
let cse_54 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_39;
let cse_55 := cse_48.2.1;
let cse_56 := cse_47.2.1;
let cse_57 := (cse_15 ec51394_3539_1_29 (@Eq.refl Bool Bool.true)).2.2.1;
let cse_58 := OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' cse_49;
let cse_59 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) cse_18 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20));
let cse_60 := cse_9 cse_26;
let cse_61 := OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' cse_51;
let cse_62 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_44;
let cse_63 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_46;
let cse_64 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) cse_44;
let cse_65 := cse_9 cse_32;
let cse_66 := OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) cse_3 (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k_ge q p);
let cse_67 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_51;
let cse_68 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5977968) ec51394_3539_1_2 cse_37 ec51394_3539_1_107;
let cse_69 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20248944) ec51394_3539_1_11 cse_37 ec51394_3539_1_96;
let cse_70 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1528) (nat_lit 1) cse_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1528));
let cse_71 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_49;
let cse_72 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_62 ec51394_3539_1_163;
let cse_73 := ec51394_3539_1_61 cse_21 cse_21;
let cse_74 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule cse_21 cse_21;
let cse_75 := ec51394_3539_1_61 cse_17 cse_17;
let cse_76 := ec51394_3539_1_16 cse_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12));
let cse_77 := cse_16 cse_45;
let cse_78 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_73;
let cse_79 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_32 cse_32;
let cse_80 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20248944) ec51394_3539_1_36 ec51394_3539_1_156 cse_69;
let cse_81 := cse_4 cse_75;
let cse_82 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5977968) ec51394_3539_1_28 ec51394_3539_1_156 cse_68;
let cse_83 := cse_4 cse_73;
let cse_84 := ec51394_3539_1_16 cse_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12));
let cse_85 := cse_33.2.2.1 (cse_6 ec51394_3539_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 2500))).1;
let cse_86 := ec51394_3539_1_48 cse_39 cse_39;
let cse_87 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_83;
let cse_88 := ec51394_3539_1_16 cse_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12));
let cse_89 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_86;
let cse_90 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1528) ec51394_3539_1_8 cse_13 cse_70;
let cse_91 := (cse_9 cse_73).2.2.2.2.2.2;
let cse_92 := (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true cse_39 cse_39).2.2.2.2;
let cse_93 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_49 cse_49;
let cse_94 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_51 cse_51;
let cse_95 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1528) ec51394_3539_1_31 cse_90;
let cse_96 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1528) ec51394_3539_1_31 cse_90;
let cse_97 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1528) ec51394_3539_1_31 cse_90;
let cse_98 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1528) ec51394_3539_1_31 cse_90;
let cse_99 := ec51394_3539_1_34 cse_32 cse_84;
let cse_100 := ec51394_3539_1_50 cse_99;
let cse_101 := ec51394_3539_1_62 cse_99;
let cse_102 := ec51394_3539_1_51 cse_99;
let cse_103 := ec51394_3539_1_66 cse_99;
let cse_104 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM cse_101;
let cse_105 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5977968) ec51394_3539_1_67 cse_29 cse_82;
let cse_106 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP cse_101;
let cse_107 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20248944) ec51394_3539_1_52 cse_29 cse_80;
let cse_108 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec51394_3539_1_10 cse_73 cse_59;
let cse_109 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_101 ec51394_3539_1_99;
let cse_110 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear cse_32 cse_18 Bool.false (nat_lit 1) (nat_lit 0) (ec51394_3539_1_54 cse_18 Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one);
let cse_111 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear cse_26 cse_19 Bool.false (nat_lit 1) (nat_lit 0) (ec51394_3539_1_54 cse_19 Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one);
let cse_112 := cse_36.1 (cse_47.1 cse_50);
let cse_113 := cse_109 ec51394_3539_1_230;
let cse_114 := ec51394_3539_1_34 cse_81 cse_76;
let cse_115 := ec51394_3539_1_34 cse_51 cse_88;
let cse_116 := ec51394_3539_1_66 cse_114;
let cse_117 := ec51394_3539_1_50 cse_114;
let cse_118 := ec51394_3539_1_51 cse_114;
let cse_119 := ec51394_3539_1_62 cse_114;
let cse_120 := ec51394_3539_1_66 cse_115;
let cse_121 := ec51394_3539_1_51 cse_115;
let cse_122 := ec51394_3539_1_50 cse_115;
let cse_123 := ec51394_3539_1_62 cse_115;
let cse_124 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_83 cse_83;
let cse_125 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_119 ec51394_3539_1_86;
let cse_126 := ec51394_3539_1_61 cse_83 cse_83;
let cse_127 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule cse_83 cse_83;
let cse_128 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_123 ec51394_3539_1_99;
let cse_129 := ec51394_3539_1_48 cse_86 cse_83;
let cse_130 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg cse_126;
let cse_131 := ec51394_3539_1_16 cse_126 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12));
let cse_132 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_129;
let cse_133 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5977968) ec51394_3539_1_91 cse_41 cse_105;
let cse_134 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20248944) ec51394_3539_1_80 cse_41 cse_107;
let cse_135 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec51394_3539_1_37 cse_32 cse_108;
let cse_136 := (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true cse_86 cse_83).2.2.2.2.2;
let cse_137 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) (nat_lit 1) cse_126 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 72));
let cse_138 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 104) (nat_lit 1) cse_126 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 104));
let cse_139 := cse_136.2;
let cse_140 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20) ec51394_3539_1_60 cse_135;
let cse_141 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec51394_3539_1_60 cse_135;
let cse_142 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20) ec51394_3539_1_60 cse_135;
let cse_143 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) ec51394_3539_1_60 cse_135;
let cse_144 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20) ec51394_3539_1_60 cse_135;
let cse_145 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq cse_141;
let cse_146 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe cse_32 cse_18 cse_110;
let cse_147 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true cse_26 cse_19 cse_111;
let cse_148 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5977968) ec51394_3539_1_97 cse_25 cse_133;
let cse_149 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20248944) ec51394_3539_1_95 cse_25 cse_134;
let cse_150 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sub_rule cse_81 cse_126;
let cse_151 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_81 cse_130;
let cse_152 := ec51394_3539_1_34 cse_83 cse_131;
let cse_153 := ec51394_3539_1_51 cse_152;
let cse_154 := ec51394_3539_1_50 cse_152;
let cse_155 := ec51394_3539_1_62 cse_152;
let cse_156 := ec51394_3539_1_66 cse_152;
let cse_157 := @HSub.hSub Real Real Real (@instHSub Real Real.instSub) cse_81 cse_126;
let cse_158 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_155 ec51394_3539_1_108;
let cse_159 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) ec51394_3539_1_15 cse_83 cse_137;
let cse_160 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 104) ec51394_3539_1_4 cse_83 cse_138;
let cse_161 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20248944) ec51394_3539_1_123 cse_71 cse_149;
let cse_162 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5977968) ec51394_3539_1_118 cse_71 cse_148;
let cse_163 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1528) ec51394_3539_1_31 cse_90 ec51394_3539_1_8 cse_13 cse_70 cse_98;
let cse_164 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 104) ec51394_3539_1_24 cse_49 cse_160;
let cse_165 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) ec51394_3539_1_32 cse_49 cse_159;
let cse_166 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20248944) ec51394_3539_1_133 cse_22 cse_161;
let cse_167 := cse_100 ec51394_3539_1_17 cse_32 cse_84 cse_102;
let cse_168 := cse_103 ec51394_3539_1_17 cse_32 cse_84 cse_102;
let cse_169 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5977968) ec51394_3539_1_132 cse_45 cse_162;
let cse_170 := ec51394_3539_1_53 cse_99 ec51394_3539_1_17 cse_32 cse_84 cse_102;
let cse_171 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5977968) ec51394_3539_1_136 cse_13 cse_169;
let cse_172 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) ec51394_3539_1_55 cse_51 cse_165;
let cse_173 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 104) ec51394_3539_1_58 cse_51 cse_164;
let cse_174 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20248944) ec51394_3539_1_138 cse_45 cse_166;
let cse_175 := cse_0 cse_32 cse_18 cse_51 cse_44 cse_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' cse_44) cse_110;
let cse_176 := cse_0 cse_26 cse_19 cse_49 cse_46 cse_58 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' cse_46) cse_111;
let cse_177 := OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_18 cse_32 (cse_33.1 (cse_48.1 cse_50)) cse_146;
let cse_178 := ec51394_3539_1_53 cse_114 ec51394_3539_1_17 cse_81 cse_76 cse_118;
let cse_179 := ec51394_3539_1_53 cse_115 ec51394_3539_1_17 cse_51 cse_88 cse_121;
let cse_180 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20248944) ec51394_3539_1_141 cse_13 cse_174;
let cse_181 := cse_122 ec51394_3539_1_17 cse_51 cse_88 cse_121;
let cse_182 := ec51394_3539_1_34 cse_157 cse_131;
let cse_183 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 104) ec51394_3539_1_82 cse_46 cse_173;
let cse_184 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) ec51394_3539_1_85 cse_46 cse_172;
let cse_185 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5977968) ec51394_3539_1_147 cse_67 cse_171;
let cse_186 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true cse_49 cse_46 cse_176;
let cse_187 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20248944) ec51394_3539_1_159 cse_63 cse_180;
let cse_188 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) ec51394_3539_1_104 cse_44 cse_184;
let cse_189 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 104) ec51394_3539_1_109 cse_44 cse_183;
let cse_190 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5977968) ec51394_3539_1_157 cse_43 cse_185;
let cse_191 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20248944) ec51394_3539_1_165 ec51394_3539_1_229 cse_187;
let cse_192 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec51394_3539_1_30 cse_81 cse_182;
let cse_193 := cse_142 ec51394_3539_1_37 cse_32 cse_108 cse_143;
let cse_194 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec51394_3539_1_56 cse_192;
let cse_195 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec51394_3539_1_56 cse_192;
let cse_196 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec51394_3539_1_56 cse_192;
let cse_197 := cse_140 ec51394_3539_1_37 cse_32 cse_108 cse_143;
let cse_198 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec51394_3539_1_56 cse_192;
let cse_199 := cse_100 (nat_lit 1) cse_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) cse_170;
let cse_200 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec51394_3539_1_56 cse_192;
let cse_201 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP cse_194;
let cse_202 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_194;
let cse_203 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE cse_194;
let cse_204 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5977968) ec51394_3539_1_166 cse_63 cse_190;
let cse_205 := cse_117 (nat_lit 1) cse_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) cse_178;
let cse_206 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5977968) ec51394_3539_1_177 cse_62 cse_204;
let cse_207 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5977968) ec51394_3539_1_181 ec51394_3539_1_229 cse_206;
let cse_208 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5977968) ec51394_3539_1_192 ec51394_3539_1_23 cse_207;
let cse_209 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20248944) ec51394_3539_1_179 cse_132 cse_191;
let cse_210 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5977968) ec51394_3539_1_201 cse_7 cse_208;
let cse_211 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5977968) ec51394_3539_1_210 ec51394_3539_1_20 cse_210;
let cse_212 := cse_0 cse_75 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_26 cse_26) cse_81 cse_93 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' cse_81) (cse_2 cse_26 cse_26 cse_49 cse_49 cse_58 cse_58) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule cse_17 cse_17);
let cse_213 := cse_0 cse_73 cse_79 cse_83 cse_94 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' cse_83) (cse_2 cse_32 cse_32 cse_51 cse_51 cse_61 cse_61) cse_74;
let cse_214 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5977968) ec51394_3539_1_221 ec51394_3539_1_21 cse_211;
let cse_215 := ec51394_3539_1_53 cse_152 ec51394_3539_1_17 cse_83 cse_131 cse_153;
let cse_216 := cse_156 ec51394_3539_1_17 cse_83 cse_131 cse_153;
let cse_217 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5977968) ec51394_3539_1_226 ec51394_3539_1_22 cse_214;
let cse_218 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) ec51394_3539_1_119 cse_157 cse_188;
let cse_219 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 104) ec51394_3539_1_122 cse_157 cse_189;
let cse_220 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5977968) ec51394_3539_1_233 cse_217;
let cse_221 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5977968) ec51394_3539_1_233 cse_217;
let cse_222 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5977968) ec51394_3539_1_233 cse_217;
let cse_223 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5977968) ec51394_3539_1_233 cse_217;
let cse_224 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5977968) ec51394_3539_1_233 cse_217;
let cse_225 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq cse_223;
let cse_226 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_223;
let cse_227 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_223;
let cse_228 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev cse_223;
let cse_229 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM cse_223;
let cse_230 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP cse_223;
let cse_231 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE cse_223;
let cse_232 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul cse_223;
let cse_233 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_223;
let cse_234 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20248944) ec51394_3539_1_186 cse_89 cse_209;
let cse_235 := cse_140 ec51394_3539_1_10 cse_73 cse_59 cse_197;
let cse_236 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20248944) ec51394_3539_1_198 cse_87 cse_234;
let cse_237 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20248944) ec51394_3539_1_200 ec51394_3539_1_23 cse_236;
let cse_238 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) ec51394_3539_1_130 cse_129 cse_218;
let cse_239 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 104) ec51394_3539_1_131 cse_129 cse_219;
let cse_240 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20248944) ec51394_3539_1_207 cse_7 cse_237;
let cse_241 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20248944) ec51394_3539_1_215 ec51394_3539_1_20 cse_240;
let cse_242 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE cse_101 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_32 (nat_lit 0) ec51394_3539_1_77 cse_104 cse_168 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_18 cse_32 cse_85 cse_146);
let cse_243 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20248944) ec51394_3539_1_225 ec51394_3539_1_21 cse_241;
let cse_244 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) ec51394_3539_1_137 cse_81 cse_238;
let cse_245 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 104) ec51394_3539_1_139 cse_81 cse_239;
let cse_246 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20248944) ec51394_3539_1_234 cse_54 cse_243;
let cse_247 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 72) ec51394_3539_1_142 cse_244;
let cse_248 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 104) ec51394_3539_1_145 cse_245;
let cse_249 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 104) ec51394_3539_1_145 cse_245;
let cse_250 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 72) ec51394_3539_1_142 cse_244;
let cse_251 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 104) ec51394_3539_1_145 cse_245;
let cse_252 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 72) ec51394_3539_1_142 cse_244;
let cse_253 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 72) ec51394_3539_1_142 cse_244;
let cse_254 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 104) ec51394_3539_1_145 cse_245;
let cse_255 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 72) ec51394_3539_1_142 cse_244;
let cse_256 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 104) ec51394_3539_1_145 cse_245;
let cse_257 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP cse_248;
let cse_258 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev cse_250;
let cse_259 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_248;
let cse_260 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul cse_248;
let cse_261 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_248;
let cse_262 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_250;
let cse_263 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP cse_250;
let cse_264 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_250;
let cse_265 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq cse_250;
let cse_266 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev cse_248;
let cse_267 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq cse_248;
let cse_268 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul cse_250;
let cse_269 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM cse_250;
let cse_270 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM cse_248;
let cse_271 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20248944) ec51394_3539_1_239 cse_78 cse_246;
let cse_272 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20248944) ec51394_3539_1_244 ec51394_3539_1_22 cse_271;
let cse_273 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20248944) ec51394_3539_1_250 cse_272;
let cse_274 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20248944) ec51394_3539_1_250 cse_272;
let cse_275 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20248944) ec51394_3539_1_250 cse_272;
let cse_276 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20248944) ec51394_3539_1_250 cse_272;
let cse_277 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20248944) ec51394_3539_1_250 cse_272;
let cse_278 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq cse_276;
let cse_279 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul cse_276;
let cse_280 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_276;
let cse_281 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_276;
let cse_282 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM cse_276;
let cse_283 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_276;
let cse_284 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP cse_276;
let cse_285 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev cse_276;
let cse_286 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE cse_276;
let cse_287 := cse_283 cse_13 ec51394_3539_1_322;
let cse_288 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE cse_123 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_51 (nat_lit 0) ec51394_3539_1_77 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM cse_123) (cse_120 ec51394_3539_1_17 cse_51 cse_88 cse_121) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_44 cse_51 ((cse_9 cse_18).2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules n).1 cse_85) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe cse_51 cse_44 cse_175));
let cse_289 := cse_200 ec51394_3539_1_30 cse_81 cse_182 cse_196;
let cse_290 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE cse_119 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_49 (nat_lit 0) ec51394_3539_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM cse_119) (cse_116 (nat_lit 1) cse_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) cse_178) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_46 cse_49 (cse_52.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules n).1 (cse_36.2.2.1 (cse_6 ec51394_3539_1_27 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 80))).1)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe cse_49 cse_46 cse_176));
let cse_291 := cse_222 ec51394_3539_1_226 ec51394_3539_1_22 cse_214 cse_220;
let cse_292 := cse_200 ec51394_3539_1_17 cse_157 cse_131 cse_289;
let cse_293 := cse_109 ec51394_3539_1_185 Bool.false Bool.false cse_242 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev cse_101 cse_79 cse_73 ec51394_3539_1_146 ec51394_3539_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM cse_101 cse_32 cse_32 ec51394_3539_1_84 ec51394_3539_1_84 cse_167 cse_167) (cse_103 (nat_lit 1) cse_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) cse_170) cse_74);
let cse_294 := cse_256 ec51394_3539_1_139 cse_81 cse_239 cse_251;
let cse_295 := cse_252 ec51394_3539_1_137 cse_81 cse_238 cse_253;
let cse_296 := cse_273 ec51394_3539_1_244 ec51394_3539_1_22 cse_271 cse_275;
let cse_297 := cse_222 ec51394_3539_1_221 ec51394_3539_1_21 cse_211 cse_291;
let cse_298 := cse_256 ec51394_3539_1_131 cse_129 cse_219 cse_294;
let cse_299 := cse_252 ec51394_3539_1_130 cse_129 cse_218 cse_295;
let cse_300 := cse_222 ec51394_3539_1_210 ec51394_3539_1_20 cse_210 cse_297;
let cse_301 := cse_273 ec51394_3539_1_239 cse_78 cse_246 cse_296;
let cse_302 := cse_222 ec51394_3539_1_201 cse_7 cse_208 cse_300;
let cse_303 := cse_256 ec51394_3539_1_122 cse_157 cse_189 cse_298;
let cse_304 := cse_252 ec51394_3539_1_119 cse_157 cse_188 cse_299;
let cse_305 := cse_273 ec51394_3539_1_234 cse_54 cse_243 cse_301;
let cse_306 := cse_277 ec51394_3539_1_234 cse_54 cse_243 cse_301;
let cse_307 := cse_222 ec51394_3539_1_192 ec51394_3539_1_23 cse_207 cse_302;
let cse_308 := cse_252 ec51394_3539_1_104 cse_44 cse_184 cse_304;
let cse_309 := cse_256 ec51394_3539_1_109 cse_44 cse_183 cse_303;
let cse_310 := cse_222 ec51394_3539_1_181 ec51394_3539_1_229 cse_206 cse_307;
let cse_311 := cse_256 ec51394_3539_1_82 cse_46 cse_173 cse_309;
let cse_312 := cse_247 ec51394_3539_1_85 cse_46 cse_172 cse_308;
let cse_313 := cse_252 ec51394_3539_1_85 cse_46 cse_172 cse_308;
let cse_314 := cse_273 ec51394_3539_1_225 ec51394_3539_1_21 cse_241 cse_305;
let cse_315 := cse_222 ec51394_3539_1_177 cse_62 cse_204 cse_310;
let cse_316 := cse_247 ec51394_3539_1_55 cse_51 cse_165 cse_313;
let cse_317 := cse_252 ec51394_3539_1_55 cse_51 cse_165 cse_313;
let cse_318 := cse_249 ec51394_3539_1_58 cse_51 cse_164 cse_311;
let cse_319 := cse_256 ec51394_3539_1_58 cse_51 cse_164 cse_311;
let cse_320 := cse_273 ec51394_3539_1_215 ec51394_3539_1_20 cse_240 cse_314;
let cse_321 := cse_222 ec51394_3539_1_166 cse_63 cse_190 cse_315;
let cse_322 := cse_256 ec51394_3539_1_24 cse_49 cse_160 cse_319;
let cse_323 := cse_254 ec51394_3539_1_24 cse_49 cse_160 cse_319;
let cse_324 := cse_255 ec51394_3539_1_32 cse_49 cse_159 cse_317;
let cse_325 := cse_252 ec51394_3539_1_32 cse_49 cse_159 cse_317;
let cse_326 := cse_222 ec51394_3539_1_157 cse_43 cse_185 cse_321;
let cse_327 := cse_252 ec51394_3539_1_15 cse_83 cse_137 cse_325;
let cse_328 := cse_256 ec51394_3539_1_4 cse_83 cse_138 cse_322;
let cse_329 := cse_249 ec51394_3539_1_4 cse_83 cse_138 cse_322;
let cse_330 := cse_247 ec51394_3539_1_15 cse_83 cse_137 cse_325;
let cse_331 := cse_273 ec51394_3539_1_207 cse_7 cse_237 cse_320;
let cse_332 := cse_222 ec51394_3539_1_147 cse_67 cse_171 cse_326;
let cse_333 := cse_224 ec51394_3539_1_136 cse_13 cse_169 cse_332;
let cse_334 := cse_222 ec51394_3539_1_136 cse_13 cse_169 cse_332;
let cse_335 := cse_273 ec51394_3539_1_200 ec51394_3539_1_23 cse_236 cse_331;
let cse_336 := cse_222 ec51394_3539_1_132 cse_45 cse_162 cse_334;
let cse_337 := cse_222 ec51394_3539_1_118 cse_71 cse_148 cse_336;
let cse_338 := cse_273 ec51394_3539_1_198 cse_87 cse_234 cse_335;
let cse_339 := cse_222 ec51394_3539_1_97 cse_25 cse_133 cse_337;
let cse_340 := cse_222 ec51394_3539_1_91 cse_41 cse_105 cse_339;
let cse_341 := cse_273 ec51394_3539_1_186 cse_89 cse_209 cse_338;
let cse_342 := cse_222 ec51394_3539_1_67 cse_29 cse_82 cse_340;
let cse_343 := cse_224 ec51394_3539_1_28 ec51394_3539_1_156 cse_68 cse_342;
let cse_344 := cse_222 ec51394_3539_1_28 ec51394_3539_1_156 cse_68 cse_342;
let cse_345 := cse_221 ec51394_3539_1_28 ec51394_3539_1_156 cse_68 cse_342;
let cse_346 := cse_273 ec51394_3539_1_179 cse_132 cse_191 cse_341;
let cse_347 := cse_222 ec51394_3539_1_2 cse_37 ec51394_3539_1_107 cse_344;
let cse_348 := cse_273 ec51394_3539_1_165 ec51394_3539_1_229 cse_187 cse_346;
let cse_349 := cse_273 ec51394_3539_1_159 cse_63 cse_180 cse_348;
let cse_350 := cse_273 ec51394_3539_1_141 cse_13 cse_174 cse_349;
let cse_351 := cse_277 ec51394_3539_1_141 cse_13 cse_174 cse_349;
let cse_352 := cse_273 ec51394_3539_1_138 cse_45 cse_166 cse_350;
let cse_353 := cse_273 ec51394_3539_1_133 cse_22 cse_161 cse_352;
let cse_354 := cse_273 ec51394_3539_1_123 cse_71 cse_149 cse_353;
let cse_355 := cse_273 ec51394_3539_1_95 cse_25 cse_134 cse_354;
let cse_356 := cse_273 ec51394_3539_1_80 cse_41 cse_107 cse_355;
let cse_357 := cse_273 ec51394_3539_1_52 cse_29 cse_80 cse_356;
let cse_358 := cse_274 ec51394_3539_1_36 ec51394_3539_1_156 cse_69 cse_357;
let cse_359 := cse_273 ec51394_3539_1_36 ec51394_3539_1_156 cse_69 cse_357;
let cse_360 := cse_277 ec51394_3539_1_36 ec51394_3539_1_156 cse_69 cse_357;
let cse_361 := cse_273 ec51394_3539_1_11 cse_37 ec51394_3539_1_96 cse_359;
@Classical.byContradiction (@LE.le Real Real.instLE cse_129 cse_157) fun (h : Not (@LE.le Real Real.instLE cse_129 cse_157)) ↦
  let cse_0 := OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe cse_129 cse_157 h;
  OAI.NumberTheory.Transcendence.Arith.Scl.splitGuard cse_83 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero
    (fun (h : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le cse_83 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) ↦
      let cse_0_1 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE cse_155 cse_83 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_3539_1_84 (nat_lit 0) (cse_154 ec51394_3539_1_17 cse_83 cse_131 cse_153) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP cse_155) h;
      OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 12) ec51394_3539_1_56 cse_192 (Nat.add ec51394_3539_1_183 ec51394_3539_1_265) (cse_202 ec51394_3539_1_183 ec51394_3539_1_265 Bool.false Bool.true (cse_202 ec51394_3539_1_135 ec51394_3539_1_110 Bool.false Bool.false (cse_203 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_81 (nat_lit 0) ec51394_3539_1_121 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM cse_194) (cse_198 ec51394_3539_1_30 cse_81 cse_182 cse_196) (ec51394_3539_1_59 cse_114 (ec51394_3539_1_92 ec51394_3539_1_217) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_81 (nat_lit 0) ec51394_3539_1_84 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP cse_119) (cse_117 ec51394_3539_1_17 cse_81 cse_76 cse_118) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (cse_125 ec51394_3539_1_217 Bool.false Bool.false cse_290 (cse_125 ec51394_3539_1_178 Bool.false Bool.false cse_290 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev cse_119 cse_93 cse_81 ec51394_3539_1_129 ec51394_3539_1_77 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM cse_119 cse_49 cse_49 ec51394_3539_1_64 ec51394_3539_1_64 cse_205 cse_205) (cse_116 ec51394_3539_1_17 cse_81 cse_76 cse_118) cse_212))))) (cse_203 cse_126 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_3539_1_88 (nat_lit 0) (cse_195 (nat_lit 1) cse_126 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) cse_292) cse_201 (ec51394_3539_1_59 cse_152 (ec51394_3539_1_114 ec51394_3539_1_232) cse_126 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_3539_1_49 (nat_lit 0) (cse_156 (nat_lit 1) cse_126 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) cse_215) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM cse_155) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (cse_158 ec51394_3539_1_232 Bool.false Bool.false cse_0_1 (cse_158 ec51394_3539_1_187 Bool.false Bool.false cse_0_1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq cse_155 cse_126 cse_124 ec51394_3539_1_64 ec51394_3539_1_140 (cse_154 (nat_lit 1) cse_126 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) cse_215) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP cse_155 cse_83 cse_83 ec51394_3539_1_77 ec51394_3539_1_77 cse_216 cse_216) cse_127)))))) (cse_202 ec51394_3539_1_127 ec51394_3539_1_219 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_194 cse_157 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_3539_1_94 (nat_lit 0) (cse_195 ec51394_3539_1_17 cse_157 cse_131 cse_289) cse_201 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW cse_157 cse_129 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_0 (cse_136.1 (cse_92.1 cse_42 cse_42) h))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev cse_194 cse_151 cse_157 ec51394_3539_1_164 ec51394_3539_1_102 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM cse_194 cse_81 cse_130 ec51394_3539_1_120 ec51394_3539_1_79 (cse_195 ec51394_3539_1_30 cse_81 cse_182 cse_196) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM cse_194 cse_126 ec51394_3539_1_79 (cse_198 (nat_lit 1) cse_126 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) cse_292))) (cse_198 ec51394_3539_1_17 cse_157 cse_131 cse_289) cse_150))) (@Eq.refl Bool Bool.true))
    fun (h : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_83) ↦
    let cse_0_1 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec51394_3539_1_14 n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec51394_3539_1_14 n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) cse_83 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec51394_3539_1_14 n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_73) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le cse_83 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) cse_91.1 (ec51394_3539_1_59 cse_99 ec51394_3539_1_268 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_73 (nat_lit 0) ec51394_3539_1_64 cse_106 cse_199 (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (cse_113 Bool.false Bool.false cse_242 cse_293))) h);
    let cse_1 := cse_65.1 cse_0_1 cse_177;
    let cse_2 := cse_52.1 cse_0_1 cse_112;
    let cse_3 := cse_60.2.2.2.2.2.2.2.2.2.2.1 (cse_60.1 cse_0_1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_19 cse_26 cse_112 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe cse_26 cse_19 cse_111)));
    let cse_4 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe cse_46 cse_64 (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le cse_46 cse_64) cse_63 cse_72 (ec51394_3539_1_33 (nat_lit 2) cse_46 cse_44 cse_2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 5977968) ec51394_3539_1_233 cse_217 (Nat.add ec51394_3539_1_516 ec51394_3539_1_520) cse_72 cse_63 (Nat.add ec51394_3539_1_324 ec51394_3539_1_254) (ec51394_3539_1_235 ec51394_3539_1_166) (cse_230 cse_62 ec51394_3539_1_163 ec51394_3539_1_324 ec51394_3539_1_254 (cse_224 ec51394_3539_1_177 cse_62 cse_204 cse_310) (cse_233 ec51394_3539_1_156 ec51394_3539_1_249 (nat_lit 2) cse_343)) (cse_221 ec51394_3539_1_166 cse_63 cse_190 cse_315) (nat_lit 7) (@Eq.refl Bool Bool.true) (cse_226 ec51394_3539_1_516 ec51394_3539_1_520 Bool.true Bool.false (cse_226 ec51394_3539_1_500 ec51394_3539_1_508 Bool.true Bool.false (cse_226 ec51394_3539_1_435 ec51394_3539_1_474 Bool.true Bool.false (cse_226 ec51394_3539_1_251 ec51394_3539_1_382 Bool.true Bool.false (cse_232 ec51394_3539_1_247 Bool.true (nat_lit 514233) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_223 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_3539_1_38 (nat_lit 0) ec51394_3539_1_237 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM cse_223) (cse_224 (nat_lit 1) ec51394_3539_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5977968)) cse_347) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (cse_232 ec51394_3539_1_375 Bool.false (nat_lit 514233) (cse_228 ec51394_3539_1_38 ec51394_3539_1_156 ec51394_3539_1_238 ec51394_3539_1_249 (cse_221 (nat_lit 1) ec51394_3539_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5977968)) cse_347) cse_343 ec51394_3539_1_206))) (cse_226 ec51394_3539_1_393 ec51394_3539_1_406 Bool.false Bool.false (cse_232 ec51394_3539_1_389 Bool.false (nat_lit 7) (cse_228 cse_37 cse_45 ec51394_3539_1_245 ec51394_3539_1_284 (cse_221 ec51394_3539_1_2 cse_37 ec51394_3539_1_107 cse_344) (cse_224 ec51394_3539_1_132 cse_45 cse_162 cse_334) cse_147)) (cse_232 ec51394_3539_1_402 Bool.false (nat_lit 7) (cse_225 cse_43 cse_41 ec51394_3539_1_311 ec51394_3539_1_262 (cse_221 ec51394_3539_1_157 cse_43 cse_185 cse_321) (cse_224 ec51394_3539_1_91 cse_41 cse_105 cse_339) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true cse_32 cse_18 cse_110))))) (cse_226 ec51394_3539_1_469 ec51394_3539_1_496 Bool.false Bool.false (cse_226 ec51394_3539_1_388 ec51394_3539_1_396 Bool.false Bool.false (cse_232 ec51394_3539_1_383 Bool.false (nat_lit 7) (cse_228 cse_38 cse_37 ec51394_3539_1_261 ec51394_3539_1_246 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM cse_223 cse_29 ec51394_3539_1_261 (cse_224 ec51394_3539_1_67 cse_29 cse_82 cse_340)) (cse_224 ec51394_3539_1_2 cse_37 ec51394_3539_1_107 cse_344) cse_34)) (cse_232 ec51394_3539_1_392 Bool.false (nat_lit 7) (cse_225 cse_41 cse_40 ec51394_3539_1_266 ec51394_3539_1_274 (cse_221 ec51394_3539_1_91 cse_41 cse_105 cse_339) (cse_221 ec51394_3539_1_97 cse_25 cse_133 cse_337) cse_35))) (cse_226 ec51394_3539_1_400 ec51394_3539_1_479 Bool.false Bool.false (cse_232 ec51394_3539_1_398 Bool.false (nat_lit 7) (cse_225 cse_29 cse_28 ec51394_3539_1_258 ec51394_3539_1_297 (cse_221 ec51394_3539_1_67 cse_29 cse_82 cse_340) (cse_233 cse_13 ec51394_3539_1_294 (nat_lit 160) cse_333) cse_56)) (cse_226 ec51394_3539_1_405 ec51394_3539_1_412 Bool.false Bool.false (cse_232 ec51394_3539_1_401 Bool.false (nat_lit 7) (cse_228 cse_30 cse_25 ec51394_3539_1_301 ec51394_3539_1_272 (cse_227 cse_13 ec51394_3539_1_292 (nat_lit 5000) (cse_221 ec51394_3539_1_136 cse_13 cse_169 cse_332)) (cse_224 ec51394_3539_1_97 cse_25 cse_133 cse_337) cse_55)) (cse_232 ec51394_3539_1_410 Bool.false (nat_lit 7) (cse_225 cse_71 cse_63 ec51394_3539_1_281 ec51394_3539_1_317 (cse_221 ec51394_3539_1_118 cse_71 cse_148 cse_336) (cse_224 ec51394_3539_1_166 cse_63 cse_190 cse_315) cse_186)))))) (cse_226 ec51394_3539_1_511 ec51394_3539_1_514 Bool.false Bool.false (cse_226 ec51394_3539_1_489 ec51394_3539_1_497 Bool.false Bool.false (cse_226 ec51394_3539_1_425 ec51394_3539_1_438 Bool.false Bool.false (cse_232 ec51394_3539_1_417 Bool.false (nat_lit 7) (cse_228 cse_62 cse_67 ec51394_3539_1_323 ec51394_3539_1_302 (cse_221 ec51394_3539_1_177 cse_62 cse_204 cse_310) (cse_224 ec51394_3539_1_147 cse_67 cse_171 cse_326) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true cse_51 cse_44 cse_175))) (cse_232 ec51394_3539_1_434 Bool.false (nat_lit 38719) (cse_228 ec51394_3539_1_23 ec51394_3539_1_229 ec51394_3539_1_339 ec51394_3539_1_328 (cse_221 ec51394_3539_1_192 ec51394_3539_1_23 cse_207 cse_302) (cse_224 ec51394_3539_1_181 ec51394_3539_1_229 cse_206 cse_307) ec51394_3539_1_342))) (cse_226 ec51394_3539_1_478 ec51394_3539_1_414 Bool.false Bool.false (cse_232 ec51394_3539_1_476 Bool.false (nat_lit 38719) (cse_228 ec51394_3539_1_106 ec51394_3539_1_23 ec51394_3539_1_450 ec51394_3539_1_337 (cse_229 ec51394_3539_1_41 ec51394_3539_1_21 ec51394_3539_1_351 ec51394_3539_1_352 (cse_227 ec51394_3539_1_20 ec51394_3539_1_349 (nat_lit 4) (cse_221 ec51394_3539_1_210 ec51394_3539_1_20 cse_210 cse_297)) (cse_221 ec51394_3539_1_221 ec51394_3539_1_21 cse_211 cse_291)) (cse_224 ec51394_3539_1_192 ec51394_3539_1_23 cse_207 cse_302) ec51394_3539_1_115)) (cse_232 ec51394_3539_1_411 Bool.false (nat_lit 154879) (cse_228 ec51394_3539_1_156 ec51394_3539_1_20 ec51394_3539_1_248 ec51394_3539_1_350 cse_345 (cse_224 ec51394_3539_1_210 ec51394_3539_1_20 cse_210 cse_297) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true))))) (cse_226 ec51394_3539_1_492 ec51394_3539_1_507 Bool.false Bool.false (cse_226 ec51394_3539_1_452 ec51394_3539_1_427 Bool.false Bool.false (cse_232 ec51394_3539_1_451 Bool.false (nat_lit 38719) (cse_228 ec51394_3539_1_42 ec51394_3539_1_21 ec51394_3539_1_364 ec51394_3539_1_354 (cse_227 ec51394_3539_1_22 ec51394_3539_1_359 (nat_lit 4) (cse_221 ec51394_3539_1_226 ec51394_3539_1_22 cse_214 cse_220)) (cse_224 ec51394_3539_1_221 ec51394_3539_1_21 cse_211 cse_291) ec51394_3539_1_73)) (cse_232 ec51394_3539_1_422 Bool.false (nat_lit 604) (cse_231 ec51394_3539_1_172 ec51394_3539_1_47 ec51394_3539_1_259 ec51394_3539_1_361 (cse_227 ec51394_3539_1_156 ec51394_3539_1_248 (nat_lit 594) cse_345) (cse_233 ec51394_3539_1_22 ec51394_3539_1_358 (nat_lit 256) (cse_224 ec51394_3539_1_226 ec51394_3539_1_22 cse_214 cse_220)) ec51394_3539_1_117))) (cse_226 ec51394_3539_1_423 ec51394_3539_1_501 Bool.false Bool.false (cse_232 ec51394_3539_1_418 Bool.false (nat_lit 38719) (cse_231 ec51394_3539_1_229 cse_13 ec51394_3539_1_331 ec51394_3539_1_294 (cse_221 ec51394_3539_1_181 ec51394_3539_1_229 cse_206 cse_307) cse_333 cse_53)) (cse_226 ec51394_3539_1_465 ec51394_3539_1_467 Bool.false Bool.false (cse_232 ec51394_3539_1_464 Bool.false (nat_lit 7) (cse_228 cse_77 cse_71 ec51394_3539_1_420 ec51394_3539_1_279 (cse_229 cse_7 cse_45 ec51394_3539_1_346 ec51394_3539_1_286 (cse_221 ec51394_3539_1_201 cse_7 cse_208 cse_300) (cse_221 ec51394_3539_1_132 cse_45 cse_162 cse_334)) (cse_224 ec51394_3539_1_118 cse_71 cse_148 cse_336) cse_3)) (cse_232 ec51394_3539_1_466 Bool.false (nat_lit 7) (cse_225 cse_67 (cse_16 cse_43) ec51394_3539_1_299 ec51394_3539_1_431 (cse_221 ec51394_3539_1_147 cse_67 cse_171 cse_326) (cse_230 cse_7 cse_43 ec51394_3539_1_345 ec51394_3539_1_312 (cse_224 ec51394_3539_1_201 cse_7 cse_208 cse_300) (cse_224 ec51394_3539_1_157 cse_43 cse_185 cse_321)) (cse_65.2.2.2.2.2.2.2.2.2.2.1 cse_1))))))))));
    let cse_5_1 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 104) ec51394_3539_1_145 cse_245 (Nat.add ec51394_3539_1_495 ec51394_3539_1_493) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_129 (nat_lit 0) (ec51394_3539_1_151 ec51394_3539_1_131) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP cse_248) (cse_254 ec51394_3539_1_131 cse_129 cse_219 cse_294) (nat_lit 0) (@Eq.refl Bool Bool.true) (cse_259 ec51394_3539_1_495 ec51394_3539_1_493 Bool.true Bool.true (cse_259 ec51394_3539_1_457 ec51394_3539_1_454 Bool.true Bool.false (cse_259 ec51394_3539_1_336 ec51394_3539_1_386 Bool.true Bool.false (cse_261 cse_157 cse_129 ec51394_3539_1_208 ec51394_3539_1_220 (cse_254 ec51394_3539_1_122 cse_157 cse_189 cse_298) (cse_249 ec51394_3539_1_131 cse_129 cse_219 cse_294) cse_0) (cse_266 cse_151 cse_157 ec51394_3539_1_306 ec51394_3539_1_213 (cse_270 cse_81 cse_130 ec51394_3539_1_227 ec51394_3539_1_155 (cse_254 ec51394_3539_1_139 cse_81 cse_239 cse_251) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM cse_248 cse_126 ec51394_3539_1_155 (cse_249 (nat_lit 1) cse_126 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 104)) cse_328))) (cse_249 ec51394_3539_1_122 cse_157 cse_189 cse_298) cse_150)) (cse_259 ec51394_3539_1_341 ec51394_3539_1_378 Bool.false Bool.false (cse_267 cse_126 cse_124 ec51394_3539_1_160 ec51394_3539_1_256 (cse_254 (nat_lit 1) cse_126 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 104)) cse_328) (cse_257 cse_83 cse_83 ec51394_3539_1_169 ec51394_3539_1_169 cse_329 cse_329) cse_127) (cse_266 cse_93 cse_81 ec51394_3539_1_270 ec51394_3539_1_228 (cse_270 cse_49 cse_49 ec51394_3539_1_173 ec51394_3539_1_173 cse_323 cse_323) (cse_249 ec51394_3539_1_139 cse_81 cse_239 cse_251) cse_212))) (cse_259 ec51394_3539_1_439 ec51394_3539_1_455 Bool.false Bool.true (cse_259 ec51394_3539_1_368 ec51394_3539_1_296 Bool.false Bool.false (cse_260 ec51394_3539_1_363 Bool.false (nat_lit 1) (cse_267 cse_83 cse_94 ec51394_3539_1_162 ec51394_3539_1_288 (cse_254 ec51394_3539_1_4 cse_83 cse_138 cse_322) (cse_257 cse_51 cse_51 ec51394_3539_1_182 ec51394_3539_1_182 cse_318 cse_318) cse_213)) (cse_260 ec51394_3539_1_289 Bool.false (nat_lit 1) (cse_266 cse_46 cse_49 ec51394_3539_1_191 ec51394_3539_1_176 (cse_254 ec51394_3539_1_82 cse_46 cse_173 cse_309) (cse_249 ec51394_3539_1_24 cse_49 cse_160 cse_319) cse_176))) (cse_259 ec51394_3539_1_315 ec51394_3539_1_390 Bool.false Bool.true (cse_260 ec51394_3539_1_300 Bool.false (nat_lit 7) (cse_267 cse_51 cse_44 ec51394_3539_1_184 ec51394_3539_1_203 (cse_254 ec51394_3539_1_58 cse_51 cse_164 cse_311) (cse_249 ec51394_3539_1_109 cse_44 cse_183 cse_303) cse_175)) (cse_259 ec51394_3539_1_205 ec51394_3539_1_326 Bool.true Bool.true (cse_260 ec51394_3539_1_197 Bool.true (nat_lit 3) (cse_261 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_51 (nat_lit 0) ec51394_3539_1_182 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM cse_248) cse_318 cse_1)) (cse_260 ec51394_3539_1_321 Bool.true (nat_lit 1) (cse_261 cse_64 cse_46 ec51394_3539_1_211 ec51394_3539_1_194 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_248 cse_44 ec51394_3539_1_202 (nat_lit 4) (cse_254 ec51394_3539_1_109 cse_44 cse_183 cse_303)) (cse_249 ec51394_3539_1_82 cse_46 cse_173 cse_309) cse_4))))));
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 20248944) ec51394_3539_1_250 cse_272 (Nat.add ec51394_3539_1_519 ec51394_3539_1_522) (cse_280 ec51394_3539_1_519 ec51394_3539_1_522 Bool.true Bool.false (cse_280 ec51394_3539_1_509 ec51394_3539_1_513 Bool.true Bool.false (cse_280 ec51394_3539_1_471 ec51394_3539_1_499 Bool.true Bool.false (cse_280 ec51394_3539_1_449 ec51394_3539_1_275 Bool.false Bool.true (cse_279 ec51394_3539_1_445 Bool.false (nat_lit 63) (cse_286 cse_54 cse_22 ec51394_3539_1_374 ec51394_3539_1_314 (cse_274 ec51394_3539_1_234 cse_54 cse_243 cse_301) (cse_277 ec51394_3539_1_133 cse_22 cse_161 cse_352) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_le Bool.true cse_39 cse_14 (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.card_bin_le q p) cse_42 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_22 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1528) ec51394_3539_1_31 cse_90 (Nat.add ec51394_3539_1_128 ec51394_3539_1_148) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_22 (nat_lit 0) (ec51394_3539_1_43 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP cse_95) (cse_97 (nat_lit 1) cse_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1528)) cse_163) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_95 ec51394_3539_1_128 ec51394_3539_1_148 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul cse_95 ec51394_3539_1_100 Bool.true (nat_lit 380) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_95 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_13 (nat_lit 0) ec51394_3539_1_76 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM cse_95) (cse_96 ec51394_3539_1_8 cse_13 cse_70 cse_98) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_20 cse_13 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_3539_1_156 cse_20 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_3539_1_38 ec51394_3539_1_156 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec51394_3539_1_156 ec51394_3539_1_38 ec51394_3539_1_206)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec51394_3539_1_143 cse_10 cse_66 ec51394_3539_1_517)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true cse_10 cse_5 (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k_le q p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_3539_1_143 cse_10 ec51394_3539_1_517 cse_66))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev cse_95 cse_31 cse_22 ec51394_3539_1_101 ec51394_3539_1_68 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_95 cse_13 ec51394_3539_1_87 (nat_lit 381) (cse_97 ec51394_3539_1_8 cse_13 cse_70 cse_98)) (cse_96 (nat_lit 1) cse_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1528)) cse_163) cse_57))))))) (cse_279 ec51394_3539_1_264 Bool.true (nat_lit 1733117) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_276 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_3539_1_38 (nat_lit 0) ec51394_3539_1_257 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM cse_276) (cse_277 (nat_lit 1) ec51394_3539_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20248944)) cse_361) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (cse_280 ec51394_3539_1_394 ec51394_3539_1_487 Bool.false Bool.false (cse_279 ec51394_3539_1_391 Bool.false (nat_lit 1733117) (cse_285 ec51394_3539_1_38 ec51394_3539_1_156 ec51394_3539_1_260 ec51394_3539_1_273 (cse_274 (nat_lit 1) ec51394_3539_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20248944)) cse_361) cse_360 ec51394_3539_1_206)) (cse_280 ec51394_3539_1_429 ec51394_3539_1_408 Bool.false Bool.false (cse_279 ec51394_3539_1_426 Bool.false (nat_lit 63) (cse_278 cse_22 cse_31 ec51394_3539_1_313 ec51394_3539_1_332 (cse_274 ec51394_3539_1_133 cse_22 cse_161 cse_352) (cse_287 (nat_lit 381) cse_351) cse_57)) (cse_279 ec51394_3539_1_404 Bool.false (nat_lit 31) (cse_285 cse_37 cse_45 ec51394_3539_1_267 ec51394_3539_1_320 (cse_274 ec51394_3539_1_11 cse_37 ec51394_3539_1_96 cse_359) (cse_277 ec51394_3539_1_138 cse_45 cse_166 cse_350) cse_147))))) (cse_280 ec51394_3539_1_498 ec51394_3539_1_504 Bool.false Bool.false (cse_280 ec51394_3539_1_397 ec51394_3539_1_480 Bool.false Bool.false (cse_279 ec51394_3539_1_395 Bool.false (nat_lit 31) (cse_285 cse_38 cse_37 ec51394_3539_1_282 ec51394_3539_1_263 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM cse_276 cse_29 ec51394_3539_1_282 (cse_277 ec51394_3539_1_52 cse_29 cse_80 cse_356)) (cse_277 ec51394_3539_1_11 cse_37 ec51394_3539_1_96 cse_359) cse_34)) (cse_280 ec51394_3539_1_407 ec51394_3539_1_415 Bool.false Bool.false (cse_279 ec51394_3539_1_403 Bool.false (nat_lit 31) (cse_278 cse_41 cse_40 ec51394_3539_1_283 ec51394_3539_1_293 (cse_274 ec51394_3539_1_80 cse_41 cse_107 cse_355) (cse_274 ec51394_3539_1_95 cse_25 cse_134 cse_354) cse_35)) (cse_279 ec51394_3539_1_413 Bool.false (nat_lit 31) (cse_278 cse_29 cse_28 ec51394_3539_1_277 ec51394_3539_1_333 (cse_274 ec51394_3539_1_52 cse_29 cse_80 cse_356) (cse_287 (nat_lit 160) cse_351) cse_56)))) (cse_280 ec51394_3539_1_424 ec51394_3539_1_490 Bool.false Bool.false (cse_279 ec51394_3539_1_416 Bool.false (nat_lit 31) (cse_285 cse_30 cse_25 ec51394_3539_1_327 ec51394_3539_1_291 (cse_281 cse_13 ec51394_3539_1_325 (nat_lit 5000) (cse_274 ec51394_3539_1_141 cse_13 cse_174 cse_349)) (cse_277 ec51394_3539_1_95 cse_25 cse_134 cse_354) cse_55)) (cse_280 ec51394_3539_1_428 ec51394_3539_1_448 Bool.false Bool.false (cse_279 ec51394_3539_1_421 Bool.false (nat_lit 31) (cse_278 cse_71 cse_63 ec51394_3539_1_308 ec51394_3539_1_330 (cse_274 ec51394_3539_1_123 cse_71 cse_149 cse_353) (cse_277 ec51394_3539_1_159 cse_63 cse_180 cse_348) cse_186)) (cse_279 ec51394_3539_1_444 Bool.false (nat_lit 130495) (cse_285 ec51394_3539_1_23 ec51394_3539_1_229 ec51394_3539_1_357 ec51394_3539_1_338 (cse_274 ec51394_3539_1_200 ec51394_3539_1_23 cse_236 cse_331) (cse_277 ec51394_3539_1_165 ec51394_3539_1_229 cse_187 cse_346) ec51394_3539_1_342)))))) (cse_280 ec51394_3539_1_515 ec51394_3539_1_518 Bool.false Bool.false (cse_280 ec51394_3539_1_502 ec51394_3539_1_506 Bool.false Bool.false (cse_280 ec51394_3539_1_486 ec51394_3539_1_433 Bool.false Bool.false (cse_279 ec51394_3539_1_482 Bool.false (nat_lit 130495) (cse_285 ec51394_3539_1_106 ec51394_3539_1_23 ec51394_3539_1_459 ec51394_3539_1_356 (cse_282 ec51394_3539_1_41 ec51394_3539_1_21 ec51394_3539_1_370 ec51394_3539_1_372 (cse_281 ec51394_3539_1_20 ec51394_3539_1_366 (nat_lit 4) (cse_274 ec51394_3539_1_215 ec51394_3539_1_20 cse_240 cse_314)) (cse_274 ec51394_3539_1_225 ec51394_3539_1_21 cse_241 cse_305)) (cse_277 ec51394_3539_1_200 ec51394_3539_1_23 cse_236 cse_331) ec51394_3539_1_115)) (cse_279 ec51394_3539_1_430 Bool.false (nat_lit 521983) (cse_285 ec51394_3539_1_156 ec51394_3539_1_20 ec51394_3539_1_269 ec51394_3539_1_367 cse_358 (cse_277 ec51394_3539_1_215 ec51394_3539_1_20 cse_240 cse_314) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)))) (cse_280 ec51394_3539_1_463 ec51394_3539_1_491 Bool.false Bool.false (cse_279 ec51394_3539_1_462 Bool.false (nat_lit 130495) (cse_285 ec51394_3539_1_42 ec51394_3539_1_21 ec51394_3539_1_384 ec51394_3539_1_371 (cse_281 ec51394_3539_1_22 ec51394_3539_1_381 (nat_lit 4) (cse_274 ec51394_3539_1_244 ec51394_3539_1_22 cse_271 cse_275)) (cse_277 ec51394_3539_1_225 ec51394_3539_1_21 cse_241 cse_305) ec51394_3539_1_73)) (cse_280 ec51394_3539_1_446 ec51394_3539_1_436 Bool.false Bool.false (cse_279 ec51394_3539_1_443 Bool.false (nat_lit 2038) (cse_286 ec51394_3539_1_172 ec51394_3539_1_47 ec51394_3539_1_278 ec51394_3539_1_385 (cse_281 ec51394_3539_1_156 ec51394_3539_1_269 (nat_lit 594) cse_358) (cse_283 ec51394_3539_1_22 ec51394_3539_1_380 (nat_lit 256) (cse_277 ec51394_3539_1_244 ec51394_3539_1_22 cse_271 cse_275)) ec51394_3539_1_117)) (cse_279 ec51394_3539_1_432 Bool.false (nat_lit 130495) (cse_286 ec51394_3539_1_229 cse_13 ec51394_3539_1_335 ec51394_3539_1_322 (cse_274 ec51394_3539_1_165 ec51394_3539_1_229 cse_187 cse_346) cse_351 cse_53))))) (cse_280 ec51394_3539_1_512 ec51394_3539_1_510 Bool.false Bool.false (cse_280 ec51394_3539_1_470 ec51394_3539_1_505 Bool.false Bool.false (cse_279 ec51394_3539_1_468 Bool.false (nat_lit 31) (cse_286 cse_78 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_41 ec51394_3539_1_167) ec51394_3539_1_377 ec51394_3539_1_399 (cse_274 ec51394_3539_1_239 cse_78 cse_246 cse_296) (cse_284 cse_41 ec51394_3539_1_167 ec51394_3539_1_290 ec51394_3539_1_280 (cse_277 ec51394_3539_1_80 cse_41 cse_107 cse_355) (cse_283 ec51394_3539_1_156 ec51394_3539_1_273 (nat_lit 1) cse_360)) (ec51394_3539_1_33 (nat_lit 1) cse_73 cse_18 (ec51394_3539_1_63 cse_99 ec51394_3539_1_268 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_73 (nat_lit 0) ec51394_3539_1_64 cse_106 cse_199 (nat_lit 0) (@Eq.refl Bool Bool.true) (cse_113 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_101 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_32 (nat_lit 0) ec51394_3539_1_77 cse_104 cse_168 cse_177) cse_293)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 20) ec51394_3539_1_60 cse_135 (Nat.add ec51394_3539_1_231 ec51394_3539_1_180) cse_73 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) cse_18) (ec51394_3539_1_74 ec51394_3539_1_10) (Nat.mul (nat_lit 2) ec51394_3539_1_78) (cse_142 ec51394_3539_1_10 cse_73 cse_59 cse_197) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_141 cse_18 ec51394_3539_1_78 (nat_lit 2) (cse_144 (nat_lit 1) cse_18 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) cse_235)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_141 ec51394_3539_1_231 ec51394_3539_1_180 Bool.false Bool.false (cse_145 cse_73 cse_79 ec51394_3539_1_103 ec51394_3539_1_188 (cse_144 ec51394_3539_1_10 cse_73 cse_59 cse_197) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP cse_141 cse_32 cse_32 ec51394_3539_1_126 ec51394_3539_1_126 cse_193 cse_193) cse_74) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul cse_141 ec51394_3539_1_171 Bool.false (nat_lit 1) (cse_145 cse_32 cse_18 ec51394_3539_1_125 ec51394_3539_1_90 (cse_144 ec51394_3539_1_37 cse_32 cse_108 cse_143) (cse_142 (nat_lit 1) cse_18 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) cse_235) cse_110))))))) (cse_280 ec51394_3539_1_484 ec51394_3539_1_473 Bool.false Bool.false (cse_279 ec51394_3539_1_481 Bool.false (nat_lit 31) (cse_278 cse_87 (cse_16 cse_78) ec51394_3539_1_355 ec51394_3539_1_458 (cse_274 ec51394_3539_1_198 cse_87 cse_234 cse_335) (cse_284 cse_7 cse_78 ec51394_3539_1_360 ec51394_3539_1_376 (cse_277 ec51394_3539_1_207 cse_7 cse_237 cse_320) (cse_277 ec51394_3539_1_239 cse_78 cse_246 cse_296)) (cse_91.2.2.2.2.1 h))) (cse_279 ec51394_3539_1_472 Bool.false (nat_lit 31) (cse_285 cse_77 cse_71 ec51394_3539_1_442 ec51394_3539_1_310 (cse_282 cse_7 cse_45 ec51394_3539_1_365 ec51394_3539_1_318 (cse_274 ec51394_3539_1_207 cse_7 cse_237 cse_320) (cse_274 ec51394_3539_1_138 cse_45 cse_166 cse_350)) (cse_277 ec51394_3539_1_123 cse_71 cse_149 cse_353) cse_3)))) (cse_280 ec51394_3539_1_477 ec51394_3539_1_503 Bool.false Bool.false (cse_279 ec51394_3539_1_475 Bool.false (nat_lit 31) (cse_278 cse_132 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_89 cse_87) ec51394_3539_1_344 ec51394_3539_1_447 (cse_274 ec51394_3539_1_179 cse_132 cse_191 cse_341) (cse_284 cse_89 cse_87 ec51394_3539_1_348 ec51394_3539_1_353 (cse_277 ec51394_3539_1_186 cse_89 cse_209 cse_338) (cse_277 ec51394_3539_1_198 cse_87 cse_234 cse_335)) (cse_139.2.2.2.2.1 cse_5_1))) (cse_280 ec51394_3539_1_485 ec51394_3539_1_441 Bool.false Bool.false (cse_279 ec51394_3539_1_483 Bool.false (nat_lit 31) (cse_278 cse_89 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_54 cse_54) ec51394_3539_1_347 ec51394_3539_1_461 (cse_274 ec51394_3539_1_186 cse_89 cse_209 cse_338) (cse_284 cse_54 cse_54 ec51394_3539_1_373 ec51394_3539_1_373 cse_306 cse_306) (cse_92.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe cse_86 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le cse_86 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) cse_129 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le cse_86 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_83) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le cse_129 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) cse_139.1 (ec51394_3539_1_59 cse_115 ec51394_3539_1_268 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_83 (nat_lit 0) ec51394_3539_1_64 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP cse_123) (cse_122 (nat_lit 1) cse_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) cse_179) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (cse_128 ec51394_3539_1_230 Bool.false Bool.false cse_288 (cse_128 ec51394_3539_1_185 Bool.false Bool.false cse_288 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev cse_123 cse_94 cse_83 ec51394_3539_1_146 ec51394_3539_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM cse_123 cse_51 cse_51 ec51394_3539_1_84 ec51394_3539_1_84 cse_181 cse_181) (cse_120 (nat_lit 1) cse_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) cse_179) cse_213))))) cse_5_1))))) (cse_279 ec51394_3539_1_437 Bool.false (nat_lit 31) (cse_286 cse_63 cse_132 ec51394_3539_1_329 ec51394_3539_1_343 (cse_274 ec51394_3539_1_159 cse_63 cse_180 cse_348) (cse_277 ec51394_3539_1_179 cse_132 cse_191 cse_341) (ec51394_3539_1_33 (nat_lit 0) cse_46 cse_129 cse_2 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 72) ec51394_3539_1_142 cse_244 (Nat.add ec51394_3539_1_494 ec51394_3539_1_488) cse_46 cse_129 ec51394_3539_1_196 (ec51394_3539_1_153 ec51394_3539_1_130) cse_312 (cse_255 ec51394_3539_1_130 cse_129 cse_218 cse_295) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.true (cse_262 ec51394_3539_1_494 ec51394_3539_1_488 Bool.true Bool.true (cse_262 ec51394_3539_1_456 ec51394_3539_1_453 Bool.true Bool.false (cse_262 ec51394_3539_1_334 ec51394_3539_1_387 Bool.true Bool.false (cse_264 cse_157 cse_129 ec51394_3539_1_212 ec51394_3539_1_216 (cse_255 ec51394_3539_1_119 cse_157 cse_188 cse_299) (cse_247 ec51394_3539_1_130 cse_129 cse_218 cse_295) cse_0) (cse_258 cse_151 cse_157 ec51394_3539_1_305 ec51394_3539_1_214 (cse_269 cse_81 cse_130 ec51394_3539_1_223 ec51394_3539_1_158 (cse_255 ec51394_3539_1_137 cse_81 cse_238 cse_253) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM cse_250 cse_126 ec51394_3539_1_158 (cse_247 (nat_lit 1) cse_126 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 72)) cse_327))) (cse_247 ec51394_3539_1_119 cse_157 cse_188 cse_299) cse_150)) (cse_262 ec51394_3539_1_340 ec51394_3539_1_379 Bool.false Bool.false (cse_265 cse_126 cse_124 ec51394_3539_1_161 ec51394_3539_1_255 (cse_255 (nat_lit 1) cse_126 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 72)) cse_327) (cse_263 cse_83 cse_83 ec51394_3539_1_170 ec51394_3539_1_170 cse_330 cse_330) cse_127) (cse_258 cse_93 cse_81 ec51394_3539_1_271 ec51394_3539_1_224 (cse_269 cse_49 cse_49 ec51394_3539_1_175 ec51394_3539_1_175 cse_324 cse_324) (cse_247 ec51394_3539_1_137 cse_81 cse_238 cse_253) cse_212))) (cse_262 ec51394_3539_1_440 ec51394_3539_1_419 Bool.false Bool.true (cse_262 ec51394_3539_1_369 ec51394_3539_1_295 Bool.false Bool.false (cse_268 ec51394_3539_1_362 Bool.false (nat_lit 1) (cse_265 cse_83 cse_94 ec51394_3539_1_168 ec51394_3539_1_285 (cse_255 ec51394_3539_1_15 cse_83 cse_137 cse_325) (cse_263 cse_51 cse_51 ec51394_3539_1_189 ec51394_3539_1_189 cse_316 cse_316) cse_213)) (cse_268 ec51394_3539_1_287 Bool.false (nat_lit 1) (cse_258 cse_46 cse_49 ec51394_3539_1_193 ec51394_3539_1_174 (cse_255 ec51394_3539_1_85 cse_46 cse_172 cse_308) (cse_247 ec51394_3539_1_32 cse_49 cse_159 cse_317) cse_176))) (cse_262 ec51394_3539_1_316 ec51394_3539_1_319 Bool.false Bool.true (cse_268 ec51394_3539_1_307 Bool.false (nat_lit 3) (cse_265 cse_51 cse_44 ec51394_3539_1_190 ec51394_3539_1_204 (cse_255 ec51394_3539_1_55 cse_51 cse_165 cse_313) (cse_247 ec51394_3539_1_104 cse_44 cse_184 cse_304) cse_175)) (cse_264 cse_64 cse_46 ec51394_3539_1_209 ec51394_3539_1_196 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_250 cse_44 ec51394_3539_1_199 (nat_lit 4) (cse_255 ec51394_3539_1_104 cse_44 cse_184 cse_304)) cse_312 cse_4))))))))))))) (@Eq.refl Bool Bool.true))

theorem _root_.ec51394_3667_1_38 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec51394_3667_1_16), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec51394_3667_1_16 s ec51394_3667_1_16 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec51394_3667_1_16

theorem _root_.ec51394_3667_1_41 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec51394_3667_1_16) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec51394_3667_1_16 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec51394_3667_1_16 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec51394_3667_1_16 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec51394_3667_1_16

theorem _root_.ec51394_3667_1_43 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec51394_3667_1_16) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec51394_3667_1_16 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec51394_3667_1_16 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec51394_3667_1_16 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec51394_3667_1_16

theorem _root_.ec51394_3667_1_46 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec51394_3667_1_16) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec51394_3667_1_16 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec51394_3667_1_16 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec51394_3667_1_16

theorem _root_.ec51394_3667_1_103 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec51394_3667_1_91 ec51394_3667_1_19) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec51394_3667_1_19) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec51394_3667_1_19) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec51394_3667_1_91 ec51394_3667_1_19 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

theorem _root_.ec51394_3667_1_118 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec51394_3667_1_16 ec51394_3667_1_110 ec51394_3667_1_16 ec51394_3667_1_110 :=
  ec51394_3667_1_38 ec51394_3667_1_110

theorem _root_.ec51394_3667_1_119 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec51394_3667_1_16 ec51394_3667_1_110 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec51394_3667_1_16 ec51394_3667_1_110) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec51394_3667_1_16 d) :=
  ec51394_3667_1_43 ec51394_3667_1_110

theorem _root_.ec51394_3667_1_120 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec51394_3667_1_16 ec51394_3667_1_110 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec51394_3667_1_16 ec51394_3667_1_110) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec51394_3667_1_16 d) :=
  ec51394_3667_1_41 ec51394_3667_1_110

theorem _root_.ec51394_3667_1_147 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec51394_3667_1_24 ec51394_3667_1_140 ec51394_3667_1_24 ec51394_3667_1_140 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40004) ec51394_3667_1_24 ec51394_3667_1_140

theorem _root_.ec51394_3667_1_149 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec51394_3667_1_24 ec51394_3667_1_140 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec51394_3667_1_24 ec51394_3667_1_140) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec51394_3667_1_24 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40004) ec51394_3667_1_24 ec51394_3667_1_140

theorem _root_.ec51394_3667_1_151 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec51394_3667_1_24 ec51394_3667_1_140 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec51394_3667_1_24 ec51394_3667_1_140) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec51394_3667_1_24 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40004) ec51394_3667_1_24 ec51394_3667_1_140

theorem _root_.ec51394_3667_1_191 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec51394_3667_1_16 ec51394_3667_1_110 ec51394_3667_1_3 ec51394_3667_1_67 :=
  ec51394_3667_1_46 ec51394_3667_1_110 ec51394_3667_1_3 ec51394_3667_1_85 ec51394_3667_1_67 ec51394_3667_1_118

theorem _root_.ec51394_3667_1_217 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec51394_3667_1_24 ec51394_3667_1_140 ec51394_3667_1_5 ec51394_3667_1_64 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40004) ec51394_3667_1_24 ec51394_3667_1_140 ec51394_3667_1_5 ec51394_3667_1_111 ec51394_3667_1_64 ec51394_3667_1_147

theorem _root_.ec51394_3667_1_243 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_3667_1_111 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40004) ec51394_3667_1_24 ec51394_3667_1_140 (Nat.add ec51394_3667_1_71 ec51394_3667_1_90) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_3667_1_111 (nat_lit 0) (ec51394_3667_1_30 ec51394_3667_1_5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec51394_3667_1_150) (ec51394_3667_1_151 ec51394_3667_1_5 ec51394_3667_1_111 ec51394_3667_1_64 ec51394_3667_1_147) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec51394_3667_1_150 ec51394_3667_1_71 ec51394_3667_1_90 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec51394_3667_1_150 ec51394_3667_1_51 Bool.true (nat_lit 9999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec51394_3667_1_150 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_3667_1_28 (nat_lit 0) ec51394_3667_1_40 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec51394_3667_1_150) (ec51394_3667_1_149 (nat_lit 1) ec51394_3667_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec51394_3667_1_217) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec51394_3667_1_150 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) ec51394_3667_1_28) ec51394_3667_1_111 ec51394_3667_1_56 ec51394_3667_1_60 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec51394_3667_1_150 ec51394_3667_1_28 ec51394_3667_1_45 (nat_lit 10000) (ec51394_3667_1_151 (nat_lit 1) ec51394_3667_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec51394_3667_1_217)) (ec51394_3667_1_149 ec51394_3667_1_5 ec51394_3667_1_111 ec51394_3667_1_64 ec51394_3667_1_147) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec51394_3667_1_111 ec51394_3667_1_28 Bool.false (nat_lit 10000) (nat_lit 0) ec51394_3667_1_103)))

set_option maxRecDepth 4000000 in
theorem fee_total (n : ℕ) : p.k * (3 * fee p n) ≤ n / p.B ^ 120 := by
  exact (let cse_0 := @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B_ge q p;
let cse_1 := @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p;
let cse_2 := OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec51394_3667_1_7 n);
let cse_3 := ec51394_3667_1_42 (ec51394_3667_1_7 n);
let cse_4 := @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p;
let cse_5 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec51394_3667_1_7 n);
let cse_6 := ec51394_3667_1_70 cse_1;
let cse_7 := ec51394_3667_1_7 cse_4;
let cse_8 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec51394_3667_1_7 n);
let cse_9 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules cse_1;
let cse_10 := (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules cse_4).1;
let cse_11 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_8;
let cse_12 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true cse_1;
let cse_13 := cse_6 ec51394_3667_1_26;
let cse_14 := cse_6 ec51394_3667_1_18;
let cse_15 := ec51394_3667_1_42 cse_7;
let cse_16 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_1;
let cse_17 := ec51394_3667_1_6 cse_13;
let cse_18 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_7;
let cse_19 := ec51394_3667_1_6 cse_14;
let cse_20 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true cse_7;
let cse_21 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_13;
let cse_22 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_14;
let cse_23 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true cse_13;
let cse_24 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true cse_14;
let cse_25 := ec51394_3667_1_48 ec51394_3667_1_28 cse_13;
let cse_26 := cse_23.2;
let cse_27 := cse_24.2;
let cse_28 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_17;
let cse_29 := ec51394_3667_1_48 (ec51394_3667_1_7 n) cse_14;
let cse_30 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_19;
let cse_31 := ec51394_3667_1_42 ec51394_3667_1_28 cse_17;
let cse_32 := cse_3 cse_17;
let cse_33 := cse_3 cse_19;
let cse_34 := (cse_12 ec51394_3667_1_18 (@Eq.refl Bool Bool.true)).2;
let cse_35 := (cse_12 ec51394_3667_1_26 (@Eq.refl Bool Bool.true)).2;
let cse_36 := OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_3667_1_111 cse_1 ec51394_3667_1_243 cse_0;
let cse_37 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_31;
let cse_38 := cse_5 cse_19;
let cse_39 := cse_3 cse_31;
let cse_40 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_32;
let cse_41 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_33;
let cse_42 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 418288) ec51394_3667_1_2 cse_21 ec51394_3667_1_63;
let cse_43 := cse_38.2.2.2.2;
let cse_44 := cse_5 cse_31;
let cse_45 := OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' cse_39;
let cse_46 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_39;
let cse_47 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule cse_25 cse_25;
let cse_48 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 418288) ec51394_3667_1_17 ec51394_3667_1_95 cse_42;
let cse_49 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_31 cse_31;
let cse_50 := @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) cse_25 cse_25;
let cse_51 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_39 cse_39;
let cse_52 := cse_3 cse_50;
let cse_53 := ec51394_3667_1_0 cse_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12));
let cse_54 := ec51394_3667_1_42 ec51394_3667_1_92 cse_52;
let cse_55 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) cse_52;
let cse_56 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_54;
let cse_57 := cse_15 cse_52;
let cse_58 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear cse_31 cse_17 Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec51394_3667_1_28 cse_17 Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one);
let cse_59 := cse_15 cse_54;
let cse_60 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) cse_57;
let cse_61 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 418288) ec51394_3667_1_37 cse_46 cse_48;
let cse_62 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80) (nat_lit 1) cse_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 80));
let cse_63 := ec51394_3667_1_23 cse_31 cse_53;
let cse_64 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_59;
let cse_65 := ec51394_3667_1_41 cse_63;
let cse_66 := ec51394_3667_1_38 cse_63;
let cse_67 := ec51394_3667_1_36 cse_63;
let cse_68 := ec51394_3667_1_43 cse_63;
let cse_69 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) cse_57 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16));
let cse_70 := (cse_20 cse_54).2.2.2.2.2;
let cse_71 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_67 ec51394_3667_1_68;
let cse_72 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 418288) ec51394_3667_1_53 cse_37 cse_61;
let cse_73 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe cse_31 cse_17 cse_58;
let cse_74 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80) ec51394_3667_1_11 cse_39 cse_62;
let cse_75 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80) ec51394_3667_1_21 cse_32 cse_74;
let cse_76 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 418288) ec51394_3667_1_65 cse_40 cse_72;
let cse_77 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 418288) ec51394_3667_1_76 ec51394_3667_1_113 cse_76;
let cse_78 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 418288) ec51394_3667_1_78 ec51394_3667_1_15 cse_77;
let cse_79 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec51394_3667_1_4 cse_59 cse_69;
let cse_80 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec51394_3667_1_20 cse_79;
let cse_81 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec51394_3667_1_20 cse_79;
let cse_82 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec51394_3667_1_20 cse_79;
let cse_83 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec51394_3667_1_20 cse_79;
let cse_84 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 418288) ec51394_3667_1_83 cse_41 cse_78;
let cse_85 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80) ec51394_3667_1_47 cse_52 cse_75;
let cse_86 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear cse_54 cse_52 Bool.false (nat_lit 3) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec51394_3667_1_92 cse_52 Bool.false (nat_lit 3) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 3)));
let cse_87 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 80) ec51394_3667_1_57 cse_85;
let cse_88 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 418288) ec51394_3667_1_93 cse_8 cse_84;
let cse_89 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 80) ec51394_3667_1_57 cse_85;
let cse_90 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 80) ec51394_3667_1_57 cse_85;
let cse_91 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 80) ec51394_3667_1_57 cse_85;
let cse_92 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 80) ec51394_3667_1_57 cse_85;
let cse_93 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul cse_89;
let cse_94 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq cse_89;
let cse_95 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_89;
let cse_96 := cse_2 cse_31 cse_17 cse_39 cse_32 cse_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' cse_32) cse_58;
let cse_97 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 418288) ec51394_3667_1_94 ec51394_3667_1_14 cse_88;
let cse_98 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 418288) ec51394_3667_1_97 ec51394_3667_1_13 cse_97;
let cse_99 := cse_68 ec51394_3667_1_3 cse_31 cse_53 cse_66;
let cse_100 := ec51394_3667_1_46 cse_63 ec51394_3667_1_3 cse_31 cse_53 cse_66;
let cse_101 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 418288) ec51394_3667_1_98 cse_30 cse_98;
let cse_102 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 418288) ec51394_3667_1_101 cse_64 cse_101;
let cse_103 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 418288) ec51394_3667_1_104 ec51394_3667_1_12 cse_102;
let cse_104 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 418288) ec51394_3667_1_106 cse_18 cse_103;
let cse_105 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 418288) ec51394_3667_1_108 cse_56 cse_104;
let cse_106 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 418288) ec51394_3667_1_109 cse_22 cse_105;
let cse_107 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 418288) ec51394_3667_1_112 cse_16 cse_106;
let cse_108 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec51394_3667_1_20 cse_79 ec51394_3667_1_4 cse_59 cse_69 cse_80;
let cse_109 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 418288) ec51394_3667_1_114 cse_28 cse_107;
let cse_110 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 418288) ec51394_3667_1_116 cse_109;
let cse_111 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 418288) ec51394_3667_1_116 cse_109;
let cse_112 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 418288) ec51394_3667_1_116 cse_109;
let cse_113 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 418288) ec51394_3667_1_116 cse_109;
let cse_114 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 418288) ec51394_3667_1_116 cse_109;
let cse_115 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul cse_113;
let cse_116 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP cse_113;
let cse_117 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_113;
let cse_118 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_113;
let cse_119 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_113;
let cse_120 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev cse_113;
let cse_121 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq cse_113;
let cse_122 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE cse_113;
let cse_123 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_113;
let cse_124 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM cse_113;
let cse_125 := cse_91 ec51394_3667_1_47 cse_52 cse_75 cse_90;
let cse_126 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE cse_67 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_31 (nat_lit 0) ec51394_3667_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM cse_67) (cse_65 ec51394_3667_1_3 cse_31 cse_53 cse_66) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_17 cse_31 (cse_26.2.2.1 (cse_9 ec51394_3667_1_26 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 80))).1) cse_73);
let cse_127 := cse_91 ec51394_3667_1_21 cse_32 cse_74 cse_125;
let cse_128 := cse_87 ec51394_3667_1_11 cse_39 cse_62 cse_127;
let cse_129 := cse_91 ec51394_3667_1_11 cse_39 cse_62 cse_127;
let cse_130 := cse_110 ec51394_3667_1_114 cse_28 cse_107 cse_114;
let cse_131 := cse_112 ec51394_3667_1_112 cse_16 cse_106 cse_130;
let cse_132 := cse_110 ec51394_3667_1_112 cse_16 cse_106 cse_130;
let cse_133 := cse_110 ec51394_3667_1_109 cse_22 cse_105 cse_132;
let cse_134 := cse_110 ec51394_3667_1_108 cse_56 cse_104 cse_133;
let cse_135 := cse_110 ec51394_3667_1_106 cse_18 cse_103 cse_134;
let cse_136 := cse_110 ec51394_3667_1_104 ec51394_3667_1_12 cse_102 cse_135;
let cse_137 := cse_110 ec51394_3667_1_101 cse_64 cse_101 cse_136;
let cse_138 := cse_110 ec51394_3667_1_98 cse_30 cse_98 cse_137;
let cse_139 := cse_110 ec51394_3667_1_97 ec51394_3667_1_13 cse_97 cse_138;
let cse_140 := cse_110 ec51394_3667_1_94 ec51394_3667_1_14 cse_88 cse_139;
let cse_141 := cse_110 ec51394_3667_1_93 cse_8 cse_84 cse_140;
let cse_142 := cse_110 ec51394_3667_1_83 cse_41 cse_78 cse_141;
let cse_143 := cse_110 ec51394_3667_1_78 ec51394_3667_1_15 cse_77 cse_142;
let cse_144 := cse_110 ec51394_3667_1_76 ec51394_3667_1_113 cse_76 cse_143;
let cse_145 := cse_110 ec51394_3667_1_65 cse_40 cse_72 cse_144;
let cse_146 := cse_110 ec51394_3667_1_53 cse_37 cse_61 cse_145;
let cse_147 := cse_110 ec51394_3667_1_37 cse_46 cse_48 cse_146;
let cse_148 := cse_110 ec51394_3667_1_17 ec51394_3667_1_95 cse_42 cse_147;
let cse_149 := cse_111 ec51394_3667_1_17 ec51394_3667_1_95 cse_42 cse_147;
let cse_150 := cse_112 ec51394_3667_1_17 ec51394_3667_1_95 cse_42 cse_147;
let cse_151 := cse_110 ec51394_3667_1_2 cse_21 ec51394_3667_1_63 cse_148;
@Classical.byContradiction (@LE.le Real Real.instLE cse_59 cse_29) fun (h : Not (@LE.le Real Real.instLE cse_59 cse_29)) ↦
  let cse_0_1 := OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe cse_59 cse_29 h;
  let cse_1_1 := OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_33 cse_59 (cse_43.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules n).1 (cse_27.2.2.1 (cse_9 ec51394_3667_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 60))).1)) cse_0_1;
  let cse_2_1 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec51394_3667_1_7 n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec51394_3667_1_7 n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) cse_52 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec51394_3667_1_7 n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_50) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le cse_52 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (cse_5 cse_50).2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12) ec51394_3667_1_16 cse_63 (ec51394_3667_1_72 ec51394_3667_1_115) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_50 (nat_lit 0) ec51394_3667_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP cse_67) (cse_68 (nat_lit 1) cse_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) cse_100) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (cse_71 ec51394_3667_1_115 Bool.false Bool.false cse_126 (cse_71 ec51394_3667_1_99 Bool.false Bool.false cse_126 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev cse_67 cse_49 cse_50 ec51394_3667_1_89 ec51394_3667_1_39 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM cse_67 cse_31 cse_31 ec51394_3667_1_55 ec51394_3667_1_55 cse_99 cse_99) (cse_65 (nat_lit 1) cse_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) cse_100) cse_47))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe cse_52 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le cse_52 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) cse_57 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((cse_20 cse_52).2.2.2.2.2.1 cse_10) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 16) ec51394_3667_1_20 cse_79 (Nat.add ec51394_3667_1_66 ec51394_3667_1_86) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_57 (nat_lit 0) (ec51394_3667_1_32 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP cse_83) (cse_81 (nat_lit 1) cse_57 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) cse_108) (nat_lit 2) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_83 ec51394_3667_1_66 ec51394_3667_1_86 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_83 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_59 (nat_lit 0) ec51394_3667_1_52 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM cse_83) (cse_82 ec51394_3667_1_4 cse_59 cse_69 cse_80) cse_1_1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq cse_83 cse_59 cse_60 ec51394_3667_1_50 ec51394_3667_1_59 (cse_81 ec51394_3667_1_4 cse_59 cse_69 cse_80) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_83 cse_57 ec51394_3667_1_44 (nat_lit 3) (cse_82 (nat_lit 1) cse_57 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) cse_108)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist cse_7 cse_54 cse_55 cse_59 cse_60 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' cse_59) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale cse_7 (nat_lit 3) cse_52 cse_57 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' cse_57)) cse_86)))))));
  let cse_3 := cse_38.1 cse_2_1 (cse_27.1 (cse_34.1 cse_36));
  let cse_4_1 := cse_44.1 cse_2_1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_17 cse_31 (cse_26.1 (cse_35.1 cse_36)) cse_73);
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 418288) ec51394_3667_1_116 cse_109 (Nat.add ec51394_3667_1_242 ec51394_3667_1_244) (cse_118 ec51394_3667_1_242 ec51394_3667_1_244 Bool.true Bool.true (cse_118 ec51394_3667_1_238 ec51394_3667_1_239 Bool.true Bool.false (cse_118 ec51394_3667_1_224 ec51394_3667_1_235 Bool.true Bool.false (cse_118 ec51394_3667_1_212 ec51394_3667_1_132 Bool.false Bool.true (cse_115 ec51394_3667_1_211 Bool.false (nat_lit 63) (cse_122 cse_18 cse_16 ec51394_3667_1_166 ec51394_3667_1_174 (cse_111 ec51394_3667_1_106 cse_18 cse_103 cse_134) cse_131 (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true cse_7 cse_1 (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k_le q p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_3667_1_85 cse_7 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec51394_3667_1_16 ec51394_3667_1_110 (Nat.add ec51394_3667_1_73 ec51394_3667_1_88) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_3667_1_85 (nat_lit 0) ec51394_3667_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec51394_3667_1_121) (ec51394_3667_1_119 ec51394_3667_1_3 ec51394_3667_1_85 ec51394_3667_1_67 ec51394_3667_1_118) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec51394_3667_1_121 ec51394_3667_1_73 ec51394_3667_1_88 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec51394_3667_1_121 ec51394_3667_1_58 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec51394_3667_1_121 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_3667_1_28 (nat_lit 0) ec51394_3667_1_39 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec51394_3667_1_121) (ec51394_3667_1_120 (nat_lit 1) ec51394_3667_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec51394_3667_1_191) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec51394_3667_1_121 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec51394_3667_1_28) ec51394_3667_1_85 ec51394_3667_1_54 ec51394_3667_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec51394_3667_1_121 ec51394_3667_1_28 ec51394_3667_1_35 (nat_lit 2) (ec51394_3667_1_119 (nat_lit 1) ec51394_3667_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec51394_3667_1_191)) (ec51394_3667_1_120 ec51394_3667_1_3 ec51394_3667_1_85 ec51394_3667_1_67 ec51394_3667_1_118) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec51394_3667_1_85 ec51394_3667_1_28 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec51394_3667_1_22 cse_4 (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k_ge q p)))))) (cse_115 ec51394_3667_1_128 Bool.true (nat_lit 32957) (cse_119 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_3667_1_28 (nat_lit 0) ec51394_3667_1_123 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM cse_113) (cse_112 (nat_lit 1) ec51394_3667_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 418288)) cse_151) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (cse_118 ec51394_3667_1_182 ec51394_3667_1_231 Bool.false Bool.false (cse_115 ec51394_3667_1_181 Bool.false (nat_lit 32957) (cse_120 ec51394_3667_1_28 ec51394_3667_1_95 ec51394_3667_1_124 ec51394_3667_1_129 (cse_111 (nat_lit 1) ec51394_3667_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 418288)) cse_151) cse_150 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec51394_3667_1_95 ec51394_3667_1_28 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo))) (cse_118 ec51394_3667_1_209 ec51394_3667_1_214 Bool.false Bool.false (cse_115 ec51394_3667_1_208 Bool.false (nat_lit 63) (cse_120 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg cse_22) cse_30 ec51394_3667_1_172 ec51394_3667_1_160 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM cse_113 cse_22 ec51394_3667_1_172 (cse_112 ec51394_3667_1_109 cse_22 cse_105 cse_132)) (cse_112 ec51394_3667_1_98 cse_30 cse_98 cse_137) cse_24.1)) (cse_115 ec51394_3667_1_213 Bool.false (nat_lit 63) (cse_121 cse_22 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 120) cse_16) ec51394_3667_1_173 ec51394_3667_1_180 (cse_111 ec51394_3667_1_109 cse_22 cse_105 cse_132) (cse_117 cse_16 ec51394_3667_1_174 (nat_lit 120) cse_131) cse_34.2.1))))) (cse_118 ec51394_3667_1_229 ec51394_3667_1_232 Bool.false Bool.false (cse_118 ec51394_3667_1_204 ec51394_3667_1_198 Bool.false Bool.false (cse_115 ec51394_3667_1_202 Bool.false (nat_lit 63) (cse_121 cse_37 cse_28 ec51394_3667_1_137 ec51394_3667_1_178 (cse_111 ec51394_3667_1_53 cse_37 cse_61 cse_145) (cse_112 ec51394_3667_1_114 cse_28 cse_107 cse_114) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true cse_31 cse_17 cse_58))) (cse_115 ec51394_3667_1_195 Bool.false (nat_lit 63) (cse_121 cse_28 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg cse_21) ec51394_3667_1_177 ec51394_3667_1_126 (cse_111 ec51394_3667_1_114 cse_28 cse_107 cse_114) (cse_111 ec51394_3667_1_2 cse_21 ec51394_3667_1_63 cse_148) cse_23.1))) (cse_118 ec51394_3667_1_199 ec51394_3667_1_227 Bool.false Bool.false (cse_115 ec51394_3667_1_194 Bool.false (nat_lit 63) (cse_120 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 160) cse_16) cse_21 ec51394_3667_1_179 ec51394_3667_1_125 (cse_123 cse_16 ec51394_3667_1_175 (nat_lit 160) (cse_111 ec51394_3667_1_112 cse_16 cse_106 cse_130)) (cse_112 ec51394_3667_1_2 cse_21 ec51394_3667_1_63 cse_148) cse_35.2.1)) (cse_118 ec51394_3667_1_185 ec51394_3667_1_190 Bool.false Bool.false (cse_115 ec51394_3667_1_183 Bool.false (nat_lit 63) (cse_120 cse_40 cse_46 ec51394_3667_1_142 ec51394_3667_1_133 (cse_111 ec51394_3667_1_65 cse_40 cse_72 cse_144) (cse_112 ec51394_3667_1_37 cse_46 cse_48 cse_146) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true cse_39 cse_32 cse_96))) (cse_115 ec51394_3667_1_188 Bool.false (nat_lit 2495) (cse_120 ec51394_3667_1_15 ec51394_3667_1_113 ec51394_3667_1_145 ec51394_3667_1_144 (cse_111 ec51394_3667_1_78 ec51394_3667_1_15 cse_77 cse_142) (cse_112 ec51394_3667_1_76 ec51394_3667_1_113 cse_76 cse_143) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec51394_3667_1_111 Bool.false (nat_lit 10000) (nat_lit 1) ec51394_3667_1_103))))))) (cse_118 ec51394_3667_1_240 ec51394_3667_1_241 Bool.false Bool.true (cse_118 ec51394_3667_1_230 ec51394_3667_1_236 Bool.false Bool.false (cse_118 ec51394_3667_1_223 ec51394_3667_1_189 Bool.false Bool.false (cse_115 ec51394_3667_1_221 Bool.false (nat_lit 2495) (cse_120 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec51394_3667_1_27 ec51394_3667_1_13) ec51394_3667_1_15 ec51394_3667_1_200 ec51394_3667_1_146 (cse_124 ec51394_3667_1_27 ec51394_3667_1_13 ec51394_3667_1_159 ec51394_3667_1_157 (cse_123 ec51394_3667_1_14 ec51394_3667_1_155 (nat_lit 4) (cse_111 ec51394_3667_1_94 ec51394_3667_1_14 cse_88 cse_139)) (cse_111 ec51394_3667_1_97 ec51394_3667_1_13 cse_97 cse_138)) (cse_112 ec51394_3667_1_78 ec51394_3667_1_15 cse_77 cse_142) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)))) (cse_115 ec51394_3667_1_186 Bool.false (nat_lit 9983) (cse_120 ec51394_3667_1_95 ec51394_3667_1_14 ec51394_3667_1_130 ec51394_3667_1_156 cse_149 (cse_112 ec51394_3667_1_94 ec51394_3667_1_14 cse_88 cse_139) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)))) (cse_118 ec51394_3667_1_207 ec51394_3667_1_228 Bool.false Bool.false (cse_115 ec51394_3667_1_206 Bool.false (nat_lit 2495) (cse_120 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec51394_3667_1_12) ec51394_3667_1_13 ec51394_3667_1_169 ec51394_3667_1_158 (cse_123 ec51394_3667_1_12 ec51394_3667_1_164 (nat_lit 4) (cse_111 ec51394_3667_1_104 ec51394_3667_1_12 cse_102 cse_135)) (cse_112 ec51394_3667_1_97 ec51394_3667_1_13 cse_97 cse_138) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 625) (nat_lit 4) (nat_lit 5) (@Eq.refl Bool Bool.true)))) (cse_118 ec51394_3667_1_193 ec51394_3667_1_205 Bool.false Bool.false (cse_115 ec51394_3667_1_192 Bool.false (nat_lit 38) (cse_122 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec51394_3667_1_95) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec51394_3667_1_12) ec51394_3667_1_136 ec51394_3667_1_167 (cse_123 ec51394_3667_1_95 ec51394_3667_1_130 (nat_lit 594) cse_149) (cse_117 ec51394_3667_1_12 ec51394_3667_1_165 (nat_lit 256) (cse_112 ec51394_3667_1_104 ec51394_3667_1_12 cse_102 cse_135)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)).1)) (cse_115 ec51394_3667_1_203 Bool.false (nat_lit 2495) (cse_122 ec51394_3667_1_113 cse_16 ec51394_3667_1_143 ec51394_3667_1_174 (cse_111 ec51394_3667_1_76 ec51394_3667_1_113 cse_76 cse_143) cse_131 (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec51394_3667_1_111 cse_1 cse_0 ec51394_3667_1_243)))))) (cse_118 ec51394_3667_1_234 ec51394_3667_1_237 Bool.false Bool.true (cse_118 ec51394_3667_1_226 ec51394_3667_1_216 Bool.false Bool.false (cse_115 ec51394_3667_1_225 Bool.false (nat_lit 63) (cse_121 cse_64 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_18 cse_56) ec51394_3667_1_162 ec51394_3667_1_210 (cse_111 ec51394_3667_1_101 cse_64 cse_101 cse_136) (cse_116 cse_18 cse_56 ec51394_3667_1_168 ec51394_3667_1_171 (cse_112 ec51394_3667_1_106 cse_18 cse_103 cse_134) (cse_112 ec51394_3667_1_108 cse_56 cse_104 cse_133)) (cse_70.2.2.2.2.2.1 cse_1_1))) (cse_115 ec51394_3667_1_215 Bool.false (nat_lit 63) (cse_121 cse_46 (cse_11 cse_37) ec51394_3667_1_134 ec51394_3667_1_187 (cse_111 ec51394_3667_1_37 cse_46 cse_48 cse_146) (cse_116 cse_8 cse_37 ec51394_3667_1_154 ec51394_3667_1_138 (cse_112 ec51394_3667_1_93 cse_8 cse_84 cse_140) (cse_112 ec51394_3667_1_53 cse_37 cse_61 cse_145)) (cse_44.2.2.2.2.2.2.2.2.2.2.1 cse_4_1)))) (cse_118 ec51394_3667_1_201 ec51394_3667_1_233 Bool.true Bool.false (cse_115 ec51394_3667_1_196 Bool.true (nat_lit 63) (cse_119 cse_41 cse_64 ec51394_3667_1_152 ec51394_3667_1_163 (cse_111 ec51394_3667_1_83 cse_41 cse_78 cse_141) (cse_112 ec51394_3667_1_101 cse_64 cse_101 cse_136) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true cse_33 cse_59 cse_0_1 cse_3))) (cse_118 ec51394_3667_1_222 ec51394_3667_1_219 Bool.false Bool.false (cse_115 ec51394_3667_1_220 Bool.false (nat_lit 63) (cse_120 (cse_11 cse_30) cse_41 ec51394_3667_1_197 ec51394_3667_1_148 (cse_124 cse_8 cse_30 ec51394_3667_1_153 ec51394_3667_1_161 (cse_111 ec51394_3667_1_93 cse_8 cse_84 cse_140) (cse_111 ec51394_3667_1_98 cse_30 cse_98 cse_137)) (cse_112 ec51394_3667_1_83 cse_41 cse_78 cse_141) (cse_43.2.2.2.2.2.2.1 cse_3))) (cse_115 ec51394_3667_1_218 Bool.false (nat_lit 63) (cse_122 cse_56 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_40 ec51394_3667_1_96) ec51394_3667_1_170 ec51394_3667_1_184 (cse_111 ec51394_3667_1_108 cse_56 cse_104 cse_133) (cse_116 cse_40 ec51394_3667_1_96 ec51394_3667_1_141 ec51394_3667_1_135 (cse_112 ec51394_3667_1_65 cse_40 cse_72 cse_144) (cse_117 ec51394_3667_1_95 ec51394_3667_1_129 (nat_lit 3) cse_150)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.true Bool.false Bool.false (nat_lit 0) (nat_lit 3) cse_54 cse_32 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe cse_54 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le cse_54 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) cse_59 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (cse_70.1 cse_10) cse_1_1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 80) ec51394_3667_1_57 cse_85 (Nat.add ec51394_3667_1_176 ec51394_3667_1_139) cse_54 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) cse_32) (ec51394_3667_1_61 (nat_lit 1)) (Nat.mul (nat_lit 8) ec51394_3667_1_77) (cse_87 (nat_lit 1) cse_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 80)) cse_129) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_89 cse_32 ec51394_3667_1_77 (nat_lit 8) (cse_92 ec51394_3667_1_21 cse_32 cse_74 cse_125)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.true (cse_95 ec51394_3667_1_176 ec51394_3667_1_139 Bool.false Bool.true (cse_95 ec51394_3667_1_105 ec51394_3667_1_131 Bool.false Bool.false (cse_94 cse_54 cse_55 ec51394_3667_1_69 ec51394_3667_1_87 (cse_92 (nat_lit 1) cse_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 80)) cse_129) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_89 cse_52 ec51394_3667_1_81 (nat_lit 3) (cse_87 ec51394_3667_1_47 cse_52 cse_75 cse_90)) cse_86) (cse_93 ec51394_3667_1_127 Bool.false (nat_lit 2) (cse_94 cse_52 cse_51 ec51394_3667_1_82 ec51394_3667_1_100 (cse_92 ec51394_3667_1_47 cse_52 cse_75 cse_90) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP cse_89 cse_39 cse_39 ec51394_3667_1_75 ec51394_3667_1_75 cse_128 cse_128) (cse_2 cse_50 cse_49 cse_52 cse_51 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' cse_52) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.add (ec51394_3667_1_7 n) cse_31 cse_31 cse_39 cse_39 cse_45 cse_45) cse_47)))) (cse_95 ec51394_3667_1_107 ec51394_3667_1_84 Bool.false Bool.true (cse_93 ec51394_3667_1_102 Bool.false (nat_lit 7) (cse_94 cse_39 cse_32 ec51394_3667_1_74 ec51394_3667_1_79 (cse_92 ec51394_3667_1_11 cse_39 cse_62 cse_127) (cse_87 ec51394_3667_1_21 cse_32 cse_74 cse_125) cse_96)) (cse_93 ec51394_3667_1_80 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_89 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_39 (nat_lit 0) ec51394_3667_1_75 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM cse_89) cse_128 cse_4_1))))))))))))) (@Eq.refl Bool Bool.true))

theorem allowance_mono : Monotone (allowance p) :=
  fun _ _ h => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (step_nonneg _)

theorem allowance_succ (d : ℕ) : allowance p (d + 1) = allowance p d + step p := by
  simp [allowance, add_mul]

variable {n : ℕ} {E R : Type} [Ring R]

namespace Width

variable {p} {x y : Sig n E (R × R)} {a b : ℕ}

theorem mono (hx : Width p x a) (hab : a ≤ b) : Width p x b := by
  have e := allowance_mono p hab
  exact fun i j => ⟨(hx i j).1.mono e, (hx i j).2.mono e⟩

theorem start (h : Room p) (hx : Narrow x (Real.log p.B)) : Width p x 1 := by
  have e : Real.log p.B ≤ allowance p 1 := by simpa [allowance] using h.log
  exact fun i j => ⟨(hx i j).1.mono e, (hx i j).2.mono e⟩

theorem finish (hx : Width p x (10 * p.k)) : Narrow x (p.k * Real.log p.B ^ 4) := by
  have e : allowance p (10 * p.k) = p.k * Real.log p.B ^ 4 := by
    unfold allowance step
    push_cast
    ring
  rwa [← e]

theorem scramble (hx : Width p x a) (π : E → Equiv.Perm (Fin n)) :
    Width p (scramble π x) a :=
  fun i j => hx ((π j).symm i) j

theorem mul (hx : Width p x a) (hy : Width p y b) :
    Width p (x * y) (a + b) := by
  have e : allowance p (a + b) = allowance p a + allowance p b := by simp [allowance, add_mul]
  intro i j
  rw [e]
  exact ⟨(hx i j).1.mul (hy i j).1, (hx i j).2.mul (hy i j).2⟩

theorem sum {ι : Type} {s : Finset ι} {f : ι → Sig n E (R × R)}
    (hf : ∀ k ∈ s, Width p (f k) a) (hs : s.card ≤ Real.exp (step p)) :
    Width p (∑ k ∈ s, f k) (a + 1) := by
  intro i j
  simp only [allowance_succ, Finset.sum_apply, Prod.fst_sum, Prod.snd_sum]
  exact ⟨.sum_of_card (fun k hk => (hf k hk i j).1) hs,
    .sum_of_card (fun k hk => (hf k hk i j).2) hs⟩

end Width
end

open Birth

variable {q : ℕ} {p : Params q} {K : Type} [Field K]
variable {n : ℕ} {E : Type} {S T : State}

/-! ### Split rules on vectors -/

/-! ### One branch -/

variable {W : Walls p} {d : ℕ}

/-- A sum over bins adds one unit of log width. -/
theorem Room.sum (h : Room p) {s : Finset p.Bin} {x : p.Bin → Sig n E (Duo K)}
    (hx : ∀ i, Width p (x i) d) :
    Width p (∑ i ∈ s, x i) (d + 1) :=
  .sum (fun i _ => hx i)
    ((Nat.cast_le.mpr (Finset.card_le_univ _)).trans h.bins)

/-- One fee suffices to reach the filtered output of a branch.
At stage `d+1`, inputs have widths at most `2` and `10d`, in step units.
The factor packets have widths `3` and `10d+1`, the packets of
their product `10d+5`, and the branch output `10d+8`. -/
theorem Toolkit.branch (tk : Toolkit K W) (hd : d < p.k)
    {X Y : Sig n S.E (Duo K)} {U : Cell} (hU : p.Kcom ≤ U)
    (hX : Held S.view U X) (hY : Held S.view p.Kup Y)
    (wX : Width p X 2) (wY : Width p Y (10 * d)) :
    Can S (fee p n) fun T f (z : T.E → Vec K n) =>
      Width p (Function.swap z) (10 * d + 8) ∧
      ∃ b : Branch p n T.E (Duo K),
        b.Valid T.view W U (pull f X) (pull f Y) ∧
        b.out (d + 1) = Function.swap z ∧ BranchNarrow b (target p) := by
  -- Split the factors.
  refine ((tk.fan hX wX (by omega)).prod (tk.fan hY wY (by omega))).thenDo ?_
  intro T f xy hxy
  obtain ⟨hx, hy⟩ := hxy T (.id T)
  -- Split each product.
  have prod (ij : p.Bin × p.Bin) := tk.fan
    (((hx.held ij.1).mono (hU.trans le_sup_left)).mul
      ((hy.held ij.2).mono (p.Kcom_le_Kup.trans le_sup_left)))
    (((hx.width ij.1).mul (hy.width ij.2)).mono
      (show _ ≤ 10 * d + 4 by omega))
    (by omega)
  -- Assemble the branch; return the retained sum.
  refine ((Can.pi prod).mono ?_).map
    (fun _ w => ∑ i, ∑ j, ∑ l ∈ retained (d + 1) i j, w (i, j) l) ?_
  · simpa using fee_branch p n
  intro T' g z hz
  obtain ⟨hx', hy'⟩ := hxy T' g
  let b : Branch p n T'.E (Duo K) :=
    ⟨packet (fun e => (xy (g e)).1), packet (fun e => (xy (g e)).2),
      fun i j => packet (fun e => z e (i, j))⟩
  have v : b.Valid T'.view W U (pull (f.trans g) X) (pull (f.trans g) Y) :=
    ⟨hx'.total, hy'.total, fun i j => (hz (i, j)).total,
      hx'.held, hy'.held, fun i j => (hz (i, j)).held⟩
  have out : b.out (d + 1) = Function.swap
      (fun e => ∑ i, ∑ j, ∑ l ∈ retained (d + 1) i j, z e (i, j) l) := by
    funext k e
    simp [b, Branch.out, packet, Function.swap]
  refine ⟨?_, b, v, out, ?_, ?_⟩
  · rw [← out, Branch.out]
    exact tk.room.sum fun i => tk.room.sum fun j => tk.room.sum (hz (i, j)).width
  · exact fun i => ((hx'.width i).mono (by omega)).finish
  · exact fun j => ((hy'.width j).mono (by omega)).finish

/-! ### Two-branch step and iteration

The loop invariant alternates between two types of prefixes:
`CanRun s d` after a gap split at stage `d`, and
`CanEnd s d` after following that by a fork (stage `d+1`).

After a gap split we keep as live variables the initial lower packet `a`
and the latest upper packet `v`. After a fork, `a` and its output.
All other packets needed for the certificate can be quantified
existentially. Thus we do not have to relate internal variables of the
computation between different states.
-/

namespace Toolkit
variable {s : Setup p S.view n (Duo K)}

theorem start (tk : Toolkit K s.walls) (w : Width p s.Y 1) :
    CanRun s 1 := by
  refine ((tk.gap s.held_b (w.scramble _) (by have := p.k_pos; omega)).mono ?_).map
    (fun _ z => (z.2, z.1)) ?_
  · push_cast
    linarith [fee_nonneg p n]
  · rintro T f z ⟨hz, w₁, w₂⟩
    exact ⟨w₂, w₁.mono (by decide), _, .start hz⟩

theorem fork (tk : Toolkit K s.walls) (w : Width p s.Y 1) (hd : d < p.k)
    (h : CanRun s d) : CanEnd s d := by
  refine Can.bind h (2 * fee p n) le_rfl ?_
  intro T f av hav
  obtain ⟨wa, wv, _, hr⟩ := hav T (.id T)
  let t := later s f
  have wy : Width p t.Y 1 := fun i e => w i (f e)
  have hc : T.center.HoldsOn p.Kup t.ctrl⁻¹ :=
    fun z hz => t.hctrl_inv z (p.Kup_le_S hz)
  -- Run both branches, and compute the difference.
  have first := tk.branch hd p.Kcom_le_Kin t.hY
    (hr.held.scramble hc) (wy.mono (by decide)) (wv.scramble _)
  have second := tk.branch hd p.Kcom_le_Kdown hr.initial.held_down hr.held wa wv
  rw [two_mul]
  refine (first.prod second).map
    (fun e z => ((av e).1, fun i => z.1 ((t.ctrl e).symm i) - z.2 i)) ?_
  rintro U g z ⟨⟨w₁, b₁, h₁, e₁, n₁⟩, w₂, b₂, h₂, e₂, n₂⟩
  obtain ⟨wa', -, u, hr'⟩ := hav U g
  let π := (later s (f.trans g)).ctrl
  refine ⟨wa', (w₁.scramble π).sub_q846 w₂ tk.room, u, _, ⟨b₁, b₂⟩, hr', ⟨h₁, h₂⟩, ?_, n₁, n₂⟩
  change scramble π (b₁.out _) - b₂.out _ = _
  rw [e₁, e₂]
  rfl

theorem split_raw (tk : Toolkit K s.walls) (hd : d < p.k)
    (h : CanEnd s d) : CanRun s (d + 1) := by
  refine Can.bind h (fee p n) (by push_cast; exact le_of_eq (by ring)) ?_
  intro T f ar har
  obtain ⟨-, wr, _, _, _, -, hb, e, -⟩ := har T (.id T)
  have held : Held T.view p.Kcom (vec₂ ar) := e ▸ hb.held_raw (d + 1)
  refine (tk.gap held wr (by omega)).map (fun t z => ((ar t).1, z.1)) ?_
  rintro U g z ⟨hz, w, -⟩
  obtain ⟨wa, -, u, v, b, hr, hb', e', -⟩ := har U g
  refine ⟨wa, w.mono (by omega), u, .step (a' := vec₂ z) hr hb' ?_⟩
  rw [e']
  exact hz

theorem run (tk : Toolkit K s.walls) (w : Width p s.Y 1) (ld : 1 ≤ d) (hd : d ≤ p.k) :
    CanRun s d := by
  induction d, ld using Nat.le_induction with
  | base => exact tk.start w
  | succ d _ ih => exact tk.split_raw hd (tk.fork w hd (ih (by omega)))

end Toolkit
end Build

open Build Birth

theorem _root_.ec51394_17079_1_50 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec51394_17079_1_34 ec51394_17079_1_11) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec51394_17079_1_11) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec51394_17079_1_11) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec51394_17079_1_34 ec51394_17079_1_11 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

theorem _root_.ec51394_17079_1_77 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec51394_17079_1_10 ec51394_17079_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec51394_17079_1_10 ec51394_17079_1_69) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec51394_17079_1_10 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40004) ec51394_17079_1_10 ec51394_17079_1_69

theorem _root_.ec51394_17079_1_78 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec51394_17079_1_10 ec51394_17079_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec51394_17079_1_10 ec51394_17079_1_69) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec51394_17079_1_10 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40004) ec51394_17079_1_10 ec51394_17079_1_69

theorem _root_.ec51394_17079_1_79 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec51394_17079_1_10 ec51394_17079_1_69 ec51394_17079_1_10 ec51394_17079_1_69 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40004) ec51394_17079_1_10 ec51394_17079_1_69

theorem _root_.ec51394_17079_1_99 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec51394_17079_1_10 ec51394_17079_1_69 ec51394_17079_1_3 ec51394_17079_1_25 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40004) ec51394_17079_1_10 ec51394_17079_1_69 ec51394_17079_1_3 ec51394_17079_1_63 ec51394_17079_1_25 ec51394_17079_1_79

theorem _root_.ec51394_17079_1_104 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_17079_1_63 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40004) ec51394_17079_1_10 ec51394_17079_1_69 (Nat.add ec51394_17079_1_28 ec51394_17079_1_32) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_17079_1_63 (nat_lit 0) (ec51394_17079_1_13 ec51394_17079_1_3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec51394_17079_1_75) (ec51394_17079_1_77 ec51394_17079_1_3 ec51394_17079_1_63 ec51394_17079_1_25 ec51394_17079_1_79) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec51394_17079_1_75 ec51394_17079_1_28 ec51394_17079_1_32 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec51394_17079_1_75 ec51394_17079_1_22 Bool.true (nat_lit 9999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec51394_17079_1_75 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_17079_1_14 (nat_lit 0) ec51394_17079_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec51394_17079_1_75) (ec51394_17079_1_78 (nat_lit 1) ec51394_17079_1_14 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec51394_17079_1_99) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec51394_17079_1_75 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) ec51394_17079_1_14) ec51394_17079_1_63 ec51394_17079_1_23 ec51394_17079_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec51394_17079_1_75 ec51394_17079_1_14 ec51394_17079_1_17 (nat_lit 10000) (ec51394_17079_1_77 (nat_lit 1) ec51394_17079_1_14 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec51394_17079_1_99)) (ec51394_17079_1_78 ec51394_17079_1_3 ec51394_17079_1_63 ec51394_17079_1_25 ec51394_17079_1_79) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec51394_17079_1_63 ec51394_17079_1_14 Bool.false (nat_lit 10000) (nat_lit 0) ec51394_17079_1_50)))

set_option maxRecDepth 4000000 in
/-- For large pulse scale (depending on the number field only),
we build a pulse on top of any state with the required input data. -/
theorem construct_q846_oai (split : Fan.SplittingThm) : Construction := by
  intro K _ _
  obtain ⟨C, splitK⟩ := split K
  refine ⟨max C (Real.exp (10 ^ 8)), ?_⟩
  intro q p hp n S ctrl Y hc hy wy
  have hr : Room p := (Real.le_log_iff_exp_le p.B_pos).mpr ((le_max_right ..).trans hp)
  have hB : C ≤ p.B := (le_max_left ..).trans hp
  have hW : C ≤ p.W := hB.trans (by 
                                      exact (by rename_i ec_h0 ec_h1; exact (let cse_0 := @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B_ge q p;
let cse_1 := @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p;
let cse_2 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_1;
let cse_3 := ec51394_17079_1_27 cse_1 ec51394_17079_1_9;
let cse_4 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_3;
let cse_5 := (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true cse_1 ec51394_17079_1_9 (@Eq.refl Bool Bool.true)).2;
let cse_6 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49350640) ec51394_17079_1_29 cse_4 ec51394_17079_1_94;
let cse_7 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49350640) ec51394_17079_1_30 cse_2 cse_6;
let cse_8 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49350640) ec51394_17079_1_31 ec51394_17079_1_67 cse_7;
let cse_9 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 49350640) ec51394_17079_1_33 cse_8;
let cse_10 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 49350640) ec51394_17079_1_33 cse_8;
let cse_11 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 49350640) ec51394_17079_1_33 cse_8;
let cse_12 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 49350640) ec51394_17079_1_33 cse_8;
let cse_13 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 49350640) ec51394_17079_1_33 cse_8;
let cse_14 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_9;
let cse_15 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_9;
let cse_16 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_9;
let cse_17 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE cse_9;
let cse_18 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev cse_9;
let cse_19 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul cse_9;
let cse_20 := cse_12 ec51394_17079_1_31 ec51394_17079_1_67 cse_7 cse_10;
let cse_21 := cse_12 ec51394_17079_1_30 cse_2 cse_6 cse_20;
let cse_22 := cse_13 ec51394_17079_1_30 cse_2 cse_6 cse_20;
let cse_23 := cse_12 ec51394_17079_1_29 cse_4 ec51394_17079_1_94 cse_21;
let cse_24 := cse_12 ec51394_17079_1_26 ec51394_17079_1_8 ec51394_17079_1_91 cse_23;
let cse_25 := cse_11 ec51394_17079_1_21 ec51394_17079_1_40 ec51394_17079_1_68 cse_24;
let cse_26 := cse_12 ec51394_17079_1_21 ec51394_17079_1_40 ec51394_17079_1_68 cse_24;
let cse_27 := cse_12 ec51394_17079_1_19 ec51394_17079_1_6 ec51394_17079_1_53 cse_26;
let cse_28 := cse_12 ec51394_17079_1_12 ec51394_17079_1_7 ec51394_17079_1_35 cse_27;
let cse_29 := cse_12 ec51394_17079_1_1 ec51394_17079_1_14 ec51394_17079_1_24 cse_28;
@Classical.byContradiction (@LE.le Real (@Preorder.toLE Real Real.instPreorder) cse_1 cse_3) fun (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) cse_1 cse_3)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 49350640) ec51394_17079_1_33 cse_8 (Nat.add ec51394_17079_1_102 ec51394_17079_1_103) (cse_15 ec51394_17079_1_102 ec51394_17079_1_103 Bool.true Bool.false (cse_15 ec51394_17079_1_95 ec51394_17079_1_100 Bool.true Bool.false (cse_15 ec51394_17079_1_87 ec51394_17079_1_49 Bool.true Bool.true (cse_19 ec51394_17079_1_85 Bool.true (nat_lit 63) (cse_16 cse_4 cse_2 ec51394_17079_1_59 ec51394_17079_1_62 (cse_11 ec51394_17079_1_29 cse_4 ec51394_17079_1_94 cse_21) cse_22 (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true cse_3 cse_1 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe cse_1 cse_3 h) (cse_5.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_17079_1_63 cse_1 ec51394_17079_1_104 cse_0))))) (cse_19 ec51394_17079_1_44 Bool.true (nat_lit 4249149) (cse_16 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec51394_17079_1_14 (nat_lit 0) ec51394_17079_1_41 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM cse_9) (cse_13 ec51394_17079_1_1 ec51394_17079_1_14 ec51394_17079_1_24 cse_28) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (cse_15 ec51394_17079_1_73 ec51394_17079_1_96 Bool.false Bool.false (cse_19 ec51394_17079_1_70 Bool.false (nat_lit 4249149) (cse_18 ec51394_17079_1_14 ec51394_17079_1_40 ec51394_17079_1_42 ec51394_17079_1_52 (cse_11 ec51394_17079_1_1 ec51394_17079_1_14 ec51394_17079_1_24 cse_28) (cse_13 ec51394_17079_1_21 ec51394_17079_1_40 ec51394_17079_1_68 cse_24) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec51394_17079_1_40 ec51394_17079_1_14 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo))) (cse_15 ec51394_17079_1_89 ec51394_17079_1_81 Bool.false Bool.false (cse_19 ec51394_17079_1_86 Bool.false (nat_lit 63) (cse_18 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5000) cse_2) cse_4 ec51394_17079_1_65 ec51394_17079_1_57 (cse_14 cse_2 ec51394_17079_1_61 (nat_lit 5000) (cse_11 ec51394_17079_1_30 cse_2 cse_6 cse_20)) (cse_13 ec51394_17079_1_29 cse_4 ec51394_17079_1_94 cse_21) cse_5.2.1)) (cse_19 ec51394_17079_1_76 Bool.false (nat_lit 319935) (cse_18 ec51394_17079_1_5 ec51394_17079_1_67 ec51394_17079_1_38 ec51394_17079_1_66 (cse_11 (nat_lit 1) ec51394_17079_1_5 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 49350640)) cse_29) (cse_13 ec51394_17079_1_31 ec51394_17079_1_67 cse_7 cse_10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec51394_17079_1_63 Bool.false (nat_lit 10000) (nat_lit 1) ec51394_17079_1_50)))))) (cse_15 ec51394_17079_1_97 ec51394_17079_1_101 Bool.false Bool.false (cse_15 ec51394_17079_1_93 ec51394_17079_1_74 Bool.false Bool.false (cse_19 ec51394_17079_1_92 Bool.false (nat_lit 319935) (cse_18 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec51394_17079_1_15 ec51394_17079_1_6) ec51394_17079_1_5 ec51394_17079_1_72 ec51394_17079_1_39 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM cse_9 ec51394_17079_1_15 ec51394_17079_1_6 ec51394_17079_1_46 ec51394_17079_1_47 (cse_14 ec51394_17079_1_7 ec51394_17079_1_43 (nat_lit 4) (cse_11 ec51394_17079_1_12 ec51394_17079_1_7 ec51394_17079_1_35 cse_27)) (cse_11 ec51394_17079_1_19 ec51394_17079_1_6 ec51394_17079_1_53 cse_26)) (cse_13 (nat_lit 1) ec51394_17079_1_5 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 49350640)) cse_29) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)))) (cse_19 ec51394_17079_1_71 Bool.false (nat_lit 1279743) (cse_18 ec51394_17079_1_40 ec51394_17079_1_7 ec51394_17079_1_51 ec51394_17079_1_45 cse_25 (cse_13 ec51394_17079_1_12 ec51394_17079_1_7 ec51394_17079_1_35 cse_27) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)))) (cse_15 ec51394_17079_1_82 ec51394_17079_1_98 Bool.false Bool.false (cse_19 ec51394_17079_1_80 Bool.false (nat_lit 319935) (cse_18 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec51394_17079_1_8) ec51394_17079_1_6 ec51394_17079_1_60 ec51394_17079_1_48 (cse_14 ec51394_17079_1_8 ec51394_17079_1_56 (nat_lit 4) (cse_11 ec51394_17079_1_26 ec51394_17079_1_8 ec51394_17079_1_91 cse_23)) (cse_13 ec51394_17079_1_19 ec51394_17079_1_6 ec51394_17079_1_53 cse_26) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 625) (nat_lit 4) (nat_lit 5) (@Eq.refl Bool Bool.true)))) (cse_15 ec51394_17079_1_84 ec51394_17079_1_90 Bool.false Bool.false (cse_19 ec51394_17079_1_83 Bool.false (nat_lit 4998) (cse_17 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec51394_17079_1_40) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec51394_17079_1_8) ec51394_17079_1_54 ec51394_17079_1_58 (cse_14 ec51394_17079_1_40 ec51394_17079_1_51 (nat_lit 594) cse_25) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_9 ec51394_17079_1_8 ec51394_17079_1_55 (nat_lit 256) (cse_13 ec51394_17079_1_26 ec51394_17079_1_8 ec51394_17079_1_91 cse_23)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)).1)) (cse_19 ec51394_17079_1_88 Bool.false (nat_lit 319935) (cse_17 ec51394_17079_1_67 cse_2 ec51394_17079_1_64 ec51394_17079_1_62 (cse_11 ec51394_17079_1_31 ec51394_17079_1_67 cse_7 cse_10) cse_22 (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec51394_17079_1_63 cse_1 cse_0 ec51394_17079_1_104))))))) (@Eq.refl Bool Bool.true))))
  obtain ⟨W, tk⟩ := toolkit_q846 hr (splitK _ hW) (splitK _ hB)
  let s : Setup p S.view n (Duo K) := ⟨W, ctrl, Y, hc, hy⟩
  have w : Width p s.Y 1 := .start hr wy
  let d := p.k - 1
  have hk := p.k_ge
  have hd : d < p.k := by omega
  have de : d + 1 = p.k := by omega
  -- Through degree k−1; then a final multiplication.
  have run : CanRun s d := Toolkit.run tk w (by omega) hd.le
  have ending : CanEnd s d := Toolkit.fork tk w hd run
  obtain ⟨T, f, hf, ar, har⟩ := ending
  obtain ⟨-, wr, u, v, b, run', hb, e, n₁, n₂⟩ := har T (.id T)
  refine ⟨T, f, hf.mono ?_, later s f, rfl, rfl, b, ⟨u, _, v, run', hb⟩, ?_, n₁, n₂⟩
  · refine le_trans ?_ (fee_total p n)
    rw [← de]
    push_cast
    linarith only [fee_nonneg p n]
  · rw [de] at e
    rw [← e] at wr
    exact (wr.mono (by omega)).finish

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.construct_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.construct_q846_oai
