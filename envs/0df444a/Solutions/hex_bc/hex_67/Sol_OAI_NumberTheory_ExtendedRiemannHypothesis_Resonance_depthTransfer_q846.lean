-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.depthTransfer_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T16:50:09.229495+00:00
-- url     : https://prove2.me/submissions/e9aa9688-b20c-4177-9240-bd0c9b95b0b6

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Algebra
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
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Function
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
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.FieldTheory.Finite.Basic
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
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Lipschitz
import Definitions.hex_c6.hex_3d.Def_OAIQ846ER039
import Definitions.hex_3f.hex_54.Def_OAIQ846ER042
import Definitions.hex_ca.hex_60.Def_OAIQ846ER043
import Theorems.hex_1e.hex_50.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Params_Kin_slope_q846
import Theorems.hex_4a.hex_b3.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Tangent_Context_slope_tight_q846
import Theorems.hex_5e.hex_86.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Tangent_Ready_action_q846
import Theorems.hex_72.hex_28.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Tangent_Tight_action_q846
import Theorems.hex_05.hex_3b.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Tangent_goal_bound_q846
import Theorems.hex_db.hex_ad.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Tangent_multiply_q846
import Theorems.hex_96.hex_02.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Tangent_zone_band_q846
import Theorems.hex_69.hex_c0.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Tangent_zone_buffer_q846
import Theorems.hex_32.hex_24.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Tangent_zone_pos_q846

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
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Reflection_Probes_Depth
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Depth calculus for radial probes

Interface to the depth rules of ERH, ch. 14 (radial probes),
Definition `t:probe-def`. We expose an *algebra model* rather than a
derivation language:

* Splitting is internal to this algebra; no need to keep track of
  successive algebra extensions.
* We require splits only of genuine signals. This suffices here.
* A depth bound passed to the API can be an arbitrary function (not
  necessarily PL or nonnegative). In the semantics we implement,
  realizing `Has x f` to precision ε uses a PL witness dominating
  `f` and 0 up to ε (or the realized signal is zero). This
  allows, e.g., using crude, discontinuous lower bounds in the infimal
  convolution rule.

See the probe-cost interface and its implementation for how this is tied
to actual pressure and finite priced tensors.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

open OAI.NumberTheory.Transcendence.Tensor

namespace Depth

variable {q : ℕ} {E : Type} {d : Depth q E}

variable {x y : d.A} {f g h : Plane → ℝ}

namespace Has

theorem add_same (v : d.Has x f) (w : d.Has y f) : d.Has (x + y) f := by
  simpa only [min_self] using v.add w

theorem pow (v : d.Has x f) (j : ℕ) :
    d.Has (x ^ (q ^ j)) (fun P ↦ (q : ℝ) ^ j * f (((q : ℝ) ^ j)⁻¹ • P)) := d.pow v j

end Has

theorem sum {i : Type*} {s : Finset i} {x : i → d.A}
    (h : ∀ a ∈ s, d.Has (x a) f) : d.Has (∑ a ∈ s, x a) f :=
  Finset.sum_induction x (d.Has · f) (fun _ _ ↦ Has.add_same) (d.zero f) h

/-- Combine finitely many lower bounds on one signal. -/
theorem cover_finset {i : Type*} {s : Finset i} {g : i → Plane → ℝ}
    (h : ∀ a ∈ s, d.Has x (g a))
    (hbound : ∀ P, 0 < f P → ∃ a ∈ s, f P ≤ g a P) : d.Has x f := by
  have : Nonempty {v // d.Has x v} := ⟨⟨_, d.bottom x⟩⟩
  have dir : Directed (· ≤ ·) (fun v : {v // d.Has x v} ↦ v.val) :=
    fun v w ↦ ⟨⟨_, v.2.sup w.2⟩, le_sup_left, le_sup_right⟩
  obtain ⟨v, hv⟩ := dir.finite_le (fun a : s ↦ ⟨_, h _ a.2⟩)
  refine v.2.nonneg.mono fun P ↦ ?_
  rcases le_or_gt (f P) 0 with hf | hf
  · exact le_max_of_le_right hf
  · obtain ⟨a, ha, hga⟩ := hbound P hf
    exact le_max_of_le_left (hga.trans (hv ⟨a, ha⟩ P))

end Depth

end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Params
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instFintypeBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instInhabitedBin _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Internal scales of a pulse

`Params q` matches "Parameters" (t:params). To keep circuit statements
small it contains just the powering exponent `k` (also the last stage)
and a single large parameter `B` in terms of which all geometric scales
are expressed; both depend on the digit position. The prime `q` is
fixed in asymptotics and not assumed prime here.

Geometry and exact pulse identities use just this finite setup.
When we build pulses for a whole family of digits we choose these
parameters and also use that `B` is sufficiently large.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

namespace Params

variable {q : ℕ} (p : Params q)

theorem g_pos : 0 < p.g := inv_pos.mpr (pow_pos p.B_pos _)

theorem W_pos : 0 < p.W := pow_pos p.B_pos _

end Params
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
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

end Params

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Sig
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Vectors and the controller operation

The pulse starts from one vector of independent lane signals and uses a
controlled permutation of the lanes at every multiplication stage.
`scramble` acts on the actual signals; `permEntry` gives its decomposition
into sums and products. After extending scalars (for the symbolic splits in
the tangent argument) it acts as the ring automorphism `scrambleOver`.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

variable {n : ℕ} {E R S : Type}

variable [CommRing R] [CommRing S]

variable (π : E → Equiv.Perm (Fin n))

variable (R)

variable {R}
variable (φ : (E → R) →+* S)

theorem scrambleOver_inv :
    scrambleOver φ π⁻¹ = (scrambleOver φ π).symm :=
  RingEquiv.ext fun _ ↦ rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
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

theorem Held.sub (hx : Held V U x) (hy : Held V U y) : Held V U (x - y) :=
  fun i ↦ (hx i).map₂ (hy i) (· - ·)

omit [CommRing R] in
theorem Setup.hctrl_inv (s : Setup p V n R) : V.center.HoldsOn p.S (s.ctrl⁻¹) :=
  s.hctrl.map (·⁻¹)

variable {s : Setup p V n R} {u a v : Sig n E R} {d : ℕ}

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
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Derived
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Window.trims_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.center_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_id _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_empty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copy_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copy_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.expand_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.has_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.join_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.join_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.map_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.map_id _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_finset_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.separates_map_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_layout _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_map _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Main nodes of an abstract pulse

Every run vector is derived at its stage degree, with height bounded
by three times the degree. We record similar facts for branch packets.
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

variable {q n : ℕ} {p : Params q} {E : Type} {V : View Plane E} {R : Type}
variable [CommRing R] {s : Setup p V n R} {d h : ℕ} {x y : Sig n E R}

namespace Derived

theorem pos (hx : Derived s d h x) : 0 < d := by
  induction hx <;> omega

/-- Derived signals held on common cell. -/
theorem held (hx : Derived s d h x) : Held V p.Kcom x := by
  induction hx with
  | input => exact s.hY.mono p.Kcom_le_Kin
  | mono _ _ ih => exact ih
  | zero => exact .zero
  | sub _ _ ix iy => exact ix.sub iy
  | perm _ hπ ih => exact ih.scramble (fun z hz ↦ hπ z (p.Kcom_le_S hz))
  | gap _ sp => exact sp.held_up.mono p.Kcom_le_Kup
  | fan _ hw i => exact (hw i).mono le_sup_left
  | filtered _ _ _ _ _ hw => exact (hw _).mono le_sup_left

theorem neg (hx : Derived s d h x) : Derived s d h (-x) := by
  simpa using (Derived.zero hx.pos).sub hx

theorem add (hx : Derived s d h x) (hy : Derived s d h y) :
    Derived s d h (x + y) := by
  simpa using hx.sub hy.neg

theorem sum {I : Type} {t : Finset I} {z : I → Sig n E R} (hd : 0 < d)
    (hz : ∀ i ∈ t, Derived s d h (z i)) :
    Derived s d h (∑ i ∈ t, z i) :=
  Finset.sum_induction _ _ (fun _ _ ↦ add) (zero hd) hz

theorem gap_down (hx : Derived s d h x) {u a : Sig n E R}
    (sp : Gap p V x u a) : Derived s d h a := by
  simpa [← sp.add_eq] using hx.sub (hx.gap sp)

end Derived

theorem Setup.derived_b (s : Setup p V n R) :
    Derived s 1 1 s.b :=
  Derived.input.perm s.hctrl

namespace Branch.Valid

variable {g : Branch p n E R} {U : Cell} {X Y : Sig n E R}

theorem derived_x (hg : g.Valid V s.walls U X Y) (hU : p.Kcom ≤ U)
    (hX : Derived s 1 h X) (i : p.Bin) :
    Derived s 1 h (g.x i) :=
  .fan (hg.sum_x.symm ▸ hX)
    (fun _ ↦ (hg.held_x _).mono (sup_le_sup_right hU _)) i

theorem derived_y (hg : g.Valid V s.walls U X Y)
    (hY : Derived s d h Y) (j : p.Bin) :
    Derived s d h (g.y j) :=
  .fan (hg.sum_y.symm ▸ hY)
    (fun _ ↦ (hg.held_y _).mono (sup_le_sup_right p.Kcom_le_Kup _)) j

theorem derived_w (hg : g.Valid V s.walls U X Y) (hU : p.Kcom ≤ U)
    (hX : Derived s 1 h X) (hY : Derived s d h Y)
    {i j l : p.Bin} (hr : i.Retain j l (d + 1)) :
    Derived s (d + 1) (h + 1) (g.w i j l) :=
  .filtered (hg.derived_x hU hX i) (hg.derived_y hY j)
    ((hg.held_x i).mono (sup_le_sup_right hU _))
    ((hg.held_y j).mono (sup_le_sup_right p.Kcom_le_Kup _))
    (hg.sum_w i j) (hg.held_w i j) hr

theorem derived_out (hg : g.Valid V s.walls U X Y) (hU : p.Kcom ≤ U)
    (hX : Derived s 1 h X) (hY : Derived s d h Y) :
    Derived s (d + 1) (h + 1) (g.out (d + 1)) := by
  have hd : 0 < d + 1 := Nat.succ_pos _
  exact .sum hd (fun _ _ ↦ .sum hd (fun _ _ ↦ .sum hd fun _ hl ↦
    hg.derived_w hU hX hY (mem_retained.mp hl)))

end Branch.Valid

variable {u a v : Sig n E R} {f : Fork p n E R}

theorem Fork.Valid.derived_raw (hf : f.Valid s a v) (ha : Derived s 1 (h + 1) a)
    (hv : Derived s d h v) :
    Derived s (d + 1) (h + 3) (f.raw s.ctrl (d + 1)) := by
  have hv' : Derived s d (h + 1) (scramble s.ctrl⁻¹ v) := hv.perm s.hctrl_inv
  have hY : Derived s 1 (h + 1) s.Y := Derived.input.mono (Nat.zero_le _)
  have hf₁ := hf.fst.derived_out p.Kcom_le_Kin hY hv'
  have hf₂ := hf.snd.derived_out p.Kcom_le_Kdown ha (hv.mono (Nat.le_succ h))
  exact (hf₁.perm s.hctrl).sub (hf₂.mono (Nat.le_succ _))

theorem Run.derived_u (hr : Run s u a d v) : Derived s 1 1 u :=
  s.derived_b.gap hr.initial

theorem Run.derived_a (hr : Run s u a d v) : Derived s 1 1 a :=
  s.derived_b.gap_down hr.initial

theorem Run.derived (hr : Run s u a d v) : Derived s d (3 * d) v := by
  induction hr with
  | start sp =>
    exact (s.derived_b.gap sp).mono (by decide)
  | step prev hf sp ih =>
    rw [Nat.mul_succ]
    exact (hf.derived_raw (prev.derived_a.mono (Nat.succ_pos _)) ih).gap sp

theorem Run.derived_raw (hr : Run s u a d v) (hf : f.Valid s a v) :
    Derived s (d + 1) (3 * (d + 1)) (f.raw s.ctrl (d + 1)) := by
  rw [Nat.mul_succ]
  exact hf.derived_raw (hr.derived_a.mono (Nat.succ_pos _)) hr.derived

theorem Pulse.derived {o : Sig n E R} (ho : Pulse s o) : Derived s p.k (3 * p.k) o := by
  rcases ho with ⟨f, ⟨u, a, v, hr, hf⟩, rfl⟩
  simpa only [Nat.sub_add_cancel p.k_pos] using hr.derived_raw hf

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

/-!
# More inference rules: asymptotics

At a generic point, event hypotheses can be used directly, and
a function tending to +infinity can beat any finite collection of
terms in the outer context—even after taking logs any fixed number
of times. We use a common threshold `t` enveloping such terms.
-/

noncomputable section
section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Asym
open Filter Asymptotics

universe u v w

variable (b : Bool) (t : ℝ) (n : ℕ)

theorem realNLt (a b : ℝ) (h : ¬a < b) : b ≤ a := le_of_not_gt h

end OAI.NumberTheory.Transcendence.Arith.Scl.Asym
end
end

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Geometry_Support
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_toPL _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.cell_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_neg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_smul _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Window.trims_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.mem_retained _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Support estimates for the pulse cells

The common and input walls, the especially large support needed for
controllers, and gap-wall bounds separating packets at small support.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped Classical

variable {q : ℕ} (p : Params q) (P : Plane)

private theorem coords {K : Cell} (x y : ℝ) (h : !₂[x, y] ∈ K) :
    P 0 * x + P 1 * y ≤ K.support P := by
  simpa [plane_inner, mul_comm] using K.inner_le_support h P

theorem Kcom_lower :
    p.W * (-p.T * P 0 - P 1) ≤ p.Kcom.support P := by
  rw [show p.W * (-p.T * P 0 - P 1) =
    P 0 * (-p.W * p.T) + P 1 * (-p.W) by ring]
  exact coords P _ _ (Cell.mem_hull (by simp [common, lowerSite]))

theorem S_lower :
    p.B ^ 6000 * (|P 0| + max (-P 1) 0) ≤ p.S.support P := by
  change p.extent * _ ≤ _
  have he : 0 ≤ p.extent := pow_nonneg p.B_pos.le _
  rw [mul_comm, add_mul, abs_eq_max_neg, max_mul_of_nonneg _ _ he, max_mul_of_nonneg _ _ he,
    neg_mul, ← mul_neg, neg_mul, ← mul_neg, show 0 * p.extent = P 1 * 0 by simp]
  simp only [max_def]; split_ifs
  all_goals exact coords P _ _ (Cell.mem_hull (by simp [Ssites]))

/-! ### Gap separation -/

private theorem gap_scale : p.g * p.B ^ 210 = p.B ^ 10 := by
  rw [show 210 = 200 + 10 by rfl, pow_add, ← mul_assoc, g,
    inv_mul_cancel₀ (pow_ne_zero _ p.B_pos.ne'), one_mul]

variable {P}

theorem Kup_lower (h : 0 < P 0) (hs : slope P ≤ 2 * p.g) :
    p.B ^ 10 * P 0 ≤ p.Kup.support P := by
  have hm : p.upTip ∈ p.Kup := Cell.seg_le.mp le_sup_right
  apply le_trans _ (coords P _ _ hm)
  have := mul_le_mul_of_nonneg_right ((div_le_iff₀ h).mp hs) (pow_nonneg p.B_pos.le 210)
  linarith only [this, congrArg (· * P 0) p.gap_scale]

theorem Kdown_lower (h : 0 < P 0) (hs : -(2 * p.g) ≤ slope P) :
    p.B ^ 10 * P 0 ≤ p.Kdown.support P := by
  have hm : p.downTip ∈ p.Kdown := Cell.seg_le.mp le_sup_right
  apply le_trans _ (coords P _ _ hm)
  have := mul_le_mul_of_nonneg_right ((le_div_iff₀ h).mp hs) (pow_nonneg p.B_pos.le 210)
  linarith only [this, congrArg (· * P 0) p.gap_scale]

private theorem ec9761_2956_1_5 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B_ge q p

private theorem ec9761_2956_1_11 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec9761_2956_1_2 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec9761_2956_1_2 q p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec9761_2956_1_2 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec9761_2956_1_2 q p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec9761_2956_1_2 q p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9761_2956_1_2 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec9761_2956_1_2 q p) → @LE.le Real Real.instLE (ec9761_2956_1_2 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec9761_2956_1_2 q p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec9761_2956_1_2 q p)

private theorem ec9761_2956_1_36 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec9761_2956_1_2 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec9761_2956_1_2 q p) ec9761_2956_1_13)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec9761_2956_1_2 q p) ec9761_2956_1_13)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec9761_2956_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9761_2956_1_2 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec9761_2956_1_2 q p) → @LE.le Real Real.instLE (ec9761_2956_1_2 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec9761_2956_1_2 q p) ec9761_2956_1_13) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec9761_2956_1_11 q p ec9761_2956_1_13 (@Eq.refl Bool Bool.true)).2

private theorem ec9761_2956_1_37 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec9761_2956_1_2 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec9761_2956_1_2 q p) ec9761_2956_1_12)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec9761_2956_1_2 q p) ec9761_2956_1_12)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec9761_2956_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9761_2956_1_2 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec9761_2956_1_2 q p) → @LE.le Real Real.instLE (ec9761_2956_1_2 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec9761_2956_1_2 q p) ec9761_2956_1_12) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec9761_2956_1_11 q p ec9761_2956_1_12 (@Eq.refl Bool Bool.true)).2

private theorem ec9761_2956_1_50 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec9761_2956_1_46 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9761_2956_1_46 q p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec9761_2956_1_46 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec9761_2956_1_46 q p))) (And (@LT.lt Real Real.instLT (ec9761_2956_1_46 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec9761_2956_1_46 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec9761_2956_1_46 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec9761_2956_1_46 q p))) (@LE.le Real Real.instLE (ec9761_2956_1_46 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec9761_2956_1_46 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec9761_2956_1_46 q p)

private theorem ec9761_2956_1_59 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec9761_2956_1_42 ec9761_2956_1_14) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec9761_2956_1_14) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec9761_2956_1_14) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec9761_2956_1_42 ec9761_2956_1_14 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

private theorem ec9761_2956_1_103 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec9761_2956_1_17 ec9761_2956_1_95 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec9761_2956_1_17 ec9761_2956_1_95) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9761_2956_1_17 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40004) ec9761_2956_1_17 ec9761_2956_1_95

private theorem ec9761_2956_1_104 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec9761_2956_1_17 ec9761_2956_1_95 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec9761_2956_1_17 ec9761_2956_1_95) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9761_2956_1_17 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40004) ec9761_2956_1_17 ec9761_2956_1_95

private theorem ec9761_2956_1_108 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec9761_2956_1_17 ec9761_2956_1_95 ec9761_2956_1_17 ec9761_2956_1_95 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40004) ec9761_2956_1_17 ec9761_2956_1_95

private theorem ec9761_2956_1_109 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec9761_2956_1_45 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec9761_2956_1_80 P) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec9761_2956_1_45 q p) (ec9761_2956_1_80 P))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec9761_2956_1_45 q p) → @LT.lt Real Real.instLT (ec9761_2956_1_80 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec9761_2956_1_45 q p) (ec9761_2956_1_80 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec9761_2956_1_45 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec9761_2956_1_80 P) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec9761_2956_1_45 q p) (ec9761_2956_1_80 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec9761_2956_1_45 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec9761_2956_1_80 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec9761_2956_1_45 q p) (ec9761_2956_1_80 P))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec9761_2956_1_45 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec9761_2956_1_80 P) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec9761_2956_1_45 q p) (ec9761_2956_1_80 P))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec9761_2956_1_45 q p) → @LE.le Real Real.instLE (ec9761_2956_1_80 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec9761_2956_1_45 q p) (ec9761_2956_1_80 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec9761_2956_1_45 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec9761_2956_1_80 P) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec9761_2956_1_45 q p) (ec9761_2956_1_80 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec9761_2956_1_45 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec9761_2956_1_80 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec9761_2956_1_45 q p) (ec9761_2956_1_80 P))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec9761_2956_1_45 q p) → @LE.le Real Real.instLE (ec9761_2956_1_45 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec9761_2956_1_45 q p) (ec9761_2956_1_80 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec9761_2956_1_80 P) → @LE.le Real Real.instLE (ec9761_2956_1_80 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec9761_2956_1_45 q p) (ec9761_2956_1_80 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec9761_2956_1_45 q p) (ec9761_2956_1_80 P)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec9761_2956_1_45 q p) (ec9761_2956_1_80 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9761_2956_1_45 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9761_2956_1_80 P)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec9761_2956_1_45 q p) (ec9761_2956_1_80 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec9761_2956_1_45 q p) (ec9761_2956_1_80 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9761_2956_1_45 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9761_2956_1_80 P)))))))))))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec9761_2956_1_45 q p) (ec9761_2956_1_80 P)

private theorem ec9761_2956_1_144 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec9761_2956_1_17 ec9761_2956_1_95 ec9761_2956_1_4 ec9761_2956_1_31 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40004) ec9761_2956_1_17 ec9761_2956_1_95 ec9761_2956_1_4 ec9761_2956_1_70 ec9761_2956_1_31 ec9761_2956_1_108

private theorem ec9761_2956_1_165 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec9761_2956_1_58 (ec9761_2956_1_164 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10640) ec9761_2956_1_58 (ec9761_2956_1_164 q p P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9761_2956_1_58 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 10640) ec9761_2956_1_58 (ec9761_2956_1_164 q p P)

private theorem ec9761_2956_1_166 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec9761_2956_1_58 (ec9761_2956_1_164 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec9761_2956_1_58 (ec9761_2956_1_164 q p P) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 10640) ec9761_2956_1_58 (ec9761_2956_1_164 q p P)

private theorem ec9761_2956_1_167 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec9761_2956_1_58 (ec9761_2956_1_164 q p P) ec9761_2956_1_58 (ec9761_2956_1_164 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 10640) ec9761_2956_1_58 (ec9761_2956_1_164 q p P)

private theorem ec9761_2956_1_169 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec9761_2956_1_58 (ec9761_2956_1_164 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10640) ec9761_2956_1_58 (ec9761_2956_1_164 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9761_2956_1_58 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 10640) ec9761_2956_1_58 (ec9761_2956_1_164 q p P)

private theorem ec9761_2956_1_170 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec9761_2956_1_168 q p P)

private theorem ec9761_2956_1_171 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9761_2956_1_168 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9761_2956_1_168 q p P) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec9761_2956_1_168 q p P)

private theorem ec9761_2956_1_172 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9761_2956_1_168 q p P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9761_2956_1_168 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec9761_2956_1_168 q p P)

private theorem ec9761_2956_1_173 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9761_2956_1_168 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9761_2956_1_168 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9761_2956_1_168 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec9761_2956_1_168 q p P)

private theorem ec9761_2956_1_174 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9761_2956_1_168 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9761_2956_1_168 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec9761_2956_1_168 q p P)

private theorem ec9761_2956_1_175 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec9761_2956_1_168 q p P)

private theorem ec9761_2956_1_176 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9761_2956_1_168 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9761_2956_1_168 q p P) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec9761_2956_1_168 q p P)

private theorem ec9761_2956_1_177 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9761_2956_1_168 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9761_2956_1_168 q p P) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec9761_2956_1_168 q p P)

private theorem ec9761_2956_1_179 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9761_2956_1_168 q p P) (ec9761_2956_1_18 q p) ec9761_2956_1_87 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9761_2956_1_168 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (ec9761_2956_1_18 q p)) (Nat.mul n ec9761_2956_1_87) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_172 q p P (ec9761_2956_1_18 q p) ec9761_2956_1_87

private theorem ec9761_2956_1_181 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec9761_2956_1_70 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40004) ec9761_2956_1_17 ec9761_2956_1_95 (Nat.add ec9761_2956_1_33 ec9761_2956_1_41) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec9761_2956_1_70 (nat_lit 0) (ec9761_2956_1_20 ec9761_2956_1_4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec9761_2956_1_106) (ec9761_2956_1_104 ec9761_2956_1_4 ec9761_2956_1_70 ec9761_2956_1_31 ec9761_2956_1_108) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec9761_2956_1_106 ec9761_2956_1_33 ec9761_2956_1_41 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec9761_2956_1_106 ec9761_2956_1_27 Bool.true (nat_lit 9999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec9761_2956_1_106 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec9761_2956_1_19 (nat_lit 0) ec9761_2956_1_23 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec9761_2956_1_106) (ec9761_2956_1_103 (nat_lit 1) ec9761_2956_1_19 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec9761_2956_1_144) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec9761_2956_1_106 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) ec9761_2956_1_19) ec9761_2956_1_70 ec9761_2956_1_26 ec9761_2956_1_28 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec9761_2956_1_106 ec9761_2956_1_19 ec9761_2956_1_25 (nat_lit 10000) (ec9761_2956_1_104 (nat_lit 1) ec9761_2956_1_19 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec9761_2956_1_144)) (ec9761_2956_1_103 ec9761_2956_1_4 ec9761_2956_1_70 ec9761_2956_1_31 ec9761_2956_1_108) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec9761_2956_1_70 ec9761_2956_1_19 Bool.false (nat_lit 10000) (nat_lit 0) ec9761_2956_1_59)))

private theorem ec9761_2956_1_182 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec9761_2956_1_58 (ec9761_2956_1_164 q p P) ec9761_2956_1_57 (ec9761_2956_1_163 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_166 q p P ec9761_2956_1_57 ec9761_2956_1_7 (ec9761_2956_1_163 q p P) (ec9761_2956_1_167 q p P)

private theorem ec9761_2956_1_183 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec9761_2956_1_2 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec9761_2956_1_70 (ec9761_2956_1_2 q p) ec9761_2956_1_181 (ec9761_2956_1_5 q p)

private theorem ec9761_2956_1_184 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec9761_2956_1_46 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec9761_2956_1_50 q p).2.1 ((ec9761_2956_1_37 q p).1 (ec9761_2956_1_183 q p))

private theorem ec9761_2956_1_185 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec9761_2956_1_58 (ec9761_2956_1_164 q p P) ec9761_2956_1_55 (ec9761_2956_1_161 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_166 q p P ec9761_2956_1_55 ec9761_2956_1_10 (ec9761_2956_1_161 q p P) (ec9761_2956_1_182 q p P)

private theorem ec9761_2956_1_186 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.eta q p) (@WithLp.ofLp (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → Real) P (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (nat_lit 0)))) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec9761_2956_1_45 q p) (ec9761_2956_1_80 P)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : @LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.eta q p) (@WithLp.ofLp (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → Real) P (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (nat_lit 0))))) ↦ (ec9761_2956_1_109 q p P).1 ((ec9761_2956_1_36 q p).1 (ec9761_2956_1_183 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec9761_2956_1_53 q p) (ec9761_2956_1_80 P) (ec9761_2956_1_184 q p) h)

private theorem ec9761_2956_1_187 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec9761_2956_1_58 (ec9761_2956_1_164 q p P) ec9761_2956_1_54 (ec9761_2956_1_160 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_166 q p P ec9761_2956_1_54 ec9761_2956_1_9 (ec9761_2956_1_160 q p P) (ec9761_2956_1_185 q p P)

private theorem ec9761_2956_1_188 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec9761_2956_1_58 (ec9761_2956_1_164 q p P) ec9761_2956_1_47 (ec9761_2956_1_158 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_166 q p P ec9761_2956_1_47 ec9761_2956_1_8 (ec9761_2956_1_158 q p P) (ec9761_2956_1_187 q p P)

private theorem ec9761_2956_1_189 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec9761_2956_1_58 (ec9761_2956_1_164 q p P) ec9761_2956_1_43 (ec9761_2956_1_156 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_166 q p P ec9761_2956_1_43 ec9761_2956_1_75 (ec9761_2956_1_156 q p P) (ec9761_2956_1_188 q p P)

private theorem ec9761_2956_1_190 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec9761_2956_1_58 (ec9761_2956_1_164 q p P) ec9761_2956_1_40 (ec9761_2956_1_155 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_166 q p P ec9761_2956_1_40 (ec9761_2956_1_18 q p) (ec9761_2956_1_155 q p P) (ec9761_2956_1_189 q p P)

private theorem ec9761_2956_1_191 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10640) ec9761_2956_1_58 (ec9761_2956_1_164 q p P)) (ec9761_2956_1_18 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9761_2956_1_58 ec9761_2956_1_40) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_165 q p P ec9761_2956_1_40 (ec9761_2956_1_18 q p) (ec9761_2956_1_155 q p P) (ec9761_2956_1_189 q p P)

private theorem ec9761_2956_1_192 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec9761_2956_1_58 (ec9761_2956_1_164 q p P) ec9761_2956_1_38 (ec9761_2956_1_154 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_166 q p P ec9761_2956_1_38 (ec9761_2956_1_51 q p) (ec9761_2956_1_154 q p P) (ec9761_2956_1_190 q p P)

private theorem ec9761_2956_1_193 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec9761_2956_1_58 (ec9761_2956_1_164 q p P) ec9761_2956_1_35 (ec9761_2956_1_152 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_166 q p P ec9761_2956_1_35 (ec9761_2956_1_83 P) (ec9761_2956_1_152 q p P) (ec9761_2956_1_192 q p P)

private theorem ec9761_2956_1_194 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec9761_2956_1_58 (ec9761_2956_1_164 q p P) ec9761_2956_1_30 (ec9761_2956_1_146 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_166 q p P ec9761_2956_1_30 (ec9761_2956_1_52 q p) (ec9761_2956_1_146 q p P) (ec9761_2956_1_193 q p P)

private theorem ec9761_2956_1_195 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec9761_2956_1_58 (ec9761_2956_1_164 q p P) ec9761_2956_1_29 (ec9761_2956_1_132 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_166 q p P ec9761_2956_1_29 (ec9761_2956_1_114 q p P) (ec9761_2956_1_132 q p) (ec9761_2956_1_194 q p P)

private theorem ec9761_2956_1_196 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec9761_2956_1_58 (ec9761_2956_1_164 q p P) ec9761_2956_1_24 (ec9761_2956_1_112 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_166 q p P ec9761_2956_1_24 (ec9761_2956_1_49 q p) (ec9761_2956_1_112 q p) (ec9761_2956_1_195 q p P)

private theorem ec9761_2956_1_197 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10640) ec9761_2956_1_58 (ec9761_2956_1_164 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec9761_2956_1_49 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9761_2956_1_58 ec9761_2956_1_24) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_169 q p P ec9761_2956_1_24 (ec9761_2956_1_49 q p) (ec9761_2956_1_112 q p) (ec9761_2956_1_195 q p P)

private theorem ec9761_2956_1_198 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10640) ec9761_2956_1_58 (ec9761_2956_1_164 q p P)) (ec9761_2956_1_49 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9761_2956_1_58 ec9761_2956_1_24) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_165 q p P ec9761_2956_1_24 (ec9761_2956_1_49 q p) (ec9761_2956_1_112 q p) (ec9761_2956_1_195 q p P)

private theorem ec9761_2956_1_199 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9761_2956_1_168 q p P) (ec9761_2956_1_51 q p) ec9761_2956_1_85 → @LE.le Real Real.instLE (ec9761_2956_1_114 q p P) (ec9761_2956_1_51 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.add ec9761_2956_1_76 ec9761_2956_1_85) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_177 q p P (ec9761_2956_1_114 q p P) (ec9761_2956_1_51 q p) ec9761_2956_1_76 ec9761_2956_1_85 (ec9761_2956_1_169 q p P ec9761_2956_1_29 (ec9761_2956_1_114 q p P) (ec9761_2956_1_132 q p) (ec9761_2956_1_194 q p P))

private theorem ec9761_2956_1_200 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec9761_2956_1_75 ec9761_2956_1_8 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.add ec9761_2956_1_93 ec9761_2956_1_92) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_176 q p P ec9761_2956_1_8 ec9761_2956_1_75 ec9761_2956_1_93 ec9761_2956_1_92 (ec9761_2956_1_169 q p P ec9761_2956_1_47 ec9761_2956_1_8 (ec9761_2956_1_158 q p P) (ec9761_2956_1_187 q p P)) (ec9761_2956_1_165 q p P ec9761_2956_1_43 ec9761_2956_1_75 (ec9761_2956_1_156 q p P) (ec9761_2956_1_188 q p P))

private theorem ec9761_2956_1_201 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9761_2956_1_168 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec9761_2956_1_49 q p))) ec9761_2956_1_72 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec9761_2956_1_168 q p P) (ec9761_2956_1_49 q p) ec9761_2956_1_72 (ec9761_2956_1_198 q p P)

private theorem ec9761_2956_1_202 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec9761_2956_1_58 (ec9761_2956_1_164 q p P) ec9761_2956_1_16 ec9761_2956_1_73 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_166 q p P ec9761_2956_1_16 (ec9761_2956_1_56 q p) ec9761_2956_1_73 (ec9761_2956_1_196 q p P)

private theorem ec9761_2956_1_203 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10640) ec9761_2956_1_58 (ec9761_2956_1_164 q p P)) (ec9761_2956_1_56 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9761_2956_1_58 ec9761_2956_1_16) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_165 q p P ec9761_2956_1_16 (ec9761_2956_1_56 q p) ec9761_2956_1_73 (ec9761_2956_1_196 q p P)

private theorem ec9761_2956_1_204 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10640) ec9761_2956_1_58 (ec9761_2956_1_164 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec9761_2956_1_56 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9761_2956_1_58 ec9761_2956_1_16) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_169 q p P ec9761_2956_1_16 (ec9761_2956_1_56 q p) ec9761_2956_1_73 (ec9761_2956_1_196 q p P)

private theorem ec9761_2956_1_205 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9761_2956_1_168 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec9761_2956_1_18 q p)) ec9761_2956_1_90 → @Eq Real (ec9761_2956_1_49 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec9761_2956_1_18 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.add ec9761_2956_1_74 ec9761_2956_1_90) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_171 q p P (ec9761_2956_1_49 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec9761_2956_1_18 q p)) ec9761_2956_1_74 ec9761_2956_1_90 (ec9761_2956_1_197 q p P)

private theorem ec9761_2956_1_206 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.add ec9761_2956_1_93 ec9761_2956_1_92) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_200 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec9761_2956_1_70 Bool.false (nat_lit 10000) (nat_lit 1) ec9761_2956_1_59)

private theorem ec9761_2956_1_207 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10640) ec9761_2956_1_58 (ec9761_2956_1_164 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec9761_2956_1_48) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9761_2956_1_58 ec9761_2956_1_3) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_169 q p P ec9761_2956_1_3 ec9761_2956_1_48 ec9761_2956_1_32 (ec9761_2956_1_202 q p P)

private theorem ec9761_2956_1_208 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec9761_2956_1_58 (ec9761_2956_1_164 q p P) ec9761_2956_1_3 ec9761_2956_1_32 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_166 q p P ec9761_2956_1_3 ec9761_2956_1_48 ec9761_2956_1_32 (ec9761_2956_1_202 q p P)

private theorem ec9761_2956_1_209 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10640) ec9761_2956_1_58 (ec9761_2956_1_164 q p P)) ec9761_2956_1_48 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9761_2956_1_58 ec9761_2956_1_3) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_165 q p P ec9761_2956_1_3 ec9761_2956_1_48 ec9761_2956_1_32 (ec9761_2956_1_202 q p P)

private theorem ec9761_2956_1_210 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9761_2956_1_168 q p P) (ec9761_2956_1_56 q p) ec9761_2956_1_68 → @Eq Real (ec9761_2956_1_56 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec9761_2956_1_49 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.add ec9761_2956_1_72 ec9761_2956_1_68) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_176 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec9761_2956_1_49 q p)) (ec9761_2956_1_56 q p) ec9761_2956_1_72 ec9761_2956_1_68 (ec9761_2956_1_201 q p P)

private theorem ec9761_2956_1_211 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9761_2956_1_168 q p P) (ec9761_2956_1_83 P) ec9761_2956_1_81 → @LE.le Real Real.instLE (ec9761_2956_1_56 q p) (ec9761_2956_1_83 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.add ec9761_2956_1_67 ec9761_2956_1_81) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_177 q p P (ec9761_2956_1_56 q p) (ec9761_2956_1_83 P) ec9761_2956_1_67 ec9761_2956_1_81 (ec9761_2956_1_204 q p P)

private theorem ec9761_2956_1_212 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.mul (Nat.succ (nat_lit 63)) ec9761_2956_1_134) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_175 q p P ec9761_2956_1_134 Bool.false (nat_lit 63) (ec9761_2956_1_206 q p P)

private theorem ec9761_2956_1_213 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10640) ec9761_2956_1_58 (ec9761_2956_1_164 q p P)) ec9761_2956_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9761_2956_1_58 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_165 q p P (nat_lit 1) ec9761_2956_1_19 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10640)) (ec9761_2956_1_208 q p P)

private theorem ec9761_2956_1_214 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10640) ec9761_2956_1_58 (ec9761_2956_1_164 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec9761_2956_1_19) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9761_2956_1_58 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_169 q p P (nat_lit 1) ec9761_2956_1_19 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10640)) (ec9761_2956_1_208 q p P)

private theorem ec9761_2956_1_215 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9761_2956_1_168 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec9761_2956_1_48)) (Nat.mul (nat_lit 594) ec9761_2956_1_64) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_174 q p P ec9761_2956_1_48 ec9761_2956_1_64 (nat_lit 594) (ec9761_2956_1_207 q p P)

private theorem ec9761_2956_1_216 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9761_2956_1_168 q p P) ec9761_2956_1_9 ec9761_2956_1_97 → @Eq Real ec9761_2956_1_9 ec9761_2956_1_48 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.add ec9761_2956_1_64 ec9761_2956_1_97) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_176 q p P ec9761_2956_1_48 ec9761_2956_1_9 ec9761_2956_1_64 ec9761_2956_1_97 (ec9761_2956_1_207 q p P)

private theorem ec9761_2956_1_217 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) ec9761_2956_1_143 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.add ec9761_2956_1_135 ec9761_2956_1_143) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_170 q p P ec9761_2956_1_135 ec9761_2956_1_143 Bool.false Bool.false (ec9761_2956_1_212 q p P)

private theorem ec9761_2956_1_218 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9761_2956_1_168 q p P) ec9761_2956_1_48 ec9761_2956_1_65 → @Eq Real ec9761_2956_1_48 ec9761_2956_1_19 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.add ec9761_2956_1_62 ec9761_2956_1_65) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_176 q p P ec9761_2956_1_19 ec9761_2956_1_48 ec9761_2956_1_62 ec9761_2956_1_65 (ec9761_2956_1_214 q p P)

private theorem ec9761_2956_1_219 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE ec9761_2956_1_75 (ec9761_2956_1_18 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.add ec9761_2956_1_88 ec9761_2956_1_87) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_177 q p P ec9761_2956_1_75 (ec9761_2956_1_18 q p) ec9761_2956_1_88 ec9761_2956_1_87 (ec9761_2956_1_169 q p P ec9761_2956_1_43 ec9761_2956_1_75 (ec9761_2956_1_156 q p P) (ec9761_2956_1_188 q p P)) (ec9761_2956_1_191 q p P)

private theorem ec9761_2956_1_220 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9761_2956_1_168 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec9761_2956_1_7) ec9761_2956_1_105 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec9761_2956_1_48) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec9761_2956_1_7) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.add ec9761_2956_1_69 ec9761_2956_1_105) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_177 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec9761_2956_1_48) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec9761_2956_1_7) ec9761_2956_1_69 ec9761_2956_1_105 (ec9761_2956_1_215 q p P)

private theorem ec9761_2956_1_221 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec9761_2956_1_8 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec9761_2956_1_22 ec9761_2956_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.add ec9761_2956_1_137 ec9761_2956_1_94) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_176 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec9761_2956_1_22 ec9761_2956_1_10) ec9761_2956_1_8 ec9761_2956_1_137 ec9761_2956_1_94 (ec9761_2956_1_173 q p P ec9761_2956_1_22 ec9761_2956_1_10 ec9761_2956_1_99 ec9761_2956_1_98 (ec9761_2956_1_174 q p P ec9761_2956_1_9 ec9761_2956_1_96 (nat_lit 4) (ec9761_2956_1_169 q p P ec9761_2956_1_54 ec9761_2956_1_9 (ec9761_2956_1_160 q p P) (ec9761_2956_1_185 q p P))) (ec9761_2956_1_169 q p P ec9761_2956_1_55 ec9761_2956_1_10 (ec9761_2956_1_161 q p P) (ec9761_2956_1_182 q p P))) (ec9761_2956_1_165 q p P ec9761_2956_1_47 ec9761_2956_1_8 (ec9761_2956_1_158 q p P) (ec9761_2956_1_187 q p P))

private theorem ec9761_2956_1_222 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.add ec9761_2956_1_137 ec9761_2956_1_94) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_221 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true))

private theorem ec9761_2956_1_223 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec9761_2956_1_19 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.add (nat_lit 0) ec9761_2956_1_63) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec9761_2956_1_168 q p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec9761_2956_1_19 (nat_lit 0) ec9761_2956_1_63 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec9761_2956_1_168 q p P)) (ec9761_2956_1_213 q p P)

private theorem ec9761_2956_1_224 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.add (nat_lit 0) ec9761_2956_1_63) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_223 q p P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec9761_2956_1_225 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.mul (Nat.succ (nat_lit 63)) ec9761_2956_1_142) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_175 q p P ec9761_2956_1_142 Bool.false (nat_lit 63) (ec9761_2956_1_222 q p P)

private theorem ec9761_2956_1_226 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.mul (Nat.succ (nat_lit 849)) ec9761_2956_1_66) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_175 q p P ec9761_2956_1_66 Bool.true (nat_lit 849) (ec9761_2956_1_224 q p P)

private theorem ec9761_2956_1_227 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.add ec9761_2956_1_88 ec9761_2956_1_87) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_219 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec9761_2956_1_70 (ec9761_2956_1_2 q p) (ec9761_2956_1_5 q p) ec9761_2956_1_181)

private theorem ec9761_2956_1_228 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) ec9761_2956_1_111 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.add ec9761_2956_1_71 ec9761_2956_1_111) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_170 q p P ec9761_2956_1_71 ec9761_2956_1_111 Bool.true Bool.false (ec9761_2956_1_226 q p P)

private theorem ec9761_2956_1_229 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.mul (Nat.succ (nat_lit 63)) ec9761_2956_1_130) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_175 q p P ec9761_2956_1_130 Bool.false (nat_lit 63) (ec9761_2956_1_227 q p P)

private theorem ec9761_2956_1_230 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec9761_2956_1_48) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec9761_2956_1_7) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.add ec9761_2956_1_69 ec9761_2956_1_105) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_220 q p P (ec9761_2956_1_172 q p P ec9761_2956_1_7 ec9761_2956_1_102 (nat_lit 256) (ec9761_2956_1_165 q p P ec9761_2956_1_57 ec9761_2956_1_7 (ec9761_2956_1_163 q p P) (ec9761_2956_1_167 q p P)))

private theorem ec9761_2956_1_231 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.add ec9761_2956_1_69 ec9761_2956_1_105) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_230 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)).1

private theorem ec9761_2956_1_232 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec9761_2956_1_51 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec9761_2956_1_18 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.add ec9761_2956_1_84 ec9761_2956_1_89) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_171 q p P (ec9761_2956_1_51 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec9761_2956_1_18 q p)) ec9761_2956_1_84 ec9761_2956_1_89 (ec9761_2956_1_169 q p P ec9761_2956_1_38 (ec9761_2956_1_51 q p) (ec9761_2956_1_154 q p P) (ec9761_2956_1_190 q p P)) (ec9761_2956_1_179 q p P (nat_lit 4) (ec9761_2956_1_191 q p P))

private theorem ec9761_2956_1_233 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.add ec9761_2956_1_84 ec9761_2956_1_89) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_232 q p P (ec9761_2956_1_11 q p ec9761_2956_1_14 (@Eq.refl Bool Bool.true)).2.2.1

private theorem ec9761_2956_1_234 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.mul (Nat.succ (nat_lit 15)) ec9761_2956_1_128) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_175 q p P ec9761_2956_1_128 Bool.false (nat_lit 15) (ec9761_2956_1_233 q p P)

private theorem ec9761_2956_1_235 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) ec9761_2956_1_133 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.add ec9761_2956_1_129 ec9761_2956_1_133) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_170 q p P ec9761_2956_1_129 ec9761_2956_1_133 Bool.false Bool.false (ec9761_2956_1_231 q p P)

private theorem ec9761_2956_1_236 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec9761_2956_1_9 ec9761_2956_1_48 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.add ec9761_2956_1_64 ec9761_2956_1_97) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_216 q p P (ec9761_2956_1_165 q p P ec9761_2956_1_54 ec9761_2956_1_9 (ec9761_2956_1_160 q p P) (ec9761_2956_1_185 q p P))

private theorem ec9761_2956_1_237 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.add ec9761_2956_1_64 ec9761_2956_1_97) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_236 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

private theorem ec9761_2956_1_238 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.mul (Nat.succ (nat_lit 255)) ec9761_2956_1_122) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_175 q p P ec9761_2956_1_122 Bool.false (nat_lit 255) (ec9761_2956_1_237 q p P)

private theorem ec9761_2956_1_239 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec9761_2956_1_52 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec9761_2956_1_18 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.add ec9761_2956_1_91 ec9761_2956_1_79) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_176 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec9761_2956_1_18 q p)) (ec9761_2956_1_52 q p) ec9761_2956_1_91 ec9761_2956_1_79 (ec9761_2956_1_174 q p P (ec9761_2956_1_18 q p) ec9761_2956_1_86 (nat_lit 10) (ec9761_2956_1_169 q p P ec9761_2956_1_40 (ec9761_2956_1_18 q p) (ec9761_2956_1_155 q p P) (ec9761_2956_1_189 q p P))) (ec9761_2956_1_165 q p P ec9761_2956_1_30 (ec9761_2956_1_52 q p) (ec9761_2956_1_146 q p P) (ec9761_2956_1_193 q p P))

private theorem ec9761_2956_1_240 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.add ec9761_2956_1_91 ec9761_2956_1_79) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_239 q p P (ec9761_2956_1_36 q p).2.1

private theorem ec9761_2956_1_241 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) ec9761_2956_1_139 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.add ec9761_2956_1_124 ec9761_2956_1_139) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_170 q p P ec9761_2956_1_124 ec9761_2956_1_139 Bool.false Bool.false (ec9761_2956_1_238 q p P)

private theorem ec9761_2956_1_242 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.mul (Nat.succ (nat_lit 15)) ec9761_2956_1_126) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_175 q p P ec9761_2956_1_126 Bool.false (nat_lit 15) (ec9761_2956_1_240 q p P)

private theorem ec9761_2956_1_243 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (ec9761_2956_1_114 q p P) (ec9761_2956_1_51 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.add ec9761_2956_1_76 ec9761_2956_1_85) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_199 q p P (ec9761_2956_1_165 q p P ec9761_2956_1_38 (ec9761_2956_1_51 q p) (ec9761_2956_1_154 q p P) (ec9761_2956_1_190 q p P))

private theorem ec9761_2956_1_244 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9761_2956_1_168 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec9761_2956_1_52 q p) (ec9761_2956_1_83 P))) (Nat.add ec9761_2956_1_78 ec9761_2956_1_82) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_173 q p P (ec9761_2956_1_52 q p) (ec9761_2956_1_83 P) ec9761_2956_1_78 ec9761_2956_1_82 (ec9761_2956_1_169 q p P ec9761_2956_1_30 (ec9761_2956_1_52 q p) (ec9761_2956_1_146 q p P) (ec9761_2956_1_193 q p P)) (ec9761_2956_1_169 q p P ec9761_2956_1_35 (ec9761_2956_1_83 P) (ec9761_2956_1_152 q p P) (ec9761_2956_1_192 q p P))

private theorem ec9761_2956_1_245 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec9761_2956_1_49 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec9761_2956_1_18 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.add ec9761_2956_1_74 ec9761_2956_1_90) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_205 q p P (ec9761_2956_1_179 q p P (nat_lit 2) (ec9761_2956_1_191 q p P))

private theorem ec9761_2956_1_246 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.add ec9761_2956_1_74 ec9761_2956_1_90) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_245 q p P (ec9761_2956_1_37 q p).2.1

private theorem ec9761_2956_1_247 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9761_2956_1_168 q p P) (ec9761_2956_1_114 q p P) ec9761_2956_1_77 → @Eq Real (ec9761_2956_1_114 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec9761_2956_1_52 q p) (ec9761_2956_1_83 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.add ec9761_2956_1_119 ec9761_2956_1_77) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_176 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec9761_2956_1_52 q p) (ec9761_2956_1_83 P)) (ec9761_2956_1_114 q p P) ec9761_2956_1_119 ec9761_2956_1_77 (ec9761_2956_1_244 q p P)

private theorem ec9761_2956_1_248 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.mul (Nat.succ (nat_lit 15)) ec9761_2956_1_121) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_175 q p P ec9761_2956_1_121 Bool.false (nat_lit 15) (ec9761_2956_1_246 q p P)

private theorem ec9761_2956_1_249 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) ec9761_2956_1_127 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.add ec9761_2956_1_125 ec9761_2956_1_127) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_170 q p P ec9761_2956_1_125 ec9761_2956_1_127 Bool.false Bool.false (ec9761_2956_1_248 q p P)

private theorem ec9761_2956_1_250 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (ec9761_2956_1_56 q p) (ec9761_2956_1_83 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.add ec9761_2956_1_67 ec9761_2956_1_81) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_211 q p P (ec9761_2956_1_165 q p P ec9761_2956_1_35 (ec9761_2956_1_83 P) (ec9761_2956_1_152 q p P) (ec9761_2956_1_192 q p P))

private theorem ec9761_2956_1_251 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.eta q p) (@WithLp.ofLp (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → Real) P (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (nat_lit 0)))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.add ec9761_2956_1_67 ec9761_2956_1_81) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : @LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.eta q p) (@WithLp.ofLp (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → Real) P (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (nat_lit 0))))) ↦ ec9761_2956_1_250 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec9761_2956_1_53 q p) (ec9761_2956_1_80 P) h (ec9761_2956_1_184 q p))

private theorem ec9761_2956_1_252 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.eta q p) (@WithLp.ofLp (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → Real) P (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (nat_lit 0)))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.mul (Nat.succ (nat_lit 15)) ec9761_2956_1_117) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : @LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.eta q p) (@WithLp.ofLp (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → Real) P (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (nat_lit 0))))) ↦ ec9761_2956_1_175 q p P ec9761_2956_1_117 Bool.false (nat_lit 15) (ec9761_2956_1_251 q p P h)

private theorem ec9761_2956_1_253 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec9761_2956_1_56 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec9761_2956_1_49 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.add ec9761_2956_1_72 ec9761_2956_1_68) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_210 q p P (ec9761_2956_1_203 q p P)

private theorem ec9761_2956_1_254 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.add ec9761_2956_1_72 ec9761_2956_1_68) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_253 q p P (ec9761_2956_1_50 q p).1

private theorem ec9761_2956_1_255 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.eta q p) (@WithLp.ofLp (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → Real) P (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (nat_lit 0)))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) ec9761_2956_1_141 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.add ec9761_2956_1_118 ec9761_2956_1_141) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : @LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.eta q p) (@WithLp.ofLp (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → Real) P (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (nat_lit 0))))) ↦ ec9761_2956_1_170 q p P ec9761_2956_1_118 ec9761_2956_1_141 Bool.false Bool.false (ec9761_2956_1_252 q p P h)

private theorem ec9761_2956_1_256 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.mul (Nat.succ (nat_lit 15)) ec9761_2956_1_115) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_175 q p P ec9761_2956_1_115 Bool.false (nat_lit 15) (ec9761_2956_1_254 q p P)

private theorem ec9761_2956_1_257 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.add ec9761_2956_1_124 ec9761_2956_1_139) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_241 q p P (ec9761_2956_1_175 q p P ec9761_2956_1_138 Bool.false (nat_lit 63) (ec9761_2956_1_176 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec9761_2956_1_7) ec9761_2956_1_10 ec9761_2956_1_107 ec9761_2956_1_100 (ec9761_2956_1_174 q p P ec9761_2956_1_7 ec9761_2956_1_101 (nat_lit 4) (ec9761_2956_1_169 q p P ec9761_2956_1_57 ec9761_2956_1_7 (ec9761_2956_1_163 q p P) (ec9761_2956_1_167 q p P))) (ec9761_2956_1_165 q p P ec9761_2956_1_55 ec9761_2956_1_10 (ec9761_2956_1_161 q p P) (ec9761_2956_1_182 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 625) (nat_lit 4) (nat_lit 5) (@Eq.refl Bool Bool.true))))

private theorem ec9761_2956_1_258 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) ec9761_2956_1_131 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.add ec9761_2956_1_116 ec9761_2956_1_131) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_170 q p P ec9761_2956_1_116 ec9761_2956_1_131 Bool.false Bool.false (ec9761_2956_1_256 q p P)

private theorem ec9761_2956_1_259 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec9761_2956_1_48 ec9761_2956_1_19 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.add ec9761_2956_1_62 ec9761_2956_1_65) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_218 q p P (ec9761_2956_1_209 q p P)

private theorem ec9761_2956_1_260 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.add ec9761_2956_1_62 ec9761_2956_1_65) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_259 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec9761_2956_1_48 ec9761_2956_1_19 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo)

private theorem ec9761_2956_1_261 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.mul (Nat.succ (nat_lit 849)) ec9761_2956_1_110) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_175 q p P ec9761_2956_1_110 Bool.false (nat_lit 849) (ec9761_2956_1_260 q p P)

private theorem ec9761_2956_1_262 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.add ec9761_2956_1_135 ec9761_2956_1_143) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_217 q p P (ec9761_2956_1_225 q p P)

private theorem ec9761_2956_1_263 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) ec9761_2956_1_150 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.add ec9761_2956_1_153 ec9761_2956_1_150) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_170 q p P ec9761_2956_1_153 ec9761_2956_1_150 Bool.false Bool.false (ec9761_2956_1_262 q p P)

private theorem ec9761_2956_1_264 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec9761_2956_1_114 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec9761_2956_1_52 q p) (ec9761_2956_1_83 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.add ec9761_2956_1_119 ec9761_2956_1_77) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_247 q p P (ec9761_2956_1_165 q p P ec9761_2956_1_29 (ec9761_2956_1_114 q p P) (ec9761_2956_1_132 q p) (ec9761_2956_1_194 q p P))

private theorem ec9761_2956_1_265 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.add ec9761_2956_1_129 ec9761_2956_1_133) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_235 q p P (ec9761_2956_1_229 q p P)

private theorem ec9761_2956_1_266 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) ec9761_2956_1_151 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.add ec9761_2956_1_149 ec9761_2956_1_151) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_170 q p P ec9761_2956_1_149 ec9761_2956_1_151 Bool.false Bool.false (ec9761_2956_1_265 q p P)

private theorem ec9761_2956_1_267 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.eta q p) (@WithLp.ofLp (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → Real) P (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (nat_lit 0)))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.add ec9761_2956_1_119 ec9761_2956_1_77) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : @LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.eta q p) (@WithLp.ofLp (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → Real) P (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (nat_lit 0))))) ↦ ec9761_2956_1_264 q p P ((ec9761_2956_1_109 q p P).2.2.2.2.2.2.2.2.2.2.1 (ec9761_2956_1_186 q p P h))

private theorem ec9761_2956_1_268 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.eta q p) (@WithLp.ofLp (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → Real) P (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (nat_lit 0)))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.mul (Nat.succ (nat_lit 15)) ec9761_2956_1_140) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : @LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.eta q p) (@WithLp.ofLp (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → Real) P (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (nat_lit 0))))) ↦ ec9761_2956_1_175 q p P ec9761_2956_1_140 Bool.false (nat_lit 15) (ec9761_2956_1_267 q p P h)

private theorem ec9761_2956_1_269 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.add ec9761_2956_1_125 ec9761_2956_1_127) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_249 q p P (ec9761_2956_1_242 q p P)

private theorem ec9761_2956_1_270 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.add ec9761_2956_1_71 ec9761_2956_1_111) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_228 q p P (ec9761_2956_1_261 q p P)

private theorem ec9761_2956_1_271 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.add ec9761_2956_1_116 ec9761_2956_1_131) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_258 q p P (ec9761_2956_1_234 q p P)

private theorem ec9761_2956_1_272 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) ec9761_2956_1_147 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.add ec9761_2956_1_145 ec9761_2956_1_147) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_170 q p P ec9761_2956_1_145 ec9761_2956_1_147 Bool.false Bool.false (ec9761_2956_1_271 q p P)

private theorem ec9761_2956_1_273 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.add ec9761_2956_1_153 ec9761_2956_1_150) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_263 q p P (ec9761_2956_1_257 q p P)

private theorem ec9761_2956_1_274 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) ec9761_2956_1_159 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.add ec9761_2956_1_162 ec9761_2956_1_159) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_170 q p P ec9761_2956_1_162 ec9761_2956_1_159 Bool.false Bool.false (ec9761_2956_1_273 q p P)

private theorem ec9761_2956_1_275 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.eta q p) (@WithLp.ofLp (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → Real) P (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (nat_lit 0)))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.add ec9761_2956_1_118 ec9761_2956_1_141) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : @LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.eta q p) (@WithLp.ofLp (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → Real) P (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (nat_lit 0))))) ↦ ec9761_2956_1_255 q p P h (ec9761_2956_1_268 q p P h)

private theorem ec9761_2956_1_276 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.add ec9761_2956_1_145 ec9761_2956_1_147) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_272 q p P (ec9761_2956_1_269 q p P)

private theorem ec9761_2956_1_277 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.eta q p) (@WithLp.ofLp (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → Real) P (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (nat_lit 0)))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.add ec9761_2956_1_149 ec9761_2956_1_151) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : @LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.eta q p) (@WithLp.ofLp (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → Real) P (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (nat_lit 0))))) ↦ ec9761_2956_1_266 q p P (ec9761_2956_1_275 q p P h)

private theorem ec9761_2956_1_278 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.eta q p) (@WithLp.ofLp (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → Real) P (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (nat_lit 0)))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.add ec9761_2956_1_162 ec9761_2956_1_159) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : @LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.eta q p) (@WithLp.ofLp (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → Real) P (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (nat_lit 0))))) ↦ ec9761_2956_1_274 q p P (ec9761_2956_1_277 q p P h)

private theorem ec9761_2956_1_280 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9761_2956_1_168 q p P) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_170 q p P

private theorem ec9761_2956_1_282 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.eta q p) (@WithLp.ofLp (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → Real) P (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (nat_lit 0)))) → Not (@LT.lt Real Real.instLT (ec9761_2956_1_44 q p) (ec9761_2956_1_113 q p P)) → False :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : @LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.eta q p) (@WithLp.ofLp (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → Real) P (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (nat_lit 0))))) (h_1 : Not (@LT.lt Real Real.instLT (ec9761_2956_1_44 q p) (ec9761_2956_1_113 q p P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 10640) ec9761_2956_1_58 (ec9761_2956_1_164 q p P) (Nat.add ec9761_2956_1_178 ec9761_2956_1_180) (ec9761_2956_1_280 q p P ec9761_2956_1_178 ec9761_2956_1_180 Bool.true Bool.false (ec9761_2956_1_280 q p P ec9761_2956_1_148 ec9761_2956_1_157 Bool.true Bool.false (ec9761_2956_1_280 q p P ec9761_2956_1_123 ec9761_2956_1_136 Bool.false Bool.true (ec9761_2956_1_175 q p P ec9761_2956_1_120 Bool.false (nat_lit 15) (ec9761_2956_1_243 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec9761_2956_1_281 q p P) (ec9761_2956_1_279 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLt (ec9761_2956_1_279 q p) (ec9761_2956_1_281 q p P) h_1) (ec9761_2956_1_186 q p P h)))) (ec9761_2956_1_270 q p P)) (ec9761_2956_1_276 q p P)) (ec9761_2956_1_278 q p P h)) (@Eq.refl Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
private theorem gap_cost (h : p.eta ≤ P 0) : p.B ^ 4 < p.B ^ 10 * P 0 := by
  exact (@Classical.byContradiction (@LT.lt Real Real.instLT (ec9761_2956_1_44 q p) (ec9761_2956_1_113 q p P)) (ec9761_2956_1_282 q p P h))

theorem Kup_slope (h : p.eta ≤ P 0) (hU : p.Kup.support P ≤ p.B ^ 4) :
    2 * p.g < slope P := by
  by_contra! hs
  exact (p.gap_cost h).not_ge ((p.Kup_lower (p.eta_pos.trans_le h) hs).trans hU)

theorem Kdown_slope (h : p.eta ≤ P 0) (hD : p.Kdown.support P ≤ p.B ^ 4) :
    slope P < -(2 * p.g) := by
  by_contra! hs
  exact (p.gap_cost h).not_ge ((p.Kdown_lower (p.eta_pos.trans_le h) hs).trans hD)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Tangent_Psi
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instFintypeBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instInhabitedBin _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Window.trims_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.mem_retained _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A curved PL profile

We approximate the quadratic `(1 - 3 q η)t + η t²` on `[1,q]` using a finite
maximum of its tangents, as a variant of chord interpolation in t:sat.
This gives the same curvature gap (tangent-line version of t:chordgap).
-/

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

variable {q : ℕ} (p : Params q)

private theorem line_formula (a t : ℝ) :
    p.line a t = (1 - 3 * q * p.eta) * t + p.eta * (t ^ 2 - (t - a) ^ 2) := by
  unfold line slopeAt intercept
  ring

private theorem w0_small : p.w0 ≤ p.eta ∧ p.w0 ≤ 1 := by
  have hB : 1 ≤ p.B := le_trans (by norm_num) p.B_ge
  exact ⟨inv_anti₀ (by positivity)
      (pow_le_pow_right₀ hB (by decide)),
    inv_le_one_of_one_le₀ (one_le_pow₀ hB)⟩

-- Curvature gap. The nearest sample improves the value by more than ζ.
private theorem zeta_budget :
    p.zeta ≤ p.eta * (p.w0 ^ 2 - (p.w0 / 2) ^ 2) := by
  have hB := p.B_pos
  unfold zeta eta w0
  field_simp
  have : (2 : ℝ) ≤ p.B ^ 8 := by
    have h := p.B_ge
    exact le_trans (by linarith : (2 : ℝ) ≤ p.B)
      (le_self_pow₀ (by linarith) (by decide))
  linarith

private theorem gap {t a : ℝ} (ht : t ∈ Set.Icc 1 (q : ℝ)) (hd : p.w0 ≤ |t - a|) :
    p.line a t + p.zeta ≤ p.psi t := by
  obtain ⟨b, hb, hd'⟩ := p.samples_cover ht
  apply le_trans _ (p.line_le hb t)
  rw [line_formula, line_formula]
  have hη := p.eta_pos
  have h₁ := sq_le_sq.mpr (le_trans hd'.le (le_abs_self _))
  have h₂ := sq_le_sq.mpr (le_trans (abs_of_pos p.w0_pos).le hd)
  linear_combination p.zeta_budget + p.eta * h₁ + p.eta * h₂

theorem psi_cover : TangentCover p p.psi := by
  classical
  let s := p.samples.filter (· ∈ Set.Icc (1 + p.eta) (q - p.eta))
  let tan (a : s) : Tangent p p.psi :=
    have ha := (Finset.mem_filter.mp a.property).1
    { A := p.slopeAt a
      C := p.intercept a
      t0 := a
      t0_mem := (Finset.mem_filter.mp a.property).2
      A_mem := p.slope_mem ha
      C_nonpos := p.intercept_nonpos _
      support := fun t _ => p.line_le ha t
      gap := fun _ ht hd => p.gap ht hd }
  refine ⟨fun t ht => le_trans (p.psi_upper (by linarith [ht.1])) ht.2,
    s.attach.image tan, ?_⟩
  rintro t ⟨ht₁, ht₂⟩
  obtain ⟨a, ha, eq⟩ := p.active t
  have hη := p.eta_pos
  have hd : |t - a| < p.w0 := by
    by_contra! h
    have ht : t ∈ Set.Icc 1 (q : ℝ) := ⟨by linarith, by linarith⟩
    linarith [p.gap ht h, p.zeta_pos]
  have has : a ∈ s := by
    obtain ⟨_, _⟩ := abs_lt.mp (hd.trans_le p.w0_small.1)
    exact Finset.mem_filter.mpr ⟨ha, by constructor <;> linarith⟩
  exact ⟨tan ⟨a, has⟩, Finset.mem_image_of_mem _ (Finset.mem_attach _ _), eq.symm⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Tangent_Locate
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instFintypeBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instInhabitedBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Numerical localization

Here we prove t:loc's numerical core: the affine bound is dominated
globally, and possible shallowness against the bound is confined to a
zone which is additive in the degree. Profiles are measured in units of
the small parameter c.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {q : ℕ} {p : Params q} (l : Tangent p p.psi)

theorem aff_add (i j : ℕ) (P Q : Plane) :
    l.aff (i + j) (P + Q) = l.aff i P + l.aff j Q := by
  unfold aff
  push_cast
  simp only [PiLp.add_apply]
  ring

variable {l} {i j : ℕ} {P Q : Plane}

private theorem ec95076_2965_1_0 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B_ge q p

private theorem ec95076_2965_1_15 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_2965_1_4 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_2965_1_4 q p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_2965_1_4 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_2965_1_4 q p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_2965_1_4 q p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_2965_1_4 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_2965_1_4 q p) → @LE.le Real Real.instLE (ec95076_2965_1_4 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_2965_1_4 q p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec95076_2965_1_4 q p)

private theorem ec95076_2965_1_46 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_2965_1_4 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_2965_1_4 q p) ec95076_2965_1_20)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_2965_1_4 q p) ec95076_2965_1_20)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec95076_2965_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_2965_1_4 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_2965_1_4 q p) → @LE.le Real Real.instLE (ec95076_2965_1_4 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_2965_1_4 q p) ec95076_2965_1_20) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec95076_2965_1_15 q p ec95076_2965_1_20 (@Eq.refl Bool Bool.true)).2

private theorem ec95076_2965_1_61 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec95076_2965_1_56 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_2965_1_56 q p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_2965_1_56 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec95076_2965_1_56 q p))) (And (@LT.lt Real Real.instLT (ec95076_2965_1_56 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec95076_2965_1_56 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_2965_1_56 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec95076_2965_1_56 q p))) (@LE.le Real Real.instLE (ec95076_2965_1_56 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec95076_2965_1_56 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec95076_2965_1_56 q p)

private theorem ec95076_2965_1_71 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec95076_2965_1_54 ec95076_2965_1_19) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec95076_2965_1_19) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec95076_2965_1_19) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec95076_2965_1_54 ec95076_2965_1_19 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

private theorem ec95076_2965_1_116 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec95076_2965_1_17 ec95076_2965_1_105 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec95076_2965_1_17 ec95076_2965_1_105) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_2965_1_17 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40004) ec95076_2965_1_17 ec95076_2965_1_105

private theorem ec95076_2965_1_118 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec95076_2965_1_17 ec95076_2965_1_105 ec95076_2965_1_17 ec95076_2965_1_105 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40004) ec95076_2965_1_17 ec95076_2965_1_105

private theorem ec95076_2965_1_119 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec95076_2965_1_17 ec95076_2965_1_105 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec95076_2965_1_17 ec95076_2965_1_105) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_2965_1_17 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40004) ec95076_2965_1_17 ec95076_2965_1_105

private theorem ec95076_2965_1_126 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec95076_2965_1_63 q p) ec95076_2965_1_59) (ec95076_2965_1_63 q p) Bool.false (nat_lit 1) (nat_lit 2) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec95076_2965_1_63 q p) ec95076_2965_1_59 Bool.false (nat_lit 1) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec95076_2965_1_52 Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))

private theorem ec95076_2965_1_142 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_2965_1_18 (ec95076_2965_1_132 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec95076_2965_1_18 (ec95076_2965_1_132 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_2965_1_18 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec95076_2965_1_18 (ec95076_2965_1_132 q p)

private theorem ec95076_2965_1_143 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_2965_1_18 (ec95076_2965_1_132 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec95076_2965_1_18 (ec95076_2965_1_132 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_2965_1_18 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec95076_2965_1_18 (ec95076_2965_1_132 q p)

private theorem ec95076_2965_1_144 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_2965_1_18 (ec95076_2965_1_132 q p) ec95076_2965_1_18 (ec95076_2965_1_132 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec95076_2965_1_18 (ec95076_2965_1_132 q p)

private theorem ec95076_2965_1_163 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec95076_2965_1_17 ec95076_2965_1_105 ec95076_2965_1_6 ec95076_2965_1_39 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40004) ec95076_2965_1_17 ec95076_2965_1_105 ec95076_2965_1_6 ec95076_2965_1_82 ec95076_2965_1_39 ec95076_2965_1_118

private theorem ec95076_2965_1_173 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_2965_1_18 (ec95076_2965_1_132 q p) ec95076_2965_1_2 (ec95076_2965_1_113 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec95076_2965_1_18 (ec95076_2965_1_132 q p) ec95076_2965_1_2 (ec95076_2965_1_63 q p) (ec95076_2965_1_113 q p) (ec95076_2965_1_144 q p)

private theorem ec95076_2965_1_183 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30064) ec95076_2965_1_70 (ec95076_2965_1_182 q p) ec95076_2965_1_70 (ec95076_2965_1_182 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 30064) ec95076_2965_1_70 (ec95076_2965_1_182 q p)

private theorem ec95076_2965_1_184 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30064) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30064) ec95076_2965_1_70 (ec95076_2965_1_182 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30064) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30064) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30064) ec95076_2965_1_70 (ec95076_2965_1_182 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 30064) ec95076_2965_1_70 (ec95076_2965_1_182 q p)

private theorem ec95076_2965_1_185 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30064) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30064) ec95076_2965_1_70 (ec95076_2965_1_182 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30064) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30064) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30064) ec95076_2965_1_70 (ec95076_2965_1_182 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_2965_1_70 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 30064) ec95076_2965_1_70 (ec95076_2965_1_182 q p)

private theorem ec95076_2965_1_186 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30064) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30064) ec95076_2965_1_70 (ec95076_2965_1_182 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30064) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30064) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30064) ec95076_2965_1_70 (ec95076_2965_1_182 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_2965_1_70 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 30064) ec95076_2965_1_70 (ec95076_2965_1_182 q p)

private theorem ec95076_2965_1_188 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_2965_1_187 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_2965_1_187 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec95076_2965_1_187 q p)

private theorem ec95076_2965_1_189 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_2965_1_187 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_2965_1_187 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec95076_2965_1_187 q p)

private theorem ec95076_2965_1_190 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_2965_1_187 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_2965_1_187 q p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec95076_2965_1_187 q p)

private theorem ec95076_2965_1_191 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_2965_1_187 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_2965_1_187 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_2965_1_187 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec95076_2965_1_187 q p)

private theorem ec95076_2965_1_192 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_2965_1_187 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_2965_1_187 q p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec95076_2965_1_187 q p)

private theorem ec95076_2965_1_193 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_2965_1_187 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_2965_1_187 q p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec95076_2965_1_187 q p)

private theorem ec95076_2965_1_194 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_2965_1_187 q p)

private theorem ec95076_2965_1_195 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_2965_1_187 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_2965_1_187 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec95076_2965_1_187 q p)

private theorem ec95076_2965_1_196 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_2965_1_187 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_2965_1_187 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_2965_1_187 q p)

private theorem ec95076_2965_1_197 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec95076_2965_1_187 q p)

private theorem ec95076_2965_1_200 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30064) ec95076_2965_1_70 (ec95076_2965_1_182 q p) ec95076_2965_1_69 (ec95076_2965_1_179 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_184 q p ec95076_2965_1_69 ec95076_2965_1_12 (ec95076_2965_1_179 q p) (ec95076_2965_1_183 q p)

private theorem ec95076_2965_1_201 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_2965_1_82 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40004) ec95076_2965_1_17 ec95076_2965_1_105 (Nat.add ec95076_2965_1_43 ec95076_2965_1_53) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_2965_1_82 (nat_lit 0) (ec95076_2965_1_26 ec95076_2965_1_6) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec95076_2965_1_121) (ec95076_2965_1_119 ec95076_2965_1_6 ec95076_2965_1_82 ec95076_2965_1_39 ec95076_2965_1_118) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec95076_2965_1_121 ec95076_2965_1_43 ec95076_2965_1_53 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec95076_2965_1_121 ec95076_2965_1_35 Bool.true (nat_lit 9999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec95076_2965_1_121 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_2965_1_23 (nat_lit 0) ec95076_2965_1_29 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec95076_2965_1_121) (ec95076_2965_1_116 (nat_lit 1) ec95076_2965_1_23 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec95076_2965_1_163) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec95076_2965_1_121 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) ec95076_2965_1_23) ec95076_2965_1_82 ec95076_2965_1_36 ec95076_2965_1_37 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec95076_2965_1_121 ec95076_2965_1_23 ec95076_2965_1_30 (nat_lit 10000) (ec95076_2965_1_119 (nat_lit 1) ec95076_2965_1_23 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec95076_2965_1_163)) (ec95076_2965_1_116 ec95076_2965_1_6 ec95076_2965_1_82 ec95076_2965_1_39 ec95076_2965_1_118) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec95076_2965_1_82 ec95076_2965_1_23 Bool.false (nat_lit 10000) (nat_lit 0) ec95076_2965_1_71)))

private theorem ec95076_2965_1_202 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec95076_2965_1_56 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec95076_2965_1_61 q p).2.1 ((ec95076_2965_1_46 q p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_2965_1_82 (ec95076_2965_1_4 q p) ec95076_2965_1_201 (ec95076_2965_1_0 q p)))

private theorem ec95076_2965_1_203 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30064) ec95076_2965_1_70 (ec95076_2965_1_182 q p) ec95076_2965_1_67 (ec95076_2965_1_178 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_184 q p ec95076_2965_1_67 ec95076_2965_1_10 (ec95076_2965_1_178 q p) (ec95076_2965_1_200 q p)

private theorem ec95076_2965_1_204 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30064) ec95076_2965_1_70 (ec95076_2965_1_182 q p) ec95076_2965_1_64 (ec95076_2965_1_177 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_184 q p ec95076_2965_1_64 ec95076_2965_1_11 (ec95076_2965_1_177 q p) (ec95076_2965_1_203 q p)

private theorem ec95076_2965_1_205 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30064) ec95076_2965_1_70 (ec95076_2965_1_182 q p)) ec95076_2965_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_2965_1_70 ec95076_2965_1_64) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_186 q p ec95076_2965_1_64 ec95076_2965_1_11 (ec95076_2965_1_177 q p) (ec95076_2965_1_203 q p)

private theorem ec95076_2965_1_206 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30064) ec95076_2965_1_70 (ec95076_2965_1_182 q p) ec95076_2965_1_57 (ec95076_2965_1_176 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_184 q p ec95076_2965_1_57 ec95076_2965_1_9 (ec95076_2965_1_176 q p) (ec95076_2965_1_204 q p)

private theorem ec95076_2965_1_207 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30064) ec95076_2965_1_70 (ec95076_2965_1_182 q p) ec95076_2965_1_51 (ec95076_2965_1_174 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_184 q p ec95076_2965_1_51 ec95076_2965_1_13 (ec95076_2965_1_174 q p) (ec95076_2965_1_206 q p)

private theorem ec95076_2965_1_208 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30064) ec95076_2965_1_70 (ec95076_2965_1_182 q p) ec95076_2965_1_49 (ec95076_2965_1_171 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_184 q p ec95076_2965_1_49 (ec95076_2965_1_109 q p) (ec95076_2965_1_171 q p) (ec95076_2965_1_207 q p)

private theorem ec95076_2965_1_209 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30064) ec95076_2965_1_70 (ec95076_2965_1_182 q p) ec95076_2965_1_48 (ec95076_2965_1_166 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_184 q p ec95076_2965_1_48 ec95076_2965_1_87 (ec95076_2965_1_166 q p) (ec95076_2965_1_208 q p)

private theorem ec95076_2965_1_210 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30064) ec95076_2965_1_70 (ec95076_2965_1_182 q p) ec95076_2965_1_45 (ec95076_2965_1_164 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_184 q p ec95076_2965_1_45 (ec95076_2965_1_21 q p) (ec95076_2965_1_164 q p) (ec95076_2965_1_209 q p)

private theorem ec95076_2965_1_211 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30064) ec95076_2965_1_70 (ec95076_2965_1_182 q p)) (ec95076_2965_1_21 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_2965_1_70 ec95076_2965_1_45) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_186 q p ec95076_2965_1_45 (ec95076_2965_1_21 q p) (ec95076_2965_1_164 q p) (ec95076_2965_1_209 q p)

private theorem ec95076_2965_1_212 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30064) ec95076_2965_1_70 (ec95076_2965_1_182 q p) ec95076_2965_1_41 (ec95076_2965_1_157 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_184 q p ec95076_2965_1_41 (ec95076_2965_1_62 q p) (ec95076_2965_1_157 q p) (ec95076_2965_1_210 q p)

private theorem ec95076_2965_1_213 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30064) ec95076_2965_1_70 (ec95076_2965_1_182 q p) ec95076_2965_1_33 (ec95076_2965_1_150 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_184 q p ec95076_2965_1_33 (ec95076_2965_1_68 q p) (ec95076_2965_1_150 q p) (ec95076_2965_1_212 q p)

private theorem ec95076_2965_1_214 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30064) ec95076_2965_1_70 (ec95076_2965_1_182 q p) ec95076_2965_1_28 (ec95076_2965_1_124 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_184 q p ec95076_2965_1_28 (ec95076_2965_1_60 q p) (ec95076_2965_1_124 q p) (ec95076_2965_1_213 q p)

private theorem ec95076_2965_1_215 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30064) ec95076_2965_1_70 (ec95076_2965_1_182 q p) ec95076_2965_1_14 ec95076_2965_1_86 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_184 q p ec95076_2965_1_14 (ec95076_2965_1_66 q p) ec95076_2965_1_86 (ec95076_2965_1_214 q p)

private theorem ec95076_2965_1_216 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30064) ec95076_2965_1_70 (ec95076_2965_1_182 q p) ec95076_2965_1_1 ec95076_2965_1_40 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_184 q p ec95076_2965_1_1 ec95076_2965_1_58 ec95076_2965_1_40 (ec95076_2965_1_215 q p)

private theorem ec95076_2965_1_217 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30064) ec95076_2965_1_70 (ec95076_2965_1_182 q p)) ec95076_2965_1_58 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_2965_1_70 ec95076_2965_1_1) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_186 q p ec95076_2965_1_1 ec95076_2965_1_58 ec95076_2965_1_40 (ec95076_2965_1_215 q p)

private theorem ec95076_2965_1_218 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30064) ec95076_2965_1_70 (ec95076_2965_1_182 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec95076_2965_1_58) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_2965_1_70 ec95076_2965_1_1) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_185 q p ec95076_2965_1_1 ec95076_2965_1_58 ec95076_2965_1_40 (ec95076_2965_1_215 q p)

private theorem ec95076_2965_1_219 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_2965_1_187 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_2965_1_60 q p)) ec95076_2965_1_85 → @Eq Real (ec95076_2965_1_66 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_2965_1_60 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_79 ec95076_2965_1_85) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_192 q p (ec95076_2965_1_66 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_2965_1_60 q p)) ec95076_2965_1_79 ec95076_2965_1_85 (ec95076_2965_1_185 q p ec95076_2965_1_14 (ec95076_2965_1_66 q p) ec95076_2965_1_86 (ec95076_2965_1_214 q p))

private theorem ec95076_2965_1_220 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30064) ec95076_2965_1_70 (ec95076_2965_1_182 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec95076_2965_1_23) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_2965_1_70 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_185 q p (nat_lit 1) ec95076_2965_1_23 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 30064)) (ec95076_2965_1_216 q p)

private theorem ec95076_2965_1_221 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30064) ec95076_2965_1_70 (ec95076_2965_1_182 q p)) ec95076_2965_1_23 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_2965_1_70 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_186 q p (nat_lit 1) ec95076_2965_1_23 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 30064)) (ec95076_2965_1_216 q p)

private theorem ec95076_2965_1_222 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_2965_1_187 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec95076_2965_1_58)) (Nat.mul (nat_lit 594) ec95076_2965_1_77) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_196 q p ec95076_2965_1_58 ec95076_2965_1_77 (nat_lit 594) (ec95076_2965_1_218 q p)

private theorem ec95076_2965_1_223 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_2965_1_187 q p) ec95076_2965_1_11 ec95076_2965_1_107 → @Eq Real ec95076_2965_1_11 ec95076_2965_1_58 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_77 ec95076_2965_1_107) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_193 q p ec95076_2965_1_58 ec95076_2965_1_11 ec95076_2965_1_77 ec95076_2965_1_107 (ec95076_2965_1_218 q p)

private theorem ec95076_2965_1_224 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_2965_1_187 q p) ec95076_2965_1_58 ec95076_2965_1_76 → @Eq Real ec95076_2965_1_58 ec95076_2965_1_23 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_75 ec95076_2965_1_76) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_193 q p ec95076_2965_1_23 ec95076_2965_1_58 ec95076_2965_1_75 ec95076_2965_1_76 (ec95076_2965_1_220 q p)

private theorem ec95076_2965_1_225 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_2965_1_187 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec95076_2965_1_12) ec95076_2965_1_117 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec95076_2965_1_58) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec95076_2965_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_80 ec95076_2965_1_117) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_190 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec95076_2965_1_58) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec95076_2965_1_12) ec95076_2965_1_80 ec95076_2965_1_117 (ec95076_2965_1_222 q p)

private theorem ec95076_2965_1_226 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_2965_1_23 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add (nat_lit 0) ec95076_2965_1_74) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_189 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_2965_1_23 (nat_lit 0) ec95076_2965_1_74 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec95076_2965_1_187 q p)) (ec95076_2965_1_221 q p)

private theorem ec95076_2965_1_227 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add (nat_lit 0) ec95076_2965_1_74) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_226 q p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec95076_2965_1_228 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec95076_2965_1_87 ec95076_2965_1_13 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_101 ec95076_2965_1_95) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_193 q p ec95076_2965_1_13 ec95076_2965_1_87 ec95076_2965_1_101 ec95076_2965_1_95 (ec95076_2965_1_185 q p ec95076_2965_1_51 ec95076_2965_1_13 (ec95076_2965_1_174 q p) (ec95076_2965_1_206 q p)) (ec95076_2965_1_186 q p ec95076_2965_1_48 ec95076_2965_1_87 (ec95076_2965_1_166 q p) (ec95076_2965_1_208 q p))

private theorem ec95076_2965_1_229 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_101 ec95076_2965_1_95) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_228 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec95076_2965_1_82 Bool.false (nat_lit 10000) (nat_lit 1) ec95076_2965_1_71)

private theorem ec95076_2965_1_230 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.mul (Nat.succ (nat_lit 2533)) ec95076_2965_1_78) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_197 q p ec95076_2965_1_78 Bool.true (nat_lit 2533) (ec95076_2965_1_227 q p)

private theorem ec95076_2965_1_231 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec95076_2965_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec95076_2965_1_24 ec95076_2965_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_154 ec95076_2965_1_100) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_193 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec95076_2965_1_24 ec95076_2965_1_10) ec95076_2965_1_13 ec95076_2965_1_154 ec95076_2965_1_100 (ec95076_2965_1_191 q p ec95076_2965_1_24 ec95076_2965_1_10 ec95076_2965_1_111 ec95076_2965_1_110 (ec95076_2965_1_196 q p ec95076_2965_1_11 ec95076_2965_1_108 (nat_lit 4) (ec95076_2965_1_185 q p ec95076_2965_1_64 ec95076_2965_1_11 (ec95076_2965_1_177 q p) (ec95076_2965_1_203 q p))) (ec95076_2965_1_185 q p ec95076_2965_1_67 ec95076_2965_1_10 (ec95076_2965_1_178 q p) (ec95076_2965_1_200 q p))) (ec95076_2965_1_186 q p ec95076_2965_1_51 ec95076_2965_1_13 (ec95076_2965_1_174 q p) (ec95076_2965_1_206 q p))

private theorem ec95076_2965_1_232 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_154 ec95076_2965_1_100) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_231 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true))

private theorem ec95076_2965_1_233 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.mul (Nat.succ (nat_lit 191)) ec95076_2965_1_147) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_197 q p ec95076_2965_1_147 Bool.false (nat_lit 191) (ec95076_2965_1_229 q p)

private theorem ec95076_2965_1_234 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) ec95076_2965_1_123 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_83 ec95076_2965_1_123) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_194 q p ec95076_2965_1_83 ec95076_2965_1_123 Bool.true Bool.false (ec95076_2965_1_230 q p)

private theorem ec95076_2965_1_235 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.mul (Nat.succ (nat_lit 191)) ec95076_2965_1_161) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_197 q p ec95076_2965_1_161 Bool.false (nat_lit 191) (ec95076_2965_1_232 q p)

private theorem ec95076_2965_1_236 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_2965_1_187 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_2965_1_68 q p) ec95076_2965_1_9)) (Nat.add ec95076_2965_1_89 ec95076_2965_1_103) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_191 q p (ec95076_2965_1_68 q p) ec95076_2965_1_9 ec95076_2965_1_89 ec95076_2965_1_103 (ec95076_2965_1_185 q p ec95076_2965_1_33 (ec95076_2965_1_68 q p) (ec95076_2965_1_150 q p) (ec95076_2965_1_212 q p)) (ec95076_2965_1_185 q p ec95076_2965_1_57 ec95076_2965_1_9 (ec95076_2965_1_176 q p) (ec95076_2965_1_204 q p))

private theorem ec95076_2965_1_237 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec95076_2965_1_58) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec95076_2965_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_80 ec95076_2965_1_117) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_225 q p (ec95076_2965_1_188 q p ec95076_2965_1_12 ec95076_2965_1_115 (nat_lit 256) (ec95076_2965_1_186 q p ec95076_2965_1_69 ec95076_2965_1_12 (ec95076_2965_1_179 q p) (ec95076_2965_1_183 q p)))

private theorem ec95076_2965_1_238 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_80 ec95076_2965_1_117) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_237 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)).1

private theorem ec95076_2965_1_239 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) ec95076_2965_1_162 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_148 ec95076_2965_1_162) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_194 q p ec95076_2965_1_148 ec95076_2965_1_162 Bool.false Bool.false (ec95076_2965_1_233 q p)

private theorem ec95076_2965_1_240 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_2965_1_187 q p) (ec95076_2965_1_109 q p) ec95076_2965_1_99 → @Eq Real (ec95076_2965_1_109 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_2965_1_68 q p) ec95076_2965_1_9) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_140 ec95076_2965_1_99) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_193 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_2965_1_68 q p) ec95076_2965_1_9) (ec95076_2965_1_109 q p) ec95076_2965_1_140 ec95076_2965_1_99 (ec95076_2965_1_236 q p)

private theorem ec95076_2965_1_241 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.mul (Nat.succ (nat_lit 2)) ec95076_2965_1_146) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_197 q p ec95076_2965_1_146 Bool.false (nat_lit 2) (ec95076_2965_1_238 q p)

private theorem ec95076_2965_1_242 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec95076_2965_1_11 ec95076_2965_1_58 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_77 ec95076_2965_1_107) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_223 q p (ec95076_2965_1_205 q p)

private theorem ec95076_2965_1_243 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_77 ec95076_2965_1_107) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_242 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

private theorem ec95076_2965_1_244 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec95076_2965_1_87 (ec95076_2965_1_21 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_94 ec95076_2965_1_93) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_190 q p ec95076_2965_1_87 (ec95076_2965_1_21 q p) ec95076_2965_1_94 ec95076_2965_1_93 (ec95076_2965_1_185 q p ec95076_2965_1_48 ec95076_2965_1_87 (ec95076_2965_1_166 q p) (ec95076_2965_1_208 q p)) (ec95076_2965_1_211 q p)

private theorem ec95076_2965_1_245 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.mul (Nat.succ (nat_lit 751)) ec95076_2965_1_135) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_197 q p ec95076_2965_1_135 Bool.false (nat_lit 751) (ec95076_2965_1_243 q p)

private theorem ec95076_2965_1_246 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_94 ec95076_2965_1_93) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_244 q p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec95076_2965_1_82 (ec95076_2965_1_4 q p) (ec95076_2965_1_0 q p) ec95076_2965_1_201)

private theorem ec95076_2965_1_247 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (ec95076_2965_1_109 q p) (ec95076_2965_1_66 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_98 ec95076_2965_1_81) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_189 q p (ec95076_2965_1_109 q p) (ec95076_2965_1_66 q p) ec95076_2965_1_98 ec95076_2965_1_81 (ec95076_2965_1_185 q p ec95076_2965_1_49 (ec95076_2965_1_109 q p) (ec95076_2965_1_171 q p) (ec95076_2965_1_207 q p)) (ec95076_2965_1_186 q p ec95076_2965_1_14 (ec95076_2965_1_66 q p) ec95076_2965_1_86 (ec95076_2965_1_214 q p))

private theorem ec95076_2965_1_248 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec95076_2965_1_62 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec95076_2965_1_21 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_90 ec95076_2965_1_96) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_192 q p (ec95076_2965_1_62 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec95076_2965_1_21 q p)) ec95076_2965_1_90 ec95076_2965_1_96 (ec95076_2965_1_185 q p ec95076_2965_1_41 (ec95076_2965_1_62 q p) (ec95076_2965_1_157 q p) (ec95076_2965_1_210 q p)) (ec95076_2965_1_188 q p (ec95076_2965_1_21 q p) ec95076_2965_1_93 (nat_lit 3) (ec95076_2965_1_211 q p))

private theorem ec95076_2965_1_249 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_90 ec95076_2965_1_96) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_248 q p (ec95076_2965_1_46 q p).2.1

private theorem ec95076_2965_1_250 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.mul (Nat.succ (nat_lit 191)) ec95076_2965_1_137) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_197 q p ec95076_2965_1_137 Bool.false (nat_lit 191) (ec95076_2965_1_246 q p)

private theorem ec95076_2965_1_251 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.mul (Nat.succ (nat_lit 15)) ec95076_2965_1_136) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_197 q p ec95076_2965_1_136 Bool.false (nat_lit 15) (ec95076_2965_1_249 q p)

private theorem ec95076_2965_1_252 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) ec95076_2965_1_159 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_141 ec95076_2965_1_159) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_194 q p ec95076_2965_1_141 ec95076_2965_1_159 Bool.false Bool.false (ec95076_2965_1_250 q p)

private theorem ec95076_2965_1_253 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec95076_2965_1_60 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 15) (ec95076_2965_1_21 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_97 ec95076_2965_1_84) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_193 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 15) (ec95076_2965_1_21 q p)) (ec95076_2965_1_60 q p) ec95076_2965_1_97 ec95076_2965_1_84 (ec95076_2965_1_196 q p (ec95076_2965_1_21 q p) ec95076_2965_1_92 (nat_lit 15) (ec95076_2965_1_185 q p ec95076_2965_1_45 (ec95076_2965_1_21 q p) (ec95076_2965_1_164 q p) (ec95076_2965_1_209 q p))) (ec95076_2965_1_186 q p ec95076_2965_1_28 (ec95076_2965_1_60 q p) (ec95076_2965_1_124 q p) (ec95076_2965_1_213 q p))

private theorem ec95076_2965_1_254 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_97 ec95076_2965_1_84) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_253 q p (ec95076_2965_1_15 q p ec95076_2965_1_16 (@Eq.refl Bool Bool.true)).2.2.1

private theorem ec95076_2965_1_255 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec95076_2965_1_68 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_2965_1_62 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_91 ec95076_2965_1_88) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_193 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_2965_1_62 q p)) (ec95076_2965_1_68 q p) ec95076_2965_1_91 ec95076_2965_1_88 (ec95076_2965_1_195 q p (ec95076_2965_1_62 q p) ec95076_2965_1_91 (ec95076_2965_1_186 q p ec95076_2965_1_41 (ec95076_2965_1_62 q p) (ec95076_2965_1_157 q p) (ec95076_2965_1_210 q p))) (ec95076_2965_1_186 q p ec95076_2965_1_33 (ec95076_2965_1_68 q p) (ec95076_2965_1_150 q p) (ec95076_2965_1_212 q p))

private theorem ec95076_2965_1_256 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_91 ec95076_2965_1_88) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_255 q p (ec95076_2965_1_61 q p).1

private theorem ec95076_2965_1_257 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.mul (Nat.succ (nat_lit 15)) ec95076_2965_1_130) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_197 q p ec95076_2965_1_130 Bool.false (nat_lit 15) (ec95076_2965_1_254 q p)

private theorem ec95076_2965_1_258 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.mul (Nat.succ (nat_lit 15)) ec95076_2965_1_128) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_197 q p ec95076_2965_1_128 Bool.false (nat_lit 15) (ec95076_2965_1_256 q p)

private theorem ec95076_2965_1_259 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) ec95076_2965_1_139 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_133 ec95076_2965_1_139) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_194 q p ec95076_2965_1_133 ec95076_2965_1_139 Bool.false Bool.false (ec95076_2965_1_257 q p)

private theorem ec95076_2965_1_260 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec95076_2965_1_66 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_2965_1_60 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_79 ec95076_2965_1_85) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_219 q p (ec95076_2965_1_185 q p ec95076_2965_1_28 (ec95076_2965_1_60 q p) (ec95076_2965_1_124 q p) (ec95076_2965_1_213 q p))

private theorem ec95076_2965_1_261 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_79 ec95076_2965_1_85) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_260 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec95076_2965_1_55 q p)).1

private theorem ec95076_2965_1_262 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec95076_2965_1_109 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_2965_1_68 q p) ec95076_2965_1_9) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_140 ec95076_2965_1_99) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_240 q p (ec95076_2965_1_186 q p ec95076_2965_1_49 (ec95076_2965_1_109 q p) (ec95076_2965_1_171 q p) (ec95076_2965_1_207 q p))

private theorem ec95076_2965_1_263 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.mul (Nat.succ (nat_lit 15)) ec95076_2965_1_125) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_197 q p ec95076_2965_1_125 Bool.false (nat_lit 15) (ec95076_2965_1_261 q p)

private theorem ec95076_2965_1_264 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_156 ec95076_2965_1_149) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_194 q p ec95076_2965_1_156 ec95076_2965_1_149 Bool.false Bool.false (ec95076_2965_1_197 q p ec95076_2965_1_155 Bool.false (nat_lit 191) (ec95076_2965_1_193 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec95076_2965_1_12) ec95076_2965_1_10 ec95076_2965_1_120 ec95076_2965_1_112 (ec95076_2965_1_196 q p ec95076_2965_1_12 ec95076_2965_1_114 (nat_lit 4) (ec95076_2965_1_185 q p ec95076_2965_1_69 ec95076_2965_1_12 (ec95076_2965_1_179 q p) (ec95076_2965_1_183 q p))) (ec95076_2965_1_186 q p ec95076_2965_1_67 ec95076_2965_1_10 (ec95076_2965_1_178 q p) (ec95076_2965_1_200 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 625) (nat_lit 4) (nat_lit 5) (@Eq.refl Bool Bool.true)))) (ec95076_2965_1_241 q p)

private theorem ec95076_2965_1_265 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) ec95076_2965_1_131 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_127 ec95076_2965_1_131) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_194 q p ec95076_2965_1_127 ec95076_2965_1_131 Bool.false Bool.false (ec95076_2965_1_263 q p)

private theorem ec95076_2965_1_266 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) ec95076_2965_1_170 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_169 ec95076_2965_1_170) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_194 q p ec95076_2965_1_169 ec95076_2965_1_170 Bool.false Bool.false (ec95076_2965_1_264 q p)

private theorem ec95076_2965_1_267 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec95076_2965_1_58 ec95076_2965_1_23 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_75 ec95076_2965_1_76) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_224 q p (ec95076_2965_1_217 q p)

private theorem ec95076_2965_1_268 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_75 ec95076_2965_1_76) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_267 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec95076_2965_1_58 ec95076_2965_1_23 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo)

private theorem ec95076_2965_1_269 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_140 ec95076_2965_1_99) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_262 q p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec95076_2965_1_106 q p) (ec95076_2965_1_63 q p) Bool.false (nat_lit 1) (nat_lit 2) (ec95076_2965_1_126 q p) (@Eq.refl Bool Bool.true)).1 (ec95076_2965_1_202 q p))

private theorem ec95076_2965_1_270 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.mul (Nat.succ (nat_lit 2533)) ec95076_2965_1_122) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_197 q p ec95076_2965_1_122 Bool.false (nat_lit 2533) (ec95076_2965_1_268 q p)

private theorem ec95076_2965_1_271 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.mul (Nat.succ (nat_lit 15)) ec95076_2965_1_158) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_197 q p ec95076_2965_1_158 Bool.false (nat_lit 15) (ec95076_2965_1_269 q p)

private theorem ec95076_2965_1_272 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_153 ec95076_2965_1_138) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_194 q p ec95076_2965_1_153 ec95076_2965_1_138 Bool.false Bool.false (ec95076_2965_1_197 q p ec95076_2965_1_151 Bool.false (nat_lit 15) (ec95076_2965_1_193 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec95076_2965_1_11) ec95076_2965_1_9 ec95076_2965_1_107 ec95076_2965_1_104 (ec95076_2965_1_195 q p ec95076_2965_1_11 ec95076_2965_1_107 (ec95076_2965_1_205 q p)) (ec95076_2965_1_186 q p ec95076_2965_1_57 ec95076_2965_1_9 (ec95076_2965_1_176 q p) (ec95076_2965_1_204 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv Bool.true (nat_lit 2)))) (ec95076_2965_1_245 q p)

private theorem ec95076_2965_1_273 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_148 ec95076_2965_1_162) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_239 q p (ec95076_2965_1_235 q p)

private theorem ec95076_2965_1_274 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) ec95076_2965_1_168 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_172 ec95076_2965_1_168) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_194 q p ec95076_2965_1_172 ec95076_2965_1_168 Bool.false Bool.false (ec95076_2965_1_273 q p)

private theorem ec95076_2965_1_275 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_83 ec95076_2965_1_123) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_234 q p (ec95076_2965_1_270 q p)

private theorem ec95076_2965_1_276 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_133 ec95076_2965_1_139) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_259 q p (ec95076_2965_1_251 q p)

private theorem ec95076_2965_1_277 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_127 ec95076_2965_1_131) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_265 q p (ec95076_2965_1_258 q p)

private theorem ec95076_2965_1_278 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_141 ec95076_2965_1_159) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_252 q p (ec95076_2965_1_271 q p)

private theorem ec95076_2965_1_279 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) ec95076_2965_1_165 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_160 ec95076_2965_1_165) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_194 q p ec95076_2965_1_160 ec95076_2965_1_165 Bool.false Bool.false (ec95076_2965_1_277 q p)

private theorem ec95076_2965_1_280 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_172 ec95076_2965_1_168) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_274 q p (ec95076_2965_1_272 q p)

private theorem ec95076_2965_1_281 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) ec95076_2965_1_180 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_181 ec95076_2965_1_180) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_194 q p ec95076_2965_1_181 ec95076_2965_1_180 Bool.false Bool.false (ec95076_2965_1_280 q p)

private theorem ec95076_2965_1_282 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_169 ec95076_2965_1_170) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_266 q p (ec95076_2965_1_278 q p)

private theorem ec95076_2965_1_283 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_160 ec95076_2965_1_165) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_279 q p (ec95076_2965_1_276 q p)

private theorem ec95076_2965_1_284 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_181 ec95076_2965_1_180) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_281 q p (ec95076_2965_1_282 q p)

private theorem ec95076_2965_1_285 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_2965_1_18 (ec95076_2965_1_132 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec95076_2965_1_18 (ec95076_2965_1_132 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_2965_1_18 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_143 q p

private theorem ec95076_2965_1_286 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_2965_1_18 (ec95076_2965_1_132 q p) ec95076_2965_1_18 (ec95076_2965_1_132 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_144 q p

private theorem ec95076_2965_1_290 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_2965_1_18 (ec95076_2965_1_132 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec95076_2965_1_18 (ec95076_2965_1_132 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_2965_1_18 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_142 q p

private theorem ec95076_2965_1_292 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_194 q p

private theorem ec95076_2965_1_293 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_2965_1_18 (ec95076_2965_1_132 q p) ec95076_2965_1_2 (ec95076_2965_1_113 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_173 q p

private theorem ec95076_2965_1_295 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec95076_2965_1_65 q p) (ec95076_2965_1_102 q p)) → False :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec95076_2965_1_65 q p) (ec95076_2965_1_102 q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 30064) ec95076_2965_1_70 (ec95076_2965_1_182 q p) (Nat.add ec95076_2965_1_198 ec95076_2965_1_199) (ec95076_2965_1_292 q p ec95076_2965_1_198 ec95076_2965_1_199 Bool.true Bool.false (ec95076_2965_1_292 q p ec95076_2965_1_167 ec95076_2965_1_175 Bool.true Bool.false (ec95076_2965_1_292 q p ec95076_2965_1_134 ec95076_2965_1_152 Bool.true Bool.true (ec95076_2965_1_197 q p ec95076_2965_1_129 Bool.true (nat_lit 15) (ec95076_2965_1_247 q p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec95076_2965_1_287 q p) (ec95076_2965_1_294 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec95076_2965_1_294 q p) (ec95076_2965_1_102 q p) h) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec95076_2965_1_18 (ec95076_2965_1_132 q p) (Nat.add ec95076_2965_1_42 ec95076_2965_1_50) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec95076_2965_1_287 q p) (nat_lit 0) (ec95076_2965_1_27 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec95076_2965_1_288 q p)) (ec95076_2965_1_285 q p (nat_lit 1) (ec95076_2965_1_287 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec95076_2965_1_293 q p)) (nat_lit 1) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_2965_1_288 q p) ec95076_2965_1_42 ec95076_2965_1_50 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec95076_2965_1_288 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec95076_2965_1_289 q p) (nat_lit 0) ec95076_2965_1_32 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec95076_2965_1_288 q p)) (ec95076_2965_1_290 q p ec95076_2965_1_2 (ec95076_2965_1_289 q p) (ec95076_2965_1_291 q p) (ec95076_2965_1_286 q p)) (ec95076_2965_1_202 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec95076_2965_1_288 q p) (ec95076_2965_1_289 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec95076_2965_1_287 q p)) ec95076_2965_1_38 ec95076_2965_1_34 (ec95076_2965_1_285 q p ec95076_2965_1_2 (ec95076_2965_1_289 q p) (ec95076_2965_1_291 q p) (ec95076_2965_1_286 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec95076_2965_1_288 q p) (ec95076_2965_1_287 q p) ec95076_2965_1_31 (nat_lit 2) (ec95076_2965_1_290 q p (nat_lit 1) (ec95076_2965_1_287 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec95076_2965_1_293 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec95076_2965_1_287 q p) (ec95076_2965_1_289 q p) Bool.false (nat_lit 1) (nat_lit 1) (ec95076_2965_1_126 q p)))))))) (ec95076_2965_1_275 q p)) (ec95076_2965_1_283 q p)) (ec95076_2965_1_284 q p)) (@Eq.refl Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem zone_strip : l.zone i ⊆ l.strip i := by
  rintro P ⟨h, -⟩
  exact le_trans h.le (by 
                            exact (@Classical.byContradiction (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec95076_2965_1_65 q p) (ec95076_2965_1_102 q p)) (ec95076_2965_1_295 q p)))

theorem zone_one (hi : 1 ≤ i) (h : P ∈ l.zone i) : 1 ≤ P 0 :=
  hz_one hi (zone_band_q846 h).1

/-! ### The degree-zero controller -/

private theorem ec95076_12065_1_24 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B_ge q p

private theorem ec95076_12065_1_31 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), @Even Nat instAddNat n → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_12065_1_8 q p) n)) (@LT.lt Real Real.instLT (ec95076_12065_1_8 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_12065_1_8 q p) n)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec95076_12065_1_8 q p)

private theorem ec95076_12065_1_53 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.true Bool.false Bool.false (nat_lit 0)

private theorem ec95076_12065_1_54 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_12065_1_8 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_12065_1_8 q p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_12065_1_8 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_12065_1_8 q p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_12065_1_8 q p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_12065_1_8 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_12065_1_8 q p) → @LE.le Real Real.instLE (ec95076_12065_1_8 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_12065_1_8 q p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec95076_12065_1_8 q p)

private theorem ec95076_12065_1_64 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) y) :=
  ec95076_12065_1_53 (nat_lit 1)

private theorem ec95076_12065_1_120 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 625) (nat_lit 4) (nat_lit 5) (@Eq.refl Bool Bool.true)

private theorem ec95076_12065_1_132 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec95076_12065_1_86) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec95076_12065_1_86 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec95076_12065_1_86 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1956) ec95076_12065_1_86 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec95076_12065_1_86 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 1956) ec95076_12065_1_86

private theorem ec95076_12065_1_134 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec95076_12065_1_86), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec95076_12065_1_86 s ec95076_12065_1_86 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1956) ec95076_12065_1_86

private theorem ec95076_12065_1_136 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec95076_12065_1_94) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec95076_12065_1_94

private theorem ec95076_12065_1_143 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec95076_12065_1_86) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec95076_12065_1_86 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec95076_12065_1_86 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_86 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1956) ec95076_12065_1_86

private theorem ec95076_12065_1_146 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec95076_12065_1_94) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec95076_12065_1_94 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_94 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec95076_12065_1_94

private theorem ec95076_12065_1_149 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec95076_12065_1_94) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec95076_12065_1_94 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec95076_12065_1_94 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 16) ec95076_12065_1_94 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec95076_12065_1_94 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 16) ec95076_12065_1_94

private theorem ec95076_12065_1_164 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec95076_12065_1_94) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec95076_12065_1_94 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_94 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec95076_12065_1_94

private theorem ec95076_12065_1_170 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec95076_12065_1_94), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 s ec95076_12065_1_94 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec95076_12065_1_94

private theorem ec95076_12065_1_173 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec95076_12065_1_86) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec95076_12065_1_86 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec95076_12065_1_86 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_86 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1956) ec95076_12065_1_86

private theorem ec95076_12065_1_174 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec95076_12065_1_86) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec95076_12065_1_86 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec95076_12065_1_86 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1956) ec95076_12065_1_86

private theorem ec95076_12065_1_250 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_12065_1_8 q p) ec95076_12065_1_38) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec95076_12065_1_31 q p ec95076_12065_1_38 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 1))).1

private theorem ec95076_12065_1_255 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)

private theorem ec95076_12065_1_256 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)).1

private theorem ec95076_12065_1_300 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_12065_1_8 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_12065_1_8 q p) ec95076_12065_1_45)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_12065_1_8 q p) ec95076_12065_1_45)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec95076_12065_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_12065_1_8 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_12065_1_8 q p) → @LE.le Real Real.instLE (ec95076_12065_1_8 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_12065_1_8 q p) ec95076_12065_1_45) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec95076_12065_1_54 q p ec95076_12065_1_45 (@Eq.refl Bool Bool.true)).2

private theorem ec95076_12065_1_302 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_12065_1_8 q p) ec95076_12065_1_38)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec95076_12065_1_38 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_12065_1_8 q p))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec95076_12065_1_54 q p ec95076_12065_1_38 (@Eq.refl Bool Bool.true)).2.2.1

private theorem ec95076_12065_1_303 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_12065_1_8 q p) ec95076_12065_1_45)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec95076_12065_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_12065_1_8 q p))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec95076_12065_1_300 q p).2.1

private theorem ec95076_12065_1_404 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) ec95076_12065_1_61 (ec95076_12065_1_352 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec95076_12065_1_61 (ec95076_12065_1_352 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule ec95076_12065_1_61 (ec95076_12065_1_352 q p)

private theorem ec95076_12065_1_418 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec95076_12065_1_350 ec95076_12065_1_45) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec95076_12065_1_45) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec95076_12065_1_45) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec95076_12065_1_350 ec95076_12065_1_45 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

private theorem ec95076_12065_1_447 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec95076_12065_1_358) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec95076_12065_1_61)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec95076_12065_1_358 ec95076_12065_1_61 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo

private theorem ec95076_12065_1_480 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7312) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec95076_12065_1_95 ec95076_12065_1_443 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7312) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7312) ec95076_12065_1_95 ec95076_12065_1_443) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_95 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 7312) ec95076_12065_1_95 ec95076_12065_1_443

private theorem ec95076_12065_1_481 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7312) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec95076_12065_1_95 ec95076_12065_1_443 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7312) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec95076_12065_1_95 ec95076_12065_1_443 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 7312) ec95076_12065_1_95 ec95076_12065_1_443

private theorem ec95076_12065_1_482 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7312) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec95076_12065_1_95 ec95076_12065_1_443 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7312) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7312) ec95076_12065_1_95 ec95076_12065_1_443) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_95 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 7312) ec95076_12065_1_95 ec95076_12065_1_443

private theorem ec95076_12065_1_483 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec95076_12065_1_95 ec95076_12065_1_443 ec95076_12065_1_95 ec95076_12065_1_443 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 7312) ec95076_12065_1_95 ec95076_12065_1_443

private theorem ec95076_12065_1_486 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec95076_12065_1_485 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec95076_12065_1_485 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec95076_12065_1_485

private theorem ec95076_12065_1_488 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec95076_12065_1_485 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec95076_12065_1_485 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec95076_12065_1_485

private theorem ec95076_12065_1_490 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec95076_12065_1_485 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec95076_12065_1_485 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec95076_12065_1_485

private theorem ec95076_12065_1_494 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2768900) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2768900) ec95076_12065_1_46 (ec95076_12065_1_464 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2768900) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2768900) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2768900) ec95076_12065_1_46 (ec95076_12065_1_464 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_46 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2768900) ec95076_12065_1_46 (ec95076_12065_1_464 q p)

private theorem ec95076_12065_1_498 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2768900) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2768900) ec95076_12065_1_46 (ec95076_12065_1_464 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2768900) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2768900) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2768900) ec95076_12065_1_46 (ec95076_12065_1_464 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_46 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2768900) ec95076_12065_1_46 (ec95076_12065_1_464 q p)

private theorem ec95076_12065_1_500 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2768900) ec95076_12065_1_46 (ec95076_12065_1_464 q p) ec95076_12065_1_46 (ec95076_12065_1_464 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2768900) ec95076_12065_1_46 (ec95076_12065_1_464 q p)

private theorem ec95076_12065_1_501 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_495 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_495 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_495 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec95076_12065_1_495 q p)

private theorem ec95076_12065_1_532 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec95076_12065_1_165 ec95076_12065_1_502 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec95076_12065_1_165 ec95076_12065_1_502 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2468) ec95076_12065_1_165 ec95076_12065_1_502

private theorem ec95076_12065_1_534 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec95076_12065_1_165 ec95076_12065_1_502 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2468) ec95076_12065_1_165 ec95076_12065_1_502) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_165 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2468) ec95076_12065_1_165 ec95076_12065_1_502

private theorem ec95076_12065_1_535 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec95076_12065_1_165 ec95076_12065_1_502 ec95076_12065_1_165 ec95076_12065_1_502 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2468) ec95076_12065_1_165 ec95076_12065_1_502

private theorem ec95076_12065_1_536 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec95076_12065_1_165 ec95076_12065_1_502 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2468) ec95076_12065_1_165 ec95076_12065_1_502) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_165 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2468) ec95076_12065_1_165 ec95076_12065_1_502

private theorem ec95076_12065_1_537 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec95076_12065_1_533 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec95076_12065_1_533 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec95076_12065_1_533

private theorem ec95076_12065_1_539 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec95076_12065_1_533 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec95076_12065_1_533 y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec95076_12065_1_533 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec95076_12065_1_533

private theorem ec95076_12065_1_540 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec95076_12065_1_533 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec95076_12065_1_533 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec95076_12065_1_533

private theorem ec95076_12065_1_541 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec95076_12065_1_533 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec95076_12065_1_533 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec95076_12065_1_533

private theorem ec95076_12065_1_542 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec95076_12065_1_533 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec95076_12065_1_533 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec95076_12065_1_533 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec95076_12065_1_533

private theorem ec95076_12065_1_543 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec95076_12065_1_77 ec95076_12065_1_512 ec95076_12065_1_77 ec95076_12065_1_512 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5776) ec95076_12065_1_77 ec95076_12065_1_512

private theorem ec95076_12065_1_544 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec95076_12065_1_77 ec95076_12065_1_512 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec95076_12065_1_77 ec95076_12065_1_512 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5776) ec95076_12065_1_77 ec95076_12065_1_512

private theorem ec95076_12065_1_546 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec95076_12065_1_77 ec95076_12065_1_512 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec95076_12065_1_77 ec95076_12065_1_512) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_77 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5776) ec95076_12065_1_77 ec95076_12065_1_512

private theorem ec95076_12065_1_548 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec95076_12065_1_453 q p) (ec95076_12065_1_365 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_12065_1_453 q p) (ec95076_12065_1_365 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec95076_12065_1_453 q p) (ec95076_12065_1_365 q p)

private theorem ec95076_12065_1_549 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec95076_12065_1_77 ec95076_12065_1_512 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec95076_12065_1_77 ec95076_12065_1_512) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_77 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5776) ec95076_12065_1_77 ec95076_12065_1_512

private theorem ec95076_12065_1_551 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec95076_12065_1_547 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec95076_12065_1_547 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec95076_12065_1_547

private theorem ec95076_12065_1_552 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec95076_12065_1_547 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec95076_12065_1_547 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec95076_12065_1_547

private theorem ec95076_12065_1_553 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec95076_12065_1_547 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec95076_12065_1_547 y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec95076_12065_1_547 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec95076_12065_1_547

private theorem ec95076_12065_1_554 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73248) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73248) ec95076_12065_1_87 (ec95076_12065_1_524 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73248) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73248) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73248) ec95076_12065_1_87 (ec95076_12065_1_524 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_87 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 73248) ec95076_12065_1_87 (ec95076_12065_1_524 q p)

private theorem ec95076_12065_1_557 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7440) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7440) ec95076_12065_1_74 (ec95076_12065_1_523 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7440) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7440) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7440) ec95076_12065_1_74 (ec95076_12065_1_523 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_74 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 7440) ec95076_12065_1_74 (ec95076_12065_1_523 q p)

private theorem ec95076_12065_1_558 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73248) ec95076_12065_1_87 (ec95076_12065_1_524 q p) ec95076_12065_1_87 (ec95076_12065_1_524 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 73248) ec95076_12065_1_87 (ec95076_12065_1_524 q p)

private theorem ec95076_12065_1_559 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7440) ec95076_12065_1_74 (ec95076_12065_1_523 q p) ec95076_12065_1_74 (ec95076_12065_1_523 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 7440) ec95076_12065_1_74 (ec95076_12065_1_523 q p)

private theorem ec95076_12065_1_560 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7440) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7440) ec95076_12065_1_74 (ec95076_12065_1_523 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7440) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7440) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7440) ec95076_12065_1_74 (ec95076_12065_1_523 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_74 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 7440) ec95076_12065_1_74 (ec95076_12065_1_523 q p)

private theorem ec95076_12065_1_562 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7440) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7440) ec95076_12065_1_74 (ec95076_12065_1_523 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7440) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7440) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7440) ec95076_12065_1_74 (ec95076_12065_1_523 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 7440) ec95076_12065_1_74 (ec95076_12065_1_523 q p)

private theorem ec95076_12065_1_563 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec95076_12065_1_40 ec95076_12065_1_528 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec95076_12065_1_40 ec95076_12065_1_528) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_40 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40004) ec95076_12065_1_40 ec95076_12065_1_528

private theorem ec95076_12065_1_564 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3784) ec95076_12065_1_98 (ec95076_12065_1_521 q p) ec95076_12065_1_98 (ec95076_12065_1_521 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3784) ec95076_12065_1_98 (ec95076_12065_1_521 q p)

private theorem ec95076_12065_1_565 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73248) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73248) ec95076_12065_1_87 (ec95076_12065_1_524 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73248) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73248) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73248) ec95076_12065_1_87 (ec95076_12065_1_524 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_87 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 73248) ec95076_12065_1_87 (ec95076_12065_1_524 q p)

private theorem ec95076_12065_1_566 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3784) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3784) ec95076_12065_1_98 (ec95076_12065_1_521 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3784) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3784) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3784) ec95076_12065_1_98 (ec95076_12065_1_521 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_98 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3784) ec95076_12065_1_98 (ec95076_12065_1_521 q p)

private theorem ec95076_12065_1_567 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3784) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3784) ec95076_12065_1_98 (ec95076_12065_1_521 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3784) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3784) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3784) ec95076_12065_1_98 (ec95076_12065_1_521 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3784) ec95076_12065_1_98 (ec95076_12065_1_521 q p)

private theorem ec95076_12065_1_568 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3784) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3784) ec95076_12065_1_98 (ec95076_12065_1_521 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3784) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3784) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3784) ec95076_12065_1_98 (ec95076_12065_1_521 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_98 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3784) ec95076_12065_1_98 (ec95076_12065_1_521 q p)

private theorem ec95076_12065_1_569 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec95076_12065_1_40 ec95076_12065_1_528 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec95076_12065_1_40 ec95076_12065_1_528) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_40 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40004) ec95076_12065_1_40 ec95076_12065_1_528

private theorem ec95076_12065_1_570 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73248) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73248) ec95076_12065_1_87 (ec95076_12065_1_524 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73248) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73248) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73248) ec95076_12065_1_87 (ec95076_12065_1_524 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 73248) ec95076_12065_1_87 (ec95076_12065_1_524 q p)

private theorem ec95076_12065_1_572 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec95076_12065_1_40 ec95076_12065_1_528 ec95076_12065_1_40 ec95076_12065_1_528 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40004) ec95076_12065_1_40 ec95076_12065_1_528

private theorem ec95076_12065_1_573 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_571 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_571 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_12065_1_571 q p)

private theorem ec95076_12065_1_574 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_556 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_556 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_12065_1_556 q p)

private theorem ec95076_12065_1_575 :
    @LE.le Real Real.instLE ec95076_12065_1_61 ec95076_12065_1_358 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec95076_12065_1_358 ec95076_12065_1_61 ec95076_12065_1_447

private theorem ec95076_12065_1_577 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_556 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_556 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec95076_12065_1_556 q p)

private theorem ec95076_12065_1_578 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_571 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_571 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec95076_12065_1_571 q p)

private theorem ec95076_12065_1_579 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_561 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_561 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec95076_12065_1_561 q p)

private theorem ec95076_12065_1_580 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_556 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_556 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec95076_12065_1_556 q p)

private theorem ec95076_12065_1_581 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_561 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_561 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec95076_12065_1_561 q p)

private theorem ec95076_12065_1_582 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_571 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_571 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec95076_12065_1_571 q p)

private theorem ec95076_12065_1_583 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_561 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_561 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_12065_1_561 q p)

private theorem ec95076_12065_1_584 :
    @LE.le Real Real.instLE ec95076_12065_1_358 ec95076_12065_1_61 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec95076_12065_1_358 ec95076_12065_1_61 ec95076_12065_1_447

private theorem ec95076_12065_1_596 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec95076_12065_1_465) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec95076_12065_1_465 Bool.false (nat_lit 10000) (nat_lit 1) ec95076_12065_1_418

private theorem ec95076_12065_1_600 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115605568) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115605568) ec95076_12065_1_96 (ec95076_12065_1_589 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115605568) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115605568) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 115605568) ec95076_12065_1_96 (ec95076_12065_1_589 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_96 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 115605568) ec95076_12065_1_96 (ec95076_12065_1_589 q p)

private theorem ec95076_12065_1_603 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec95076_12065_1_86 ec95076_12065_1_588 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec95076_12065_1_86 ec95076_12065_1_588) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_86 d) :=
  ec95076_12065_1_143 ec95076_12065_1_588

private theorem ec95076_12065_1_604 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec95076_12065_1_86 ec95076_12065_1_588 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec95076_12065_1_86 ec95076_12065_1_588 d t :=
  ec95076_12065_1_174 ec95076_12065_1_588

private theorem ec95076_12065_1_605 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115605568) ec95076_12065_1_96 (ec95076_12065_1_589 q p) ec95076_12065_1_96 (ec95076_12065_1_589 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 115605568) ec95076_12065_1_96 (ec95076_12065_1_589 q p)

private theorem ec95076_12065_1_606 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec95076_12065_1_86 ec95076_12065_1_588 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec95076_12065_1_86 ec95076_12065_1_588) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_86 d) :=
  ec95076_12065_1_173 ec95076_12065_1_588

private theorem ec95076_12065_1_607 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115605568) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115605568) ec95076_12065_1_96 (ec95076_12065_1_589 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115605568) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115605568) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 115605568) ec95076_12065_1_96 (ec95076_12065_1_589 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_96 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 115605568) ec95076_12065_1_96 (ec95076_12065_1_589 q p)

private theorem ec95076_12065_1_608 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec95076_12065_1_86 ec95076_12065_1_588 ec95076_12065_1_86 ec95076_12065_1_588 :=
  ec95076_12065_1_134 ec95076_12065_1_588

private theorem ec95076_12065_1_609 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115605568) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115605568) ec95076_12065_1_96 (ec95076_12065_1_589 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115605568) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115605568) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115605568) ec95076_12065_1_96 (ec95076_12065_1_589 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 115605568) ec95076_12065_1_96 (ec95076_12065_1_589 q p)

private theorem ec95076_12065_1_610 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_601 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_601 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec95076_12065_1_601 q p)

private theorem ec95076_12065_1_611 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec95076_12065_1_86 (ec95076_12065_1_591 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec95076_12065_1_86 (ec95076_12065_1_591 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_86 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_173 (ec95076_12065_1_591 q p)

private theorem ec95076_12065_1_612 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec95076_12065_1_86 (ec95076_12065_1_591 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec95076_12065_1_86 (ec95076_12065_1_591 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_174 (ec95076_12065_1_591 q p)

private theorem ec95076_12065_1_614 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_601 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_601 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_12065_1_601 q p)

private theorem ec95076_12065_1_615 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec95076_12065_1_86 (ec95076_12065_1_591 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec95076_12065_1_86 (ec95076_12065_1_591 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_86 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_143 (ec95076_12065_1_591 q p)

private theorem ec95076_12065_1_616 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec95076_12065_1_86 (ec95076_12065_1_591 q p) ec95076_12065_1_86 (ec95076_12065_1_591 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_134 (ec95076_12065_1_591 q p)

private theorem ec95076_12065_1_617 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec95076_12065_1_602 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec95076_12065_1_602 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec95076_12065_1_602

private theorem ec95076_12065_1_618 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec95076_12065_1_602 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec95076_12065_1_602 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec95076_12065_1_602

private theorem ec95076_12065_1_619 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_601 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_601 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec95076_12065_1_601 q p)

private theorem ec95076_12065_1_620 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_613 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_613 q p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_613 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec95076_12065_1_613 q p)

private theorem ec95076_12065_1_621 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_613 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_613 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_12065_1_613 q p)

private theorem ec95076_12065_1_625 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_613 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_613 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec95076_12065_1_613 q p)

private theorem ec95076_12065_1_631 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8532) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8532) ec95076_12065_1_91 (ec95076_12065_1_597 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8532) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8532) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8532) ec95076_12065_1_91 (ec95076_12065_1_597 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_91 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8532) ec95076_12065_1_91 (ec95076_12065_1_597 q p)

private theorem ec95076_12065_1_632 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8532) ec95076_12065_1_91 (ec95076_12065_1_597 q p) ec95076_12065_1_91 (ec95076_12065_1_597 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8532) ec95076_12065_1_91 (ec95076_12065_1_597 q p)

private theorem ec95076_12065_1_634 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8532) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8532) ec95076_12065_1_91 (ec95076_12065_1_597 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8532) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8532) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8532) ec95076_12065_1_91 (ec95076_12065_1_597 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_91 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8532) ec95076_12065_1_91 (ec95076_12065_1_597 q p)

private theorem ec95076_12065_1_635 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8532) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8532) ec95076_12065_1_91 (ec95076_12065_1_597 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8532) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8532) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8532) ec95076_12065_1_91 (ec95076_12065_1_597 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8532) ec95076_12065_1_91 (ec95076_12065_1_597 q p)

private theorem ec95076_12065_1_638 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_629 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_629 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec95076_12065_1_629 q p)

private theorem ec95076_12065_1_644 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_12065_1_80 (ec95076_12065_1_622 q p) ec95076_12065_1_80 (ec95076_12065_1_622 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec95076_12065_1_80 (ec95076_12065_1_622 q p)

private theorem ec95076_12065_1_645 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_12065_1_80 (ec95076_12065_1_622 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec95076_12065_1_80 (ec95076_12065_1_622 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_80 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec95076_12065_1_80 (ec95076_12065_1_622 q p)

private theorem ec95076_12065_1_646 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_623 q p) ec95076_12065_1_94 (ec95076_12065_1_623 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_170 (ec95076_12065_1_623 q p)

private theorem ec95076_12065_1_647 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_623 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_623 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_94 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_146 (ec95076_12065_1_623 q p)

private theorem ec95076_12065_1_648 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_623 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_623 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_94 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_164 (ec95076_12065_1_623 q p)

private theorem ec95076_12065_1_649 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_623 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_623 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_136 (ec95076_12065_1_623 q p)

private theorem ec95076_12065_1_651 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_12065_1_80 (ec95076_12065_1_622 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_12065_1_80 (ec95076_12065_1_622 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec95076_12065_1_80 (ec95076_12065_1_622 q p)

private theorem ec95076_12065_1_653 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_12065_1_80 (ec95076_12065_1_622 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec95076_12065_1_80 (ec95076_12065_1_622 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_80 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec95076_12065_1_80 (ec95076_12065_1_622 q p)

private theorem ec95076_12065_1_655 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_650 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec95076_12065_1_650 q p)

private theorem ec95076_12065_1_656 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_650 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_650 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_650 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_12065_1_650 q p)

private theorem ec95076_12065_1_658 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12259964326927113589125711584710181102159796136776302592) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_88 (ec95076_12065_1_636 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12259964326927113589125711584710181102159796136776302592) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12259964326927113589125711584710181102159796136776302592) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_88 (ec95076_12065_1_636 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_88 (ec95076_12065_1_636 q p)

private theorem ec95076_12065_1_659 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_88 (ec95076_12065_1_636 q p) ec95076_12065_1_88 (ec95076_12065_1_636 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_88 (ec95076_12065_1_636 q p)

private theorem ec95076_12065_1_661 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12259964326927113589125711584710181102159796136776302592) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_88 (ec95076_12065_1_636 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12259964326927113589125711584710181102159796136776302592) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12259964326927113589125711584710181102159796136776302592) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_88 (ec95076_12065_1_636 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_88 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_88 (ec95076_12065_1_636 q p)

private theorem ec95076_12065_1_662 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12259964326927113589125711584710181102159796136776302592) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_88 (ec95076_12065_1_636 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12259964326927113589125711584710181102159796136776302592) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12259964326927113589125711584710181102159796136776302592) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_88 (ec95076_12065_1_636 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_88 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_88 (ec95076_12065_1_636 q p)

private theorem ec95076_12065_1_664 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_660 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_660 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_660 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec95076_12065_1_660 q p)

private theorem ec95076_12065_1_665 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_660 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_660 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec95076_12065_1_660 q p)

private theorem ec95076_12065_1_666 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_660 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_660 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_12065_1_660 q p)

private theorem ec95076_12065_1_667 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_660 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_660 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_660 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_12065_1_660 q p)

private theorem ec95076_12065_1_668 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_601 q p) ec95076_12065_1_61 ec95076_12065_1_152 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_601 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec95076_12065_1_61) (Nat.mul n ec95076_12065_1_152) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_619 q p ec95076_12065_1_61 ec95076_12065_1_152

private theorem ec95076_12065_1_672 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9556) ec95076_12065_1_139 (ec95076_12065_1_654 q p) ec95076_12065_1_139 (ec95076_12065_1_654 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 9556) ec95076_12065_1_139 (ec95076_12065_1_654 q p)

private theorem ec95076_12065_1_674 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9556) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9556) ec95076_12065_1_139 (ec95076_12065_1_654 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9556) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9556) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9556) ec95076_12065_1_139 (ec95076_12065_1_654 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_139 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 9556) ec95076_12065_1_139 (ec95076_12065_1_654 q p)

private theorem ec95076_12065_1_675 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9556) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9556) ec95076_12065_1_139 (ec95076_12065_1_654 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9556) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9556) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9556) ec95076_12065_1_139 (ec95076_12065_1_654 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_139 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 9556) ec95076_12065_1_139 (ec95076_12065_1_654 q p)

private theorem ec95076_12065_1_676 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9556) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9556) ec95076_12065_1_139 (ec95076_12065_1_654 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9556) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9556) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9556) ec95076_12065_1_139 (ec95076_12065_1_654 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 9556) ec95076_12065_1_139 (ec95076_12065_1_654 q p)

private theorem ec95076_12065_1_677 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_673 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_673 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_12065_1_673 q p)

private theorem ec95076_12065_1_678 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_673 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_673 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_673 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_12065_1_673 q p)

private theorem ec95076_12065_1_679 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_673 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_673 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec95076_12065_1_673 q p)

private theorem ec95076_12065_1_680 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_673 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_673 q p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_673 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec95076_12065_1_673 q p)

private theorem ec95076_12065_1_681 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_673 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec95076_12065_1_673 q p)

private theorem ec95076_12065_1_689 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec95076_12065_1_95 ec95076_12065_1_443 ec95076_12065_1_57 ec95076_12065_1_355 :=
  ec95076_12065_1_481 ec95076_12065_1_57 ec95076_12065_1_34 ec95076_12065_1_355 ec95076_12065_1_483

private theorem ec95076_12065_1_692 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1764) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1764) ec95076_12065_1_97 (ec95076_12065_1_690 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1764) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1764) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1764) ec95076_12065_1_97 (ec95076_12065_1_690 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1764) ec95076_12065_1_97 (ec95076_12065_1_690 q p)

private theorem ec95076_12065_1_693 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1764) ec95076_12065_1_97 (ec95076_12065_1_690 q p) ec95076_12065_1_97 (ec95076_12065_1_690 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1764) ec95076_12065_1_97 (ec95076_12065_1_690 q p)

private theorem ec95076_12065_1_694 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1764) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1764) ec95076_12065_1_97 (ec95076_12065_1_690 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1764) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1764) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1764) ec95076_12065_1_97 (ec95076_12065_1_690 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_97 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1764) ec95076_12065_1_97 (ec95076_12065_1_690 q p)

private theorem ec95076_12065_1_697 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1764) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1764) ec95076_12065_1_97 (ec95076_12065_1_690 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1764) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1764) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1764) ec95076_12065_1_97 (ec95076_12065_1_690 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_97 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1764) ec95076_12065_1_97 (ec95076_12065_1_690 q p)

private theorem ec95076_12065_1_698 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_695 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_695 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec95076_12065_1_695 q p)

private theorem ec95076_12065_1_699 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2768900) ec95076_12065_1_46 (ec95076_12065_1_464 q p) ec95076_12065_1_12 ec95076_12065_1_215 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2768900) ec95076_12065_1_46 (ec95076_12065_1_464 q p) ec95076_12065_1_12 (ec95076_12065_1_352 q p) ec95076_12065_1_215 (ec95076_12065_1_500 q p)

private theorem ec95076_12065_1_700 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_695 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_695 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_12065_1_695 q p)

private theorem ec95076_12065_1_705 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p) ec95076_12065_1_178 (ec95076_12065_1_701 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p)

private theorem ec95076_12065_1_706 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3460) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3460) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3460) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_178 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p)

private theorem ec95076_12065_1_707 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3460) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3460) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3460) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p)

private theorem ec95076_12065_1_708 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3460) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3460) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3460) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_178 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p)

private theorem ec95076_12065_1_710 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_709 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_709 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_709 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec95076_12065_1_709 q p)

private theorem ec95076_12065_1_711 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_709 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_709 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec95076_12065_1_709 q p)

private theorem ec95076_12065_1_712 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_709 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_709 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec95076_12065_1_709 q p)

private theorem ec95076_12065_1_713 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_709 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_709 q p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_709 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec95076_12065_1_709 q p)

private theorem ec95076_12065_1_714 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_709 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_709 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_709 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_12065_1_709 q p)

private theorem ec95076_12065_1_715 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_704 q p) ec95076_12065_1_94 (ec95076_12065_1_704 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_170 (ec95076_12065_1_704 q p)

private theorem ec95076_12065_1_716 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_704 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_704 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_136 (ec95076_12065_1_704 q p)

private theorem ec95076_12065_1_718 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_704 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_704 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_94 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_146 (ec95076_12065_1_704 q p)

private theorem ec95076_12065_1_719 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_704 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_704 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_94 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_164 (ec95076_12065_1_704 q p)

private theorem ec95076_12065_1_721 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec95076_12065_1_165 ec95076_12065_1_502 ec95076_12065_1_73 ec95076_12065_1_438 :=
  ec95076_12065_1_532 ec95076_12065_1_73 ec95076_12065_1_30 ec95076_12065_1_438 ec95076_12065_1_535

private theorem ec95076_12065_1_723 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec95076_12065_1_77 ec95076_12065_1_512 ec95076_12065_1_55 ec95076_12065_1_468 :=
  ec95076_12065_1_544 ec95076_12065_1_55 ec95076_12065_1_34 ec95076_12065_1_468 ec95076_12065_1_543

private theorem ec95076_12065_1_724 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 664613997892458157812832414654791680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 664613997892458157812832414654791680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 664613997892458157812832414654791680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_147 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p)

private theorem ec95076_12065_1_725 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 664613997892458157812832414654791680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 664613997892458157812832414654791680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 664613997892458157812832414654791680) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p)

private theorem ec95076_12065_1_727 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 664613997892458157812832414654791680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 664613997892458157812832414654791680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 664613997892458157812832414654791680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_147 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p)

private theorem ec95076_12065_1_728 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p) ec95076_12065_1_147 (ec95076_12065_1_720 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p)

private theorem ec95076_12065_1_729 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_726 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_726 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_12065_1_726 q p)

private theorem ec95076_12065_1_730 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_726 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_726 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_726 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec95076_12065_1_726 q p)

private theorem ec95076_12065_1_731 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_726 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_726 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_726 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_12065_1_726 q p)

private theorem ec95076_12065_1_732 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_726 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_726 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec95076_12065_1_726 q p)

private theorem ec95076_12065_1_733 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73248) ec95076_12065_1_87 (ec95076_12065_1_524 q p) ec95076_12065_1_59 (ec95076_12065_1_470 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_570 q p ec95076_12065_1_59 (ec95076_12065_1_44 q p) (ec95076_12065_1_470 q p) (ec95076_12065_1_558 q p)

private theorem ec95076_12065_1_735 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3784) ec95076_12065_1_98 (ec95076_12065_1_521 q p) ec95076_12065_1_39 (ec95076_12065_1_471 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_567 q p ec95076_12065_1_39 (ec95076_12065_1_44 q p) (ec95076_12065_1_471 q p) (ec95076_12065_1_564 q p)

private theorem ec95076_12065_1_736 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7440) ec95076_12065_1_74 (ec95076_12065_1_523 q p) ec95076_12065_1_37 (ec95076_12065_1_474 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_562 q p ec95076_12065_1_37 (ec95076_12065_1_44 q p) (ec95076_12065_1_474 q p) (ec95076_12065_1_559 q p)

private theorem ec95076_12065_1_737 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec95076_12065_1_95 ec95076_12065_1_443 ec95076_12065_1_5 ec95076_12065_1_219 :=
  ec95076_12065_1_481 ec95076_12065_1_5 ec95076_12065_1_30 ec95076_12065_1_219 ec95076_12065_1_689

private theorem ec95076_12065_1_738 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec95076_12065_1_40 ec95076_12065_1_528 ec95076_12065_1_23 ec95076_12065_1_228 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40004) ec95076_12065_1_40 ec95076_12065_1_528 ec95076_12065_1_23 ec95076_12065_1_465 ec95076_12065_1_228 ec95076_12065_1_572

private theorem ec95076_12065_1_739 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2768900) ec95076_12065_1_46 (ec95076_12065_1_464 q p)) ec95076_12065_1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_46 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_498 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2768900)) (ec95076_12065_1_699 q p)

private theorem ec95076_12065_1_744 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115605568) ec95076_12065_1_96 (ec95076_12065_1_589 q p) ec95076_12065_1_56 (ec95076_12065_1_472 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_609 q p ec95076_12065_1_56 (ec95076_12065_1_352 q p) (ec95076_12065_1_472 q p) (ec95076_12065_1_605 q p)

private theorem ec95076_12065_1_745 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec95076_12065_1_86 ec95076_12065_1_588 ec95076_12065_1_51 ec95076_12065_1_531 :=
  ec95076_12065_1_604 ec95076_12065_1_51 ec95076_12065_1_33 ec95076_12065_1_531 ec95076_12065_1_608

private theorem ec95076_12065_1_746 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec95076_12065_1_86 (ec95076_12065_1_591 q p) ec95076_12065_1_51 ec95076_12065_1_531 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_612 q p ec95076_12065_1_51 (ec95076_12065_1_44 q p) ec95076_12065_1_531 (ec95076_12065_1_616 q p)

private theorem ec95076_12065_1_747 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8532) ec95076_12065_1_91 (ec95076_12065_1_597 q p) ec95076_12065_1_35 (ec95076_12065_1_491 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_635 q p ec95076_12065_1_35 (ec95076_12065_1_360 q p) (ec95076_12065_1_491 q p) (ec95076_12065_1_632 q p)

private theorem ec95076_12065_1_748 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec95076_12065_1_165 ec95076_12065_1_502 ec95076_12065_1_36 ec95076_12065_1_351 :=
  ec95076_12065_1_532 ec95076_12065_1_36 ec95076_12065_1_32 ec95076_12065_1_351 ec95076_12065_1_721

private theorem ec95076_12065_1_750 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_12065_1_80 (ec95076_12065_1_622 q p) ec95076_12065_1_52 (ec95076_12065_1_516 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_651 q p ec95076_12065_1_52 (ec95076_12065_1_352 q p) (ec95076_12065_1_516 q p) (ec95076_12065_1_644 q p)

private theorem ec95076_12065_1_751 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_623 q p)) (ec95076_12065_1_352 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_94 ec95076_12065_1_58) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_647 q p ec95076_12065_1_58 (ec95076_12065_1_352 q p) (ec95076_12065_1_518 q p) (ec95076_12065_1_646 q p)

private theorem ec95076_12065_1_752 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_623 q p) ec95076_12065_1_58 (ec95076_12065_1_518 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_649 q p ec95076_12065_1_58 (ec95076_12065_1_352 q p) (ec95076_12065_1_518 q p) (ec95076_12065_1_646 q p)

private theorem ec95076_12065_1_753 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec95076_12065_1_77 ec95076_12065_1_512 ec95076_12065_1_1 ec95076_12065_1_226 :=
  ec95076_12065_1_544 ec95076_12065_1_1 ec95076_12065_1_358 ec95076_12065_1_226 ec95076_12065_1_723

private theorem ec95076_12065_1_755 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_88 (ec95076_12065_1_636 q p) ec95076_12065_1_43 (ec95076_12065_1_514 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_658 q p ec95076_12065_1_43 (ec95076_12065_1_365 q p) (ec95076_12065_1_514 q p) (ec95076_12065_1_659 q p)

private theorem ec95076_12065_1_757 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7440) ec95076_12065_1_74 (ec95076_12065_1_523 q p) ec95076_12065_1_21 ec95076_12065_1_243 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_562 q p ec95076_12065_1_21 (ec95076_12065_1_362 q p) ec95076_12065_1_243 (ec95076_12065_1_736 q p)

private theorem ec95076_12065_1_758 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73248) ec95076_12065_1_87 (ec95076_12065_1_524 q p) ec95076_12065_1_2 ec95076_12065_1_189 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_570 q p ec95076_12065_1_2 (ec95076_12065_1_360 q p) ec95076_12065_1_189 (ec95076_12065_1_733 q p)

private theorem ec95076_12065_1_759 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3784) ec95076_12065_1_98 (ec95076_12065_1_521 q p) ec95076_12065_1_28 ec95076_12065_1_242 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_567 q p ec95076_12065_1_28 (ec95076_12065_1_361 q p) ec95076_12065_1_242 (ec95076_12065_1_735 q p)

private theorem ec95076_12065_1_760 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9556) ec95076_12065_1_139 (ec95076_12065_1_654 q p) ec95076_12065_1_84 (ec95076_12065_1_538 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_676 q p ec95076_12065_1_84 ec95076_12065_1_358 (ec95076_12065_1_538 q p) (ec95076_12065_1_672 q p)

private theorem ec95076_12065_1_762 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec95076_12065_1_165 ec95076_12065_1_502 ec95076_12065_1_17 ec95076_12065_1_223 :=
  ec95076_12065_1_532 ec95076_12065_1_17 ec95076_12065_1_33 ec95076_12065_1_223 ec95076_12065_1_748

private theorem ec95076_12065_1_765 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115605568) ec95076_12065_1_96 (ec95076_12065_1_589 q p) ec95076_12065_1_11 ec95076_12065_1_234 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_609 q p ec95076_12065_1_11 (ec95076_12065_1_361 q p) ec95076_12065_1_234 (ec95076_12065_1_744 q p)

private theorem ec95076_12065_1_766 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec95076_12065_1_86 ec95076_12065_1_588 ec95076_12065_1_3 ec95076_12065_1_230 :=
  ec95076_12065_1_604 ec95076_12065_1_3 ec95076_12065_1_475 ec95076_12065_1_230 ec95076_12065_1_745

private theorem ec95076_12065_1_767 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec95076_12065_1_86 (ec95076_12065_1_591 q p) ec95076_12065_1_3 ec95076_12065_1_230 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_612 q p ec95076_12065_1_3 ec95076_12065_1_475 ec95076_12065_1_230 (ec95076_12065_1_746 q p)

private theorem ec95076_12065_1_768 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8532) ec95076_12065_1_91 (ec95076_12065_1_597 q p) ec95076_12065_1_4 (ec95076_12065_1_433 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_635 q p ec95076_12065_1_4 ec95076_12065_1_61 (ec95076_12065_1_433 q p) (ec95076_12065_1_747 q p)

private theorem ec95076_12065_1_770 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1764) ec95076_12065_1_97 (ec95076_12065_1_690 q p) ec95076_12065_1_50 (ec95076_12065_1_640 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_692 q p ec95076_12065_1_50 (ec95076_12065_1_362 q p) (ec95076_12065_1_640 q p) (ec95076_12065_1_693 q p)

private theorem ec95076_12065_1_773 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2468) ec95076_12065_1_165 ec95076_12065_1_502) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec95076_12065_1_61) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_165 (nat_lit 1)) :=
  ec95076_12065_1_536 (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2468)) ec95076_12065_1_762

private theorem ec95076_12065_1_774 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_623 q p) ec95076_12065_1_13 ec95076_12065_1_213 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_649 q p ec95076_12065_1_13 (ec95076_12065_1_453 q p) ec95076_12065_1_213 (ec95076_12065_1_752 q p)

private theorem ec95076_12065_1_775 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_12065_1_80 (ec95076_12065_1_622 q p) ec95076_12065_1_20 ec95076_12065_1_229 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_651 q p ec95076_12065_1_20 (ec95076_12065_1_453 q p) ec95076_12065_1_229 (ec95076_12065_1_750 q p)

private theorem ec95076_12065_1_776 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_88 (ec95076_12065_1_636 q p) ec95076_12065_1_16 ec95076_12065_1_206 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_658 q p ec95076_12065_1_16 (ec95076_12065_1_453 q p) ec95076_12065_1_206 (ec95076_12065_1_755 q p)

private theorem ec95076_12065_1_777 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p) ec95076_12065_1_79 ec95076_12065_1_530 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_707 q p ec95076_12065_1_79 (ec95076_12065_1_590 q p) ec95076_12065_1_530 (ec95076_12065_1_705 q p)

private theorem ec95076_12065_1_779 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 115605568) ec95076_12065_1_96 (ec95076_12065_1_589 q p)) ec95076_12065_1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_96 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_600 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 115605568)) (ec95076_12065_1_765 q p)

private theorem ec95076_12065_1_780 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_704 q p) ec95076_12065_1_58 (ec95076_12065_1_687 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_716 q p ec95076_12065_1_58 (ec95076_12065_1_365 q p) (ec95076_12065_1_687 q p) (ec95076_12065_1_715 q p)

private theorem ec95076_12065_1_781 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p) ec95076_12065_1_390 (ec95076_12065_1_778 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p)

private theorem ec95076_12065_1_782 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10384) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10384) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10384) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p)

private theorem ec95076_12065_1_783 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10384) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10384) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10384) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_390 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p)

private theorem ec95076_12065_1_785 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10384) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10384) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10384) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_390 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p)

private theorem ec95076_12065_1_786 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_784 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_784 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec95076_12065_1_784 q p)

private theorem ec95076_12065_1_787 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_784 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_784 q p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec95076_12065_1_784 q p)

private theorem ec95076_12065_1_788 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_12065_1_784 q p)

private theorem ec95076_12065_1_789 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_784 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_784 q p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec95076_12065_1_784 q p)

private theorem ec95076_12065_1_790 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_784 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_784 q p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_784 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec95076_12065_1_784 q p)

private theorem ec95076_12065_1_791 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec95076_12065_1_784 q p)

private theorem ec95076_12065_1_792 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_784 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_784 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_12065_1_784 q p)

private theorem ec95076_12065_1_793 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_784 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_784 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec95076_12065_1_784 q p)

private theorem ec95076_12065_1_794 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9556) ec95076_12065_1_139 (ec95076_12065_1_654 q p) ec95076_12065_1_41 (ec95076_12065_1_489 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_676 q p ec95076_12065_1_41 ec95076_12065_1_129 (ec95076_12065_1_489 q p) (ec95076_12065_1_760 q p)

private theorem ec95076_12065_1_796 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p) ec95076_12065_1_83 (ec95076_12065_1_696 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_725 q p ec95076_12065_1_83 (ec95076_12065_1_365 q p) (ec95076_12065_1_696 q p) (ec95076_12065_1_728 q p)

private theorem ec95076_12065_1_797 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_88 (ec95076_12065_1_636 q p)) ec95076_12065_1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_88 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_661 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12259964326927113589125711584710181102159796136776302592)) (ec95076_12065_1_776 q p)

private theorem ec95076_12065_1_798 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1764) ec95076_12065_1_97 (ec95076_12065_1_690 q p) ec95076_12065_1_7 ec95076_12065_1_197 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_692 q p ec95076_12065_1_7 (ec95076_12065_1_590 q p) ec95076_12065_1_197 (ec95076_12065_1_770 q p)

private theorem ec95076_12065_1_799 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9556) ec95076_12065_1_139 (ec95076_12065_1_654 q p) ec95076_12065_1_27 (ec95076_12065_1_425 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_676 q p ec95076_12065_1_27 ec95076_12065_1_61 (ec95076_12065_1_425 q p) (ec95076_12065_1_794 q p)

private theorem ec95076_12065_1_800 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9556) ec95076_12065_1_139 (ec95076_12065_1_654 q p)) ec95076_12065_1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_139 ec95076_12065_1_27) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_675 q p ec95076_12065_1_27 ec95076_12065_1_61 (ec95076_12065_1_425 q p) (ec95076_12065_1_794 q p)

private theorem ec95076_12065_1_801 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p) ec95076_12065_1_47 ec95076_12065_1_375 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_707 q p ec95076_12065_1_47 ec95076_12065_1_358 ec95076_12065_1_375 (ec95076_12065_1_777 q p)

private theorem ec95076_12065_1_802 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_704 q p)) (ec95076_12065_1_453 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_94 ec95076_12065_1_13) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_718 q p ec95076_12065_1_13 (ec95076_12065_1_453 q p) (ec95076_12065_1_594 q p) (ec95076_12065_1_780 q p)

private theorem ec95076_12065_1_803 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_704 q p) ec95076_12065_1_13 (ec95076_12065_1_594 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_716 q p ec95076_12065_1_13 (ec95076_12065_1_453 q p) (ec95076_12065_1_594 q p) (ec95076_12065_1_780 q p)

private theorem ec95076_12065_1_805 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p) ec95076_12065_1_18 ec95076_12065_1_199 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_707 q p ec95076_12065_1_18 ec95076_12065_1_129 ec95076_12065_1_199 (ec95076_12065_1_801 q p)

private theorem ec95076_12065_1_806 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p) ec95076_12065_1_42 (ec95076_12065_1_630 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_725 q p ec95076_12065_1_42 (ec95076_12065_1_453 q p) (ec95076_12065_1_630 q p) (ec95076_12065_1_796 q p)

private theorem ec95076_12065_1_807 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p)) ec95076_12065_1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_178 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_706 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3460)) (ec95076_12065_1_805 q p)

private theorem ec95076_12065_1_808 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p) ec95076_12065_1_15 ec95076_12065_1_205 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_725 q p ec95076_12065_1_15 (ec95076_12065_1_585 q p) ec95076_12065_1_205 (ec95076_12065_1_806 q p)

private theorem ec95076_12065_1_809 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p)) ec95076_12065_1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_147 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_724 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 664613997892458157812832414654791680)) (ec95076_12065_1_808 q p)

private theorem ec95076_12065_1_810 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p) ec95076_12065_1_372 (ec95076_12065_1_772 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_782 q p ec95076_12065_1_372 ec95076_12065_1_34 (ec95076_12065_1_772 q p) (ec95076_12065_1_781 q p)

private theorem ec95076_12065_1_811 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_12065_1_465 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40004) ec95076_12065_1_40 ec95076_12065_1_528 (Nat.add ec95076_12065_1_252 ec95076_12065_1_343) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_12065_1_465 (nat_lit 0) (ec95076_12065_1_60 ec95076_12065_1_23) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec95076_12065_1_555) (ec95076_12065_1_569 ec95076_12065_1_23 ec95076_12065_1_465 ec95076_12065_1_228 ec95076_12065_1_572) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec95076_12065_1_555 ec95076_12065_1_252 ec95076_12065_1_343 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec95076_12065_1_555 ec95076_12065_1_156 Bool.true (nat_lit 9999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec95076_12065_1_555 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_12065_1_61 (nat_lit 0) ec95076_12065_1_90 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec95076_12065_1_555) (ec95076_12065_1_563 (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec95076_12065_1_738) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec95076_12065_1_555 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) ec95076_12065_1_61) ec95076_12065_1_465 ec95076_12065_1_138 ec95076_12065_1_159 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec95076_12065_1_555 ec95076_12065_1_61 ec95076_12065_1_81 (nat_lit 10000) (ec95076_12065_1_569 (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec95076_12065_1_738)) (ec95076_12065_1_563 ec95076_12065_1_23 ec95076_12065_1_465 ec95076_12065_1_228 ec95076_12065_1_572) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec95076_12065_1_465 ec95076_12065_1_61 Bool.false (nat_lit 10000) (nat_lit 0) ec95076_12065_1_418)))

private theorem ec95076_12065_1_812 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec95076_12065_1_465) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_12065_1_8 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec95076_12065_1_465 (ec95076_12065_1_8 q p) (ec95076_12065_1_24 q p) ec95076_12065_1_811

private theorem ec95076_12065_1_813 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p) ec95076_12065_1_357 (ec95076_12065_1_769 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_782 q p ec95076_12065_1_357 ec95076_12065_1_30 (ec95076_12065_1_769 q p) (ec95076_12065_1_810 q p)

private theorem ec95076_12065_1_814 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p) ec95076_12065_1_344 (ec95076_12065_1_764 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_782 q p ec95076_12065_1_344 (ec95076_12065_1_44 q p) (ec95076_12065_1_764 q p) (ec95076_12065_1_813 q p)

private theorem ec95076_12065_1_815 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p)) (ec95076_12065_1_44 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_390 ec95076_12065_1_344) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_785 q p ec95076_12065_1_344 (ec95076_12065_1_44 q p) (ec95076_12065_1_764 q p) (ec95076_12065_1_813 q p)

private theorem ec95076_12065_1_816 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p) ec95076_12065_1_331 (ec95076_12065_1_761 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_782 q p ec95076_12065_1_331 ec95076_12065_1_32 (ec95076_12065_1_761 q p) (ec95076_12065_1_814 q p)

private theorem ec95076_12065_1_817 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p) ec95076_12065_1_325 (ec95076_12065_1_756 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_782 q p ec95076_12065_1_325 (ec95076_12065_1_362 q p) (ec95076_12065_1_756 q p) (ec95076_12065_1_816 q p)

private theorem ec95076_12065_1_818 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p) ec95076_12065_1_295 (ec95076_12065_1_749 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_782 q p ec95076_12065_1_295 ec95076_12065_1_33 (ec95076_12065_1_749 q p) (ec95076_12065_1_817 q p)

private theorem ec95076_12065_1_819 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p) ec95076_12065_1_208 (ec95076_12065_1_741 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_782 q p ec95076_12065_1_208 (ec95076_12065_1_462 q p) (ec95076_12065_1_741 q p) (ec95076_12065_1_818 q p)

private theorem ec95076_12065_1_820 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p) ec95076_12065_1_135 (ec95076_12065_1_691 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_782 q p ec95076_12065_1_135 (ec95076_12065_1_590 q p) (ec95076_12065_1_691 q p) (ec95076_12065_1_819 q p)

private theorem ec95076_12065_1_821 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p) ec95076_12065_1_75 (ec95076_12065_1_592 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_782 q p ec95076_12065_1_75 ec95076_12065_1_475 (ec95076_12065_1_592 q p) (ec95076_12065_1_820 q p)

private theorem ec95076_12065_1_822 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p) ec95076_12065_1_49 ec95076_12065_1_466 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_782 q p ec95076_12065_1_49 (ec95076_12065_1_361 q p) ec95076_12065_1_466 (ec95076_12065_1_821 q p)

private theorem ec95076_12065_1_823 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p)) ec95076_12065_1_358 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_390 ec95076_12065_1_0) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_785 q p ec95076_12065_1_0 ec95076_12065_1_358 ec95076_12065_1_195 (ec95076_12065_1_822 q p)

private theorem ec95076_12065_1_824 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p) ec95076_12065_1_0 ec95076_12065_1_195 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_782 q p ec95076_12065_1_0 ec95076_12065_1_358 ec95076_12065_1_195 (ec95076_12065_1_822 q p)

private theorem ec95076_12065_1_825 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec95076_12065_1_358) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_390 ec95076_12065_1_0) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_783 q p ec95076_12065_1_0 ec95076_12065_1_358 ec95076_12065_1_195 (ec95076_12065_1_822 q p)

private theorem ec95076_12065_1_826 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_784 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec95076_12065_1_358) (Nat.mul (nat_lit 1) ec95076_12065_1_420) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_786 q p ec95076_12065_1_358 ec95076_12065_1_420 (nat_lit 1) (ec95076_12065_1_823 q p)

private theorem ec95076_12065_1_827 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) ec95076_12065_1_576 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_448 ec95076_12065_1_576) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_788 q p ec95076_12065_1_448 ec95076_12065_1_576 Bool.true Bool.false (ec95076_12065_1_791 q p ec95076_12065_1_421 Bool.true (nat_lit 785) (ec95076_12065_1_793 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_12065_1_61 (nat_lit 0) ec95076_12065_1_403 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec95076_12065_1_784 q p)) (ec95076_12065_1_785 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10384)) (ec95076_12065_1_824 q p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec95076_12065_1_828 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec95076_12065_1_475 (ec95076_12065_1_44 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_452 ec95076_12065_1_505) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_787 q p ec95076_12065_1_475 (ec95076_12065_1_44 q p) ec95076_12065_1_452 ec95076_12065_1_505 (ec95076_12065_1_783 q p ec95076_12065_1_75 ec95076_12065_1_475 (ec95076_12065_1_592 q p) (ec95076_12065_1_820 q p)) (ec95076_12065_1_815 q p)

private theorem ec95076_12065_1_829 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec95076_12065_1_602 (Nat.add ec95076_12065_1_402 ec95076_12065_1_417) (Bool.or Bool.false Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec95076_12065_1_602 ec95076_12065_1_402 ec95076_12065_1_417 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec95076_12065_1_602 ec95076_12065_1_126 ec95076_12065_1_62 ec95076_12065_1_200 ec95076_12065_1_308 (ec95076_12065_1_617 ec95076_12065_1_61 ec95076_12065_1_163 (nat_lit 425) (ec95076_12065_1_606 (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956)) ec95076_12065_1_766)) (ec95076_12065_1_618 ec95076_12065_1_33 ec95076_12065_1_291 (nat_lit 32) (ec95076_12065_1_603 ec95076_12065_1_51 ec95076_12065_1_33 ec95076_12065_1_531 ec95076_12065_1_608)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 2468) ec95076_12065_1_165 ec95076_12065_1_502 (Nat.add ec95076_12065_1_428 ec95076_12065_1_657) ec95076_12065_1_126 ec95076_12065_1_62 (Nat.mul (nat_lit 425) ec95076_12065_1_240) (Nat.mul (nat_lit 32) ec95076_12065_1_292) (ec95076_12065_1_541 ec95076_12065_1_61 ec95076_12065_1_240 (nat_lit 425) (ec95076_12065_1_534 (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2468)) ec95076_12065_1_762)) (ec95076_12065_1_537 ec95076_12065_1_33 ec95076_12065_1_292 (nat_lit 32) (ec95076_12065_1_536 ec95076_12065_1_17 ec95076_12065_1_33 ec95076_12065_1_223 ec95076_12065_1_748)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec95076_12065_1_542 ec95076_12065_1_428 ec95076_12065_1_657 Bool.false Bool.false (ec95076_12065_1_540 ec95076_12065_1_408 Bool.false (nat_lit 127) (ec95076_12065_1_539 ec95076_12065_1_61 ec95076_12065_1_32 ec95076_12065_1_212 ec95076_12065_1_306 ec95076_12065_1_773 (ec95076_12065_1_534 ec95076_12065_1_36 ec95076_12065_1_32 ec95076_12065_1_351 ec95076_12065_1_721) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec95076_12065_1_61 ec95076_12065_1_358 ec95076_12065_1_32 ec95076_12065_1_575 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec95076_12065_1_32 ec95076_12065_1_358 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true))))) (ec95076_12065_1_542 ec95076_12065_1_449 ec95076_12065_1_529 Bool.false Bool.false (ec95076_12065_1_539 ec95076_12065_1_110 ec95076_12065_1_70 ec95076_12065_1_294 ec95076_12065_1_346 (ec95076_12065_1_537 ec95076_12065_1_61 ec95076_12065_1_212 (nat_lit 297) ec95076_12065_1_773) (ec95076_12065_1_541 ec95076_12065_1_30 ec95076_12065_1_337 (nat_lit 32) (ec95076_12065_1_534 ec95076_12065_1_73 ec95076_12065_1_30 ec95076_12065_1_438 ec95076_12065_1_535)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 7312) ec95076_12065_1_95 ec95076_12065_1_443 (Nat.add ec95076_12065_1_430 ec95076_12065_1_427) ec95076_12065_1_110 ec95076_12065_1_70 (Nat.mul (nat_lit 297) ec95076_12065_1_151) (Nat.mul (nat_lit 32) ec95076_12065_1_202) (ec95076_12065_1_488 ec95076_12065_1_61 ec95076_12065_1_151 (nat_lit 297) (ec95076_12065_1_480 (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7312)) ec95076_12065_1_737)) (ec95076_12065_1_486 ec95076_12065_1_30 ec95076_12065_1_202 (nat_lit 32) (ec95076_12065_1_482 ec95076_12065_1_5 ec95076_12065_1_30 ec95076_12065_1_219 ec95076_12065_1_689)) (nat_lit 3) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec95076_12065_1_485 ec95076_12065_1_430 ec95076_12065_1_427 Bool.false Bool.false (ec95076_12065_1_490 ec95076_12065_1_406 Bool.false (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec95076_12065_1_485 ec95076_12065_1_110 ec95076_12065_1_65 ec95076_12065_1_245 ec95076_12065_1_314 (ec95076_12065_1_486 ec95076_12065_1_61 ec95076_12065_1_142 (nat_lit 297) (ec95076_12065_1_482 (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7312)) ec95076_12065_1_737)) (ec95076_12065_1_488 ec95076_12065_1_34 ec95076_12065_1_275 (nat_lit 128) (ec95076_12065_1_480 ec95076_12065_1_57 ec95076_12065_1_34 ec95076_12065_1_355 ec95076_12065_1_483)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 5776) ec95076_12065_1_77 ec95076_12065_1_512 (Nat.add ec95076_12065_1_376 ec95076_12065_1_424) ec95076_12065_1_110 ec95076_12065_1_65 (Nat.mul (nat_lit 297) ec95076_12065_1_166) (Nat.mul (nat_lit 128) ec95076_12065_1_285) (ec95076_12065_1_551 ec95076_12065_1_61 ec95076_12065_1_166 (nat_lit 297) (ec95076_12065_1_549 (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec95076_12065_1_753)) (ec95076_12065_1_552 ec95076_12065_1_34 ec95076_12065_1_285 (nat_lit 128) (ec95076_12065_1_546 ec95076_12065_1_55 ec95076_12065_1_34 ec95076_12065_1_468 ec95076_12065_1_543)) (nat_lit 1) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec95076_12065_1_547 ec95076_12065_1_376 ec95076_12065_1_424 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec95076_12065_1_547 ec95076_12065_1_359 Bool.false (nat_lit 593) (ec95076_12065_1_553 ec95076_12065_1_61 ec95076_12065_1_358 ec95076_12065_1_169 ec95076_12065_1_193 (ec95076_12065_1_546 (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec95076_12065_1_753) (ec95076_12065_1_549 ec95076_12065_1_1 ec95076_12065_1_358 ec95076_12065_1_226 ec95076_12065_1_723) ec95076_12065_1_575)) (ec95076_12065_1_553 ec95076_12065_1_367 ec95076_12065_1_71 ec95076_12065_1_296 ec95076_12065_1_323 (ec95076_12065_1_552 ec95076_12065_1_358 ec95076_12065_1_246 (nat_lit 594) (ec95076_12065_1_546 ec95076_12065_1_1 ec95076_12065_1_358 ec95076_12065_1_226 ec95076_12065_1_723)) (ec95076_12065_1_551 ec95076_12065_1_34 ec95076_12065_1_268 (nat_lit 256) (ec95076_12065_1_549 ec95076_12065_1_55 ec95076_12065_1_34 ec95076_12065_1_468 ec95076_12065_1_543)) ec95076_12065_1_256))))) (ec95076_12065_1_490 ec95076_12065_1_409 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec95076_12065_1_485 ec95076_12065_1_66 ec95076_12065_1_30 ec95076_12065_1_326 ec95076_12065_1_237 (ec95076_12065_1_486 ec95076_12065_1_34 ec95076_12065_1_259 (nat_lit 4) (ec95076_12065_1_482 ec95076_12065_1_57 ec95076_12065_1_34 ec95076_12065_1_355 ec95076_12065_1_483)) (ec95076_12065_1_480 ec95076_12065_1_5 ec95076_12065_1_30 ec95076_12065_1_219 ec95076_12065_1_689) ec95076_12065_1_120))))) (ec95076_12065_1_540 ec95076_12065_1_517 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec95076_12065_1_533 ec95076_12065_1_239 ec95076_12065_1_33 ec95076_12065_1_463 ec95076_12065_1_288 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec95076_12065_1_533 ec95076_12065_1_63 ec95076_12065_1_30 ec95076_12065_1_334 ec95076_12065_1_340 (ec95076_12065_1_537 ec95076_12065_1_32 ec95076_12065_1_322 (nat_lit 4) (ec95076_12065_1_536 ec95076_12065_1_36 ec95076_12065_1_32 ec95076_12065_1_351 ec95076_12065_1_721)) (ec95076_12065_1_536 ec95076_12065_1_73 ec95076_12065_1_30 ec95076_12065_1_438 ec95076_12065_1_535)) (ec95076_12065_1_534 ec95076_12065_1_17 ec95076_12065_1_33 ec95076_12065_1_223 ec95076_12065_1_748) ec95076_12065_1_255)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec95076_12065_1_602 ec95076_12065_1_388 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec95076_12065_1_602 ec95076_12065_1_33 ec95076_12065_1_475 ec95076_12065_1_280 ec95076_12065_1_233 (ec95076_12065_1_606 ec95076_12065_1_51 ec95076_12065_1_33 ec95076_12065_1_531 ec95076_12065_1_608) (ec95076_12065_1_603 ec95076_12065_1_3 ec95076_12065_1_475 ec95076_12065_1_230 ec95076_12065_1_745) ec95076_12065_1_596))

private theorem ec95076_12065_1_830 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec95076_12065_1_367 ec95076_12065_1_71 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_442 ec95076_12065_1_525) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_787 q p ec95076_12065_1_367 ec95076_12065_1_71 ec95076_12065_1_442 ec95076_12065_1_525 (ec95076_12065_1_792 q p ec95076_12065_1_358 ec95076_12065_1_422 (nat_lit 594) (ec95076_12065_1_825 q p)) (ec95076_12065_1_786 q p ec95076_12065_1_34 ec95076_12065_1_515 (nat_lit 256) (ec95076_12065_1_785 q p ec95076_12065_1_372 ec95076_12065_1_34 (ec95076_12065_1_772 q p) (ec95076_12065_1_781 q p)))

private theorem ec95076_12065_1_831 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_442 ec95076_12065_1_525) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_830 q p ec95076_12065_1_256

private theorem ec95076_12065_1_832 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) ec95076_12065_1_642 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_643 ec95076_12065_1_642) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_788 q p ec95076_12065_1_643 ec95076_12065_1_642 Bool.false Bool.false (ec95076_12065_1_831 q p)

private theorem ec95076_12065_1_833 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec95076_12065_1_361 q p) (ec95076_12065_1_72 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_444 ec95076_12065_1_510) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec95076_12065_1_784 q p) (ec95076_12065_1_361 q p) (ec95076_12065_1_72 q p) ec95076_12065_1_444 ec95076_12065_1_510 (ec95076_12065_1_783 q p ec95076_12065_1_49 (ec95076_12065_1_361 q p) ec95076_12065_1_466 (ec95076_12065_1_821 q p)) (ec95076_12065_1_786 q p (ec95076_12065_1_44 q p) ec95076_12065_1_505 (nat_lit 2) (ec95076_12065_1_815 q p))

private theorem ec95076_12065_1_834 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (ec95076_12065_1_362 q p) (ec95076_12065_1_590 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_492 ec95076_12065_1_458) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_793 q p (ec95076_12065_1_362 q p) (ec95076_12065_1_590 q p) ec95076_12065_1_492 ec95076_12065_1_458 (ec95076_12065_1_783 q p ec95076_12065_1_325 (ec95076_12065_1_362 q p) (ec95076_12065_1_756 q p) (ec95076_12065_1_816 q p)) (ec95076_12065_1_785 q p ec95076_12065_1_135 (ec95076_12065_1_590 q p) (ec95076_12065_1_691 q p) (ec95076_12065_1_819 q p))

private theorem ec95076_12065_1_835 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_444 ec95076_12065_1_510) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_833 q p (ec95076_12065_1_302 q p)

private theorem ec95076_12065_1_836 :
    @LE.le Real Real.instLE ec95076_12065_1_126 ec95076_12065_1_484 :=
  ec95076_12065_1_132 ec95076_12065_1_588 (Nat.add ec95076_12065_1_402 ec95076_12065_1_417) ec95076_12065_1_126 ec95076_12065_1_484 ec95076_12065_1_203 (Nat.mul (nat_lit 32) ec95076_12065_1_196) (ec95076_12065_1_618 ec95076_12065_1_61 ec95076_12065_1_171 (nat_lit 425) (ec95076_12065_1_603 (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956)) ec95076_12065_1_766)) (ec95076_12065_1_617 ec95076_12065_1_475 ec95076_12065_1_196 (nat_lit 32) (ec95076_12065_1_606 ec95076_12065_1_3 ec95076_12065_1_475 ec95076_12065_1_230 ec95076_12065_1_745)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false ec95076_12065_1_829

private theorem ec95076_12065_1_837 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.mul (Nat.succ (nat_lit 31)) ec95076_12065_1_628) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_791 q p ec95076_12065_1_628 Bool.false (nat_lit 31) (ec95076_12065_1_835 q p)

private theorem ec95076_12065_1_838 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_452 ec95076_12065_1_505) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_828 q p (ec95076_12065_1_812 q p)

private theorem ec95076_12065_1_839 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec95076_12065_1_32 ec95076_12065_1_358 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_422 ec95076_12065_1_497) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_789 q p ec95076_12065_1_358 ec95076_12065_1_32 ec95076_12065_1_422 ec95076_12065_1_497 (ec95076_12065_1_825 q p) (ec95076_12065_1_785 q p ec95076_12065_1_331 ec95076_12065_1_32 (ec95076_12065_1_761 q p) (ec95076_12065_1_814 q p))

private theorem ec95076_12065_1_840 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_422 ec95076_12065_1_497) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_839 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

private theorem ec95076_12065_1_841 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec95076_12065_1_33 ec95076_12065_1_239 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_671 ec95076_12065_1_478) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_789 q p ec95076_12065_1_239 ec95076_12065_1_33 ec95076_12065_1_671 ec95076_12065_1_478 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec95076_12065_1_784 q p) ec95076_12065_1_63 ec95076_12065_1_30 ec95076_12065_1_504 ec95076_12065_1_508 (ec95076_12065_1_792 q p ec95076_12065_1_32 ec95076_12065_1_499 (nat_lit 4) (ec95076_12065_1_783 q p ec95076_12065_1_331 ec95076_12065_1_32 (ec95076_12065_1_761 q p) (ec95076_12065_1_814 q p))) (ec95076_12065_1_783 q p ec95076_12065_1_357 ec95076_12065_1_30 (ec95076_12065_1_769 q p) (ec95076_12065_1_810 q p))) (ec95076_12065_1_785 q p ec95076_12065_1_295 ec95076_12065_1_33 (ec95076_12065_1_749 q p) (ec95076_12065_1_817 q p))

private theorem ec95076_12065_1_842 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_671 ec95076_12065_1_478) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_841 q p ec95076_12065_1_255

private theorem ec95076_12065_1_843 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) ec95076_12065_1_626 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_641 ec95076_12065_1_626) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_788 q p ec95076_12065_1_641 ec95076_12065_1_626 Bool.false Bool.false (ec95076_12065_1_837 q p)

private theorem ec95076_12065_1_844 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.mul (Nat.succ (nat_lit 63)) ec95076_12065_1_633) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_791 q p ec95076_12065_1_633 Bool.false (nat_lit 63) (ec95076_12065_1_838 q p)

private theorem ec95076_12065_1_845 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec95076_12065_1_475 ec95076_12065_1_33 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_477 ec95076_12065_1_450) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_789 q p ec95076_12065_1_33 ec95076_12065_1_475 ec95076_12065_1_477 ec95076_12065_1_450 (ec95076_12065_1_783 q p ec95076_12065_1_295 ec95076_12065_1_33 (ec95076_12065_1_749 q p) (ec95076_12065_1_817 q p)) (ec95076_12065_1_785 q p ec95076_12065_1_75 ec95076_12065_1_475 (ec95076_12065_1_592 q p) (ec95076_12065_1_820 q p))

private theorem ec95076_12065_1_846 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.mul (Nat.succ (nat_lit 255)) ec95076_12065_1_599) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_791 q p ec95076_12065_1_599 Bool.false (nat_lit 255) (ec95076_12065_1_840 q p)

private theorem ec95076_12065_1_847 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_477 ec95076_12065_1_450) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_845 q p ec95076_12065_1_596

private theorem ec95076_12065_1_848 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_613 q p) (Nat.add ec95076_12065_1_200 ec95076_12065_1_260) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_620 q p ec95076_12065_1_126 ec95076_12065_1_484 ec95076_12065_1_200 ec95076_12065_1_260 (ec95076_12065_1_621 q p ec95076_12065_1_61 ec95076_12065_1_163 (nat_lit 425) (ec95076_12065_1_611 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956)) (ec95076_12065_1_767 q p))) (ec95076_12065_1_625 q p ec95076_12065_1_475 ec95076_12065_1_233 (nat_lit 32) (ec95076_12065_1_615 q p ec95076_12065_1_3 ec95076_12065_1_475 ec95076_12065_1_230 (ec95076_12065_1_746 q p))) ec95076_12065_1_836

private theorem ec95076_12065_1_849 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.mul (Nat.succ (nat_lit 63)) ec95076_12065_1_702) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_791 q p ec95076_12065_1_702 Bool.false (nat_lit 63) (ec95076_12065_1_842 q p)

private theorem ec95076_12065_1_850 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_613 q p) ec95076_12065_1_416 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_613 q p) (Nat.add ec95076_12065_1_381 ec95076_12065_1_416) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_12065_1_613 q p) ec95076_12065_1_381 ec95076_12065_1_416 Bool.false Bool.false (ec95076_12065_1_848 q p)

private theorem ec95076_12065_1_851 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.mul (Nat.succ (nat_lit 63)) ec95076_12065_1_598) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_791 q p ec95076_12065_1_598 Bool.false (nat_lit 63) (ec95076_12065_1_847 q p)

private theorem ec95076_12065_1_852 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) ec95076_12065_1_684 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_624 ec95076_12065_1_684) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_788 q p ec95076_12065_1_624 ec95076_12065_1_684 Bool.false Bool.false (ec95076_12065_1_846 q p)

private theorem ec95076_12065_1_853 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) ec95076_12065_1_740 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_703 ec95076_12065_1_740) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_788 q p ec95076_12065_1_703 ec95076_12065_1_740 Bool.false Bool.false (ec95076_12065_1_849 q p)

private theorem ec95076_12065_1_854 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_784 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_12065_1_462 q p) ec95076_12065_1_363) (Nat.add ec95076_12065_1_469 ec95076_12065_1_441) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_790 q p (ec95076_12065_1_462 q p) ec95076_12065_1_363 ec95076_12065_1_469 ec95076_12065_1_441 (ec95076_12065_1_785 q p ec95076_12065_1_208 (ec95076_12065_1_462 q p) (ec95076_12065_1_741 q p) (ec95076_12065_1_818 q p)) (ec95076_12065_1_826 q p)

private theorem ec95076_12065_1_855 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_613 q p) (Nat.add ec95076_12065_1_381 ec95076_12065_1_416) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_850 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec95076_12065_1_613 q p) ec95076_12065_1_389 Bool.false (nat_lit 31) (ec95076_12065_1_620 q p ec95076_12065_1_475 (ec95076_12065_1_44 q p) ec95076_12065_1_196 ec95076_12065_1_291 (ec95076_12065_1_611 q p ec95076_12065_1_3 ec95076_12065_1_475 ec95076_12065_1_230 (ec95076_12065_1_746 q p)) (ec95076_12065_1_615 q p ec95076_12065_1_51 (ec95076_12065_1_44 q p) ec95076_12065_1_531 (ec95076_12065_1_616 q p)) (ec95076_12065_1_812 q p)))

private theorem ec95076_12065_1_856 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_784 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_12065_1_361 q p) ec95076_12065_1_363) (Nat.add ec95076_12065_1_439 ec95076_12065_1_441) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_790 q p (ec95076_12065_1_361 q p) ec95076_12065_1_363 ec95076_12065_1_439 ec95076_12065_1_441 (ec95076_12065_1_785 q p ec95076_12065_1_49 (ec95076_12065_1_361 q p) ec95076_12065_1_466 (ec95076_12065_1_821 q p)) (ec95076_12065_1_826 q p)

private theorem ec95076_12065_1_857 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec95076_12065_1_126 (ec95076_12065_1_82 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_132 (ec95076_12065_1_591 q p) (Nat.add ec95076_12065_1_381 ec95076_12065_1_416) ec95076_12065_1_126 (ec95076_12065_1_82 q p) ec95076_12065_1_203 (Nat.mul (nat_lit 32) ec95076_12065_1_280) (ec95076_12065_1_625 q p ec95076_12065_1_61 ec95076_12065_1_171 (nat_lit 425) (ec95076_12065_1_615 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956)) (ec95076_12065_1_767 q p))) (ec95076_12065_1_621 q p (ec95076_12065_1_44 q p) ec95076_12065_1_280 (nat_lit 32) (ec95076_12065_1_611 q p ec95076_12065_1_51 (ec95076_12065_1_44 q p) ec95076_12065_1_531 (ec95076_12065_1_616 q p))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec95076_12065_1_855 q p)

private theorem ec95076_12065_1_858 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec95076_12065_1_358 ec95076_12065_1_61 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_410 ec95076_12065_1_420) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_789 q p ec95076_12065_1_61 ec95076_12065_1_358 ec95076_12065_1_410 ec95076_12065_1_420 (ec95076_12065_1_783 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10384)) (ec95076_12065_1_824 q p)) (ec95076_12065_1_823 q p)

private theorem ec95076_12065_1_859 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_410 ec95076_12065_1_420) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_858 q p ec95076_12065_1_447

private theorem ec95076_12065_1_860 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.mul (Nat.succ (nat_lit 785)) ec95076_12065_1_550) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_791 q p ec95076_12065_1_550 Bool.false (nat_lit 785) (ec95076_12065_1_859 q p)

private theorem ec95076_12065_1_861 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_561 q p) (Nat.add ec95076_12065_1_217 ec95076_12065_1_328) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec95076_12065_1_561 q p) ec95076_12065_1_126 (ec95076_12065_1_82 q p) ec95076_12065_1_217 ec95076_12065_1_328 (ec95076_12065_1_583 q p ec95076_12065_1_61 ec95076_12065_1_145 (nat_lit 425) (ec95076_12065_1_565 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 73248)) (ec95076_12065_1_758 q p))) (ec95076_12065_1_581 q p (ec95076_12065_1_44 q p) ec95076_12065_1_299 (nat_lit 32) (ec95076_12065_1_554 q p ec95076_12065_1_59 (ec95076_12065_1_44 q p) (ec95076_12065_1_470 q p) (ec95076_12065_1_558 q p))) (ec95076_12065_1_857 q p)

private theorem ec95076_12065_1_862 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_556 q p) (Nat.add ec95076_12065_1_218 ec95076_12065_1_305) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec95076_12065_1_556 q p) ec95076_12065_1_126 (ec95076_12065_1_82 q p) ec95076_12065_1_218 ec95076_12065_1_305 (ec95076_12065_1_574 q p ec95076_12065_1_61 ec95076_12065_1_154 (nat_lit 425) (ec95076_12065_1_568 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3784)) (ec95076_12065_1_759 q p))) (ec95076_12065_1_577 q p (ec95076_12065_1_44 q p) ec95076_12065_1_263 (nat_lit 32) (ec95076_12065_1_566 q p ec95076_12065_1_39 (ec95076_12065_1_44 q p) (ec95076_12065_1_471 q p) (ec95076_12065_1_564 q p))) (ec95076_12065_1_857 q p)

private theorem ec95076_12065_1_863 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_571 q p) (Nat.add ec95076_12065_1_241 ec95076_12065_1_324) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec95076_12065_1_571 q p) ec95076_12065_1_126 (ec95076_12065_1_82 q p) ec95076_12065_1_241 ec95076_12065_1_324 (ec95076_12065_1_573 q p ec95076_12065_1_61 ec95076_12065_1_140 (nat_lit 425) (ec95076_12065_1_557 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7440)) (ec95076_12065_1_757 q p))) (ec95076_12065_1_578 q p (ec95076_12065_1_44 q p) ec95076_12065_1_282 (nat_lit 32) (ec95076_12065_1_560 q p ec95076_12065_1_37 (ec95076_12065_1_44 q p) (ec95076_12065_1_474 q p) (ec95076_12065_1_559 q p))) (ec95076_12065_1_857 q p)

private theorem ec95076_12065_1_864 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_556 q p) (Nat.mul (Nat.succ (nat_lit 1)) ec95076_12065_1_405) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_580 q p ec95076_12065_1_405 Bool.false (nat_lit 1) (ec95076_12065_1_862 q p)

private theorem ec95076_12065_1_865 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_571 q p) (Nat.mul (Nat.succ (nat_lit 3)) ec95076_12065_1_401) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_582 q p ec95076_12065_1_401 Bool.false (nat_lit 3) (ec95076_12065_1_863 q p)

private theorem ec95076_12065_1_866 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_561 q p) (Nat.mul (Nat.succ (nat_lit 39)) ec95076_12065_1_411) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_579 q p ec95076_12065_1_411 Bool.false (nat_lit 39) (ec95076_12065_1_861 q p)

private theorem ec95076_12065_1_867 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_561 q p) ec95076_12065_1_437 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_561 q p) (Nat.add ec95076_12065_1_429 ec95076_12065_1_437) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_12065_1_561 q p) ec95076_12065_1_429 ec95076_12065_1_437 Bool.false Bool.false (ec95076_12065_1_866 q p)

private theorem ec95076_12065_1_868 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_571 q p) ec95076_12065_1_431 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_571 q p) (Nat.add ec95076_12065_1_432 ec95076_12065_1_431) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_12065_1_571 q p) ec95076_12065_1_432 ec95076_12065_1_431 Bool.false Bool.false (ec95076_12065_1_865 q p)

private theorem ec95076_12065_1_869 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_556 q p) ec95076_12065_1_435 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_556 q p) (Nat.add ec95076_12065_1_434 ec95076_12065_1_435) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_12065_1_556 q p) ec95076_12065_1_434 ec95076_12065_1_435 Bool.false Bool.false (ec95076_12065_1_864 q p)

private theorem ec95076_12065_1_870 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_624 ec95076_12065_1_684) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_852 q p (ec95076_12065_1_791 q p ec95076_12065_1_682 Bool.false (nat_lit 63) (ec95076_12065_1_789 q p ec95076_12065_1_66 ec95076_12065_1_30 ec95076_12065_1_526 ec95076_12065_1_506 (ec95076_12065_1_792 q p ec95076_12065_1_34 ec95076_12065_1_513 (nat_lit 4) (ec95076_12065_1_783 q p ec95076_12065_1_372 ec95076_12065_1_34 (ec95076_12065_1_772 q p) (ec95076_12065_1_781 q p))) (ec95076_12065_1_785 q p ec95076_12065_1_357 ec95076_12065_1_30 (ec95076_12065_1_769 q p) (ec95076_12065_1_810 q p)) ec95076_12065_1_120))

private theorem ec95076_12065_1_871 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_571 q p) (Nat.add ec95076_12065_1_432 ec95076_12065_1_431) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_868 q p (ec95076_12065_1_582 q p ec95076_12065_1_395 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec95076_12065_1_571 q p) (ec95076_12065_1_89 q p) (ec95076_12065_1_362 q p) ec95076_12065_1_304 ec95076_12065_1_216 (ec95076_12065_1_573 q p (ec95076_12065_1_44 q p) ec95076_12065_1_257 (nat_lit 4) (ec95076_12065_1_557 q p ec95076_12065_1_37 (ec95076_12065_1_44 q p) (ec95076_12065_1_474 q p) (ec95076_12065_1_559 q p))) (ec95076_12065_1_560 q p ec95076_12065_1_21 (ec95076_12065_1_362 q p) ec95076_12065_1_243 (ec95076_12065_1_736 q p)) (ec95076_12065_1_303 q p)))

private theorem ec95076_12065_1_872 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_561 q p) (Nat.add ec95076_12065_1_429 ec95076_12065_1_437) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_867 q p (ec95076_12065_1_579 q p ec95076_12065_1_396 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec95076_12065_1_561 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 40) (ec95076_12065_1_44 q p)) (ec95076_12065_1_360 q p) ec95076_12065_1_318 ec95076_12065_1_210 (ec95076_12065_1_583 q p (ec95076_12065_1_44 q p) ec95076_12065_1_266 (nat_lit 40) (ec95076_12065_1_565 q p ec95076_12065_1_59 (ec95076_12065_1_44 q p) (ec95076_12065_1_470 q p) (ec95076_12065_1_558 q p))) (ec95076_12065_1_554 q p ec95076_12065_1_2 (ec95076_12065_1_360 q p) ec95076_12065_1_189 (ec95076_12065_1_733 q p)) (ec95076_12065_1_54 q p ec95076_12065_1_48 (@Eq.refl Bool Bool.true)).2.2.1))

private theorem ec95076_12065_1_873 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_556 q p) (Nat.add ec95076_12065_1_434 ec95076_12065_1_435) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_869 q p (ec95076_12065_1_580 q p ec95076_12065_1_400 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec95076_12065_1_556 q p) (ec95076_12065_1_72 q p) (ec95076_12065_1_361 q p) ec95076_12065_1_309 ec95076_12065_1_201 (ec95076_12065_1_574 q p (ec95076_12065_1_44 q p) ec95076_12065_1_289 (nat_lit 2) (ec95076_12065_1_568 q p ec95076_12065_1_39 (ec95076_12065_1_44 q p) (ec95076_12065_1_471 q p) (ec95076_12065_1_564 q p))) (ec95076_12065_1_566 q p ec95076_12065_1_28 (ec95076_12065_1_361 q p) ec95076_12065_1_242 (ec95076_12065_1_735 q p)) (ec95076_12065_1_302 q p)))

private theorem ec95076_12065_1_874 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec95076_12065_1_102 (ec95076_12065_1_374 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 73248) ec95076_12065_1_87 (ec95076_12065_1_524 q p) (Nat.add ec95076_12065_1_429 ec95076_12065_1_437) ec95076_12065_1_102 (ec95076_12065_1_374 q p) (Nat.mul (nat_lit 2125) ec95076_12065_1_168) (Nat.mul (nat_lit 4) ec95076_12065_1_191) (ec95076_12065_1_581 q p ec95076_12065_1_61 ec95076_12065_1_168 (nat_lit 2125) (ec95076_12065_1_554 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 73248)) (ec95076_12065_1_758 q p))) (ec95076_12065_1_583 q p (ec95076_12065_1_360 q p) ec95076_12065_1_191 (nat_lit 4) (ec95076_12065_1_565 q p ec95076_12065_1_2 (ec95076_12065_1_360 q p) ec95076_12065_1_189 (ec95076_12065_1_733 q p))) (nat_lit 7) (@Eq.refl Bool Bool.true) Bool.false (ec95076_12065_1_872 q p)

private theorem ec95076_12065_1_875 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec95076_12065_1_126 (ec95076_12065_1_373 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 7440) ec95076_12065_1_74 (ec95076_12065_1_523 q p) (Nat.add ec95076_12065_1_432 ec95076_12065_1_431) ec95076_12065_1_126 (ec95076_12065_1_373 q p) (Nat.mul (nat_lit 425) ec95076_12065_1_179) (Nat.mul (nat_lit 8) ec95076_12065_1_244) (ec95076_12065_1_578 q p ec95076_12065_1_61 ec95076_12065_1_179 (nat_lit 425) (ec95076_12065_1_560 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7440)) (ec95076_12065_1_757 q p))) (ec95076_12065_1_573 q p (ec95076_12065_1_362 q p) ec95076_12065_1_244 (nat_lit 8) (ec95076_12065_1_557 q p ec95076_12065_1_21 (ec95076_12065_1_362 q p) ec95076_12065_1_243 (ec95076_12065_1_736 q p))) (nat_lit 3) (@Eq.refl Bool Bool.true) Bool.false (ec95076_12065_1_871 q p)

private theorem ec95076_12065_1_876 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec95076_12065_1_126 (ec95076_12065_1_377 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 3784) ec95076_12065_1_98 (ec95076_12065_1_521 q p) (Nat.add ec95076_12065_1_434 ec95076_12065_1_435) ec95076_12065_1_126 (ec95076_12065_1_377 q p) (Nat.mul (nat_lit 425) ec95076_12065_1_177) (Nat.mul (nat_lit 16) ec95076_12065_1_192) (ec95076_12065_1_577 q p ec95076_12065_1_61 ec95076_12065_1_177 (nat_lit 425) (ec95076_12065_1_566 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3784)) (ec95076_12065_1_759 q p))) (ec95076_12065_1_574 q p (ec95076_12065_1_361 q p) ec95076_12065_1_192 (nat_lit 16) (ec95076_12065_1_568 q p ec95076_12065_1_28 (ec95076_12065_1_361 q p) ec95076_12065_1_242 (ec95076_12065_1_735 q p))) (nat_lit 1) (@Eq.refl Bool Bool.true) Bool.false (ec95076_12065_1_873 q p)

private theorem ec95076_12065_1_877 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_629 q p) (Nat.add ec95076_12065_1_258 ec95076_12065_1_316) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec95076_12065_1_629 q p) ec95076_12065_1_102 (ec95076_12065_1_374 q p) ec95076_12065_1_258 ec95076_12065_1_316 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_12065_1_629 q p) ec95076_12065_1_61 ec95076_12065_1_235 (nat_lit 2125) (ec95076_12065_1_631 q p ec95076_12065_1_4 ec95076_12065_1_61 (ec95076_12065_1_433 q p) (ec95076_12065_1_747 q p))) (ec95076_12065_1_638 q p (ec95076_12065_1_360 q p) ec95076_12065_1_286 (nat_lit 4) (ec95076_12065_1_634 q p ec95076_12065_1_35 (ec95076_12065_1_360 q p) (ec95076_12065_1_491 q p) (ec95076_12065_1_632 q p))) (ec95076_12065_1_874 q p)

private theorem ec95076_12065_1_878 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_601 q p) (Nat.add ec95076_12065_1_214 ec95076_12065_1_274) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec95076_12065_1_601 q p) ec95076_12065_1_126 (ec95076_12065_1_377 q p) ec95076_12065_1_214 ec95076_12065_1_274 (ec95076_12065_1_614 q p ec95076_12065_1_61 ec95076_12065_1_160 (nat_lit 425) (ec95076_12065_1_607 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 115605568)) (ec95076_12065_1_765 q p))) (ec95076_12065_1_619 q p (ec95076_12065_1_361 q p) ec95076_12065_1_249 (nat_lit 16) (ec95076_12065_1_600 q p ec95076_12065_1_11 (ec95076_12065_1_361 q p) ec95076_12065_1_234 (ec95076_12065_1_744 q p))) (ec95076_12065_1_876 q p)

private theorem ec95076_12065_1_879 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_629 q p) ec95076_12065_1_393 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_629 q p) (Nat.add ec95076_12065_1_423 ec95076_12065_1_393) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_12065_1_629 q p) ec95076_12065_1_423 ec95076_12065_1_393 Bool.false Bool.false (ec95076_12065_1_877 q p)

private theorem ec95076_12065_1_880 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_601 q p) (Nat.mul (Nat.succ (nat_lit 65535)) ec95076_12065_1_384) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_610 q p ec95076_12065_1_384 Bool.false (nat_lit 65535) (ec95076_12065_1_878 q p)

private theorem ec95076_12065_1_881 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_601 q p) ec95076_12065_1_493 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_601 q p) (Nat.add ec95076_12065_1_415 ec95076_12065_1_493) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_12065_1_601 q p) ec95076_12065_1_415 ec95076_12065_1_493 Bool.false Bool.true (ec95076_12065_1_880 q p)

private theorem ec95076_12065_1_882 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_695 q p) (Nat.add ec95076_12065_1_198 ec95076_12065_1_329) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec95076_12065_1_695 q p) ec95076_12065_1_126 (ec95076_12065_1_373 q p) ec95076_12065_1_198 ec95076_12065_1_329 (ec95076_12065_1_700 q p ec95076_12065_1_61 ec95076_12065_1_162 (nat_lit 425) (ec95076_12065_1_697 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1764)) (ec95076_12065_1_798 q p))) (ec95076_12065_1_698 q p (ec95076_12065_1_362 q p) ec95076_12065_1_269 (nat_lit 8) (ec95076_12065_1_694 q p ec95076_12065_1_50 (ec95076_12065_1_362 q p) (ec95076_12065_1_640 q p) (ec95076_12065_1_693 q p))) (ec95076_12065_1_875 q p)

private theorem ec95076_12065_1_883 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_695 q p) ec95076_12065_1_413 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_695 q p) (Nat.add ec95076_12065_1_407 ec95076_12065_1_413) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_12065_1_695 q p) ec95076_12065_1_407 ec95076_12065_1_413 Bool.false Bool.true (ec95076_12065_1_882 q p)

private theorem ec95076_12065_1_884 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_629 q p) (Nat.add ec95076_12065_1_423 ec95076_12065_1_393) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_879 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec95076_12065_1_629 q p) ec95076_12065_1_364 Bool.false (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec95076_12065_1_629 q p) (ec95076_12065_1_378 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_12065_1_360 q p)) ec95076_12065_1_150 ec95076_12065_1_270 (ec95076_12065_1_631 q p (nat_lit 1) (ec95076_12065_1_378 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8532)) (ec95076_12065_1_768 q p)) (ec95076_12065_1_631 q p ec95076_12065_1_35 (ec95076_12065_1_360 q p) (ec95076_12065_1_491 q p) (ec95076_12065_1_632 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec95076_12065_1_353 q p)).1))

private theorem ec95076_12065_1_885 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (ec95076_12065_1_590 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_12065_1_462 q p) ec95076_12065_1_363) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_457 ec95076_12065_1_595) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_787 q p (ec95076_12065_1_590 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_12065_1_462 q p) ec95076_12065_1_363) ec95076_12065_1_457 ec95076_12065_1_595 (ec95076_12065_1_783 q p ec95076_12065_1_135 (ec95076_12065_1_590 q p) (ec95076_12065_1_691 q p) (ec95076_12065_1_819 q p)) (ec95076_12065_1_854 q p)

private theorem ec95076_12065_1_886 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_601 q p) (Nat.add ec95076_12065_1_415 ec95076_12065_1_493) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_881 q p (ec95076_12065_1_610 q p ec95076_12065_1_476 Bool.true (nat_lit 15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec95076_12065_1_601 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec95076_12065_1_361 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_12065_1_352 q p) ec95076_12065_1_106) ec95076_12065_1_284 ec95076_12065_1_382 (ec95076_12065_1_614 q p (ec95076_12065_1_361 q p) ec95076_12065_1_238 (nat_lit 65536) (ec95076_12065_1_607 q p ec95076_12065_1_11 (ec95076_12065_1_361 q p) ec95076_12065_1_234 (ec95076_12065_1_744 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec95076_12065_1_601 q p) (ec95076_12065_1_352 q p) ec95076_12065_1_106 ec95076_12065_1_265 ec95076_12065_1_247 (ec95076_12065_1_600 q p ec95076_12065_1_56 (ec95076_12065_1_352 q p) (ec95076_12065_1_472 q p) (ec95076_12065_1_605 q p)) (ec95076_12065_1_668 q p (nat_lit 1048576) (ec95076_12065_1_779 q p))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.true (ec95076_12065_1_352 q p)).2.1 (ec95076_12065_1_250 q p))))

private theorem ec95076_12065_1_887 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (ec95076_12065_1_394 q p) ec95076_12065_1_153 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 8532) ec95076_12065_1_91 (ec95076_12065_1_597 q p) (Nat.add ec95076_12065_1_423 ec95076_12065_1_393) (ec95076_12065_1_394 q p) ec95076_12065_1_153 (Nat.mul (nat_lit 4) ec95076_12065_1_175) ec95076_12065_1_272 (ec95076_12065_1_638 q p (ec95076_12065_1_378 q p) ec95076_12065_1_175 (nat_lit 4) (ec95076_12065_1_634 q p (nat_lit 1) (ec95076_12065_1_378 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8532)) (ec95076_12065_1_768 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec95076_12065_1_629 q p) ec95076_12065_1_102 ec95076_12065_1_272 (ec95076_12065_1_638 q p ec95076_12065_1_61 ec95076_12065_1_232 (nat_lit 2125) (ec95076_12065_1_634 q p ec95076_12065_1_4 ec95076_12065_1_61 (ec95076_12065_1_433 q p) (ec95076_12065_1_747 q p)))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec95076_12065_1_884 q p)

private theorem ec95076_12065_1_888 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (ec95076_12065_1_462 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_12065_1_361 q p) ec95076_12065_1_363) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_467 ec95076_12065_1_586) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_787 q p (ec95076_12065_1_462 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_12065_1_361 q p) ec95076_12065_1_363) ec95076_12065_1_467 ec95076_12065_1_586 (ec95076_12065_1_783 q p ec95076_12065_1_208 (ec95076_12065_1_462 q p) (ec95076_12065_1_741 q p) (ec95076_12065_1_818 q p)) (ec95076_12065_1_856 q p)

private theorem ec95076_12065_1_889 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT ec95076_12065_1_100 (ec95076_12065_1_352 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 115605568) ec95076_12065_1_96 (ec95076_12065_1_589 q p) (Nat.add ec95076_12065_1_415 ec95076_12065_1_493) ec95076_12065_1_100 (ec95076_12065_1_352 q p) (Nat.mul (nat_lit 692224) ec95076_12065_1_152) (ec95076_12065_1_123 ec95076_12065_1_56) (ec95076_12065_1_668 q p (nat_lit 692224) (ec95076_12065_1_779 q p)) (ec95076_12065_1_607 q p ec95076_12065_1_56 (ec95076_12065_1_352 q p) (ec95076_12065_1_472 q p) (ec95076_12065_1_605 q p)) (nat_lit 15) (@Eq.refl Bool Bool.true) (ec95076_12065_1_886 q p)

private theorem ec95076_12065_1_890 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_495 q p) (Nat.add ec95076_12065_1_176 ec95076_12065_1_172) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_501 q p ec95076_12065_1_100 (ec95076_12065_1_352 q p) ec95076_12065_1_176 ec95076_12065_1_172 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_12065_1_495 q p) ec95076_12065_1_61 ec95076_12065_1_78 (nat_lit 692224) (ec95076_12065_1_494 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2768900)) (ec95076_12065_1_699 q p))) (ec95076_12065_1_498 q p ec95076_12065_1_12 (ec95076_12065_1_352 q p) ec95076_12065_1_215 (ec95076_12065_1_500 q p)) (ec95076_12065_1_889 q p)

private theorem ec95076_12065_1_891 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_495 q p) ec95076_12065_1_253 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_495 q p) (Nat.add ec95076_12065_1_348 ec95076_12065_1_253) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_12065_1_495 q p) ec95076_12065_1_348 ec95076_12065_1_253 Bool.true Bool.true (ec95076_12065_1_890 q p)

private theorem ec95076_12065_1_892 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_643 ec95076_12065_1_642) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_832 q p (ec95076_12065_1_844 q p)

private theorem ec95076_12065_1_893 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_495 q p) (Nat.add ec95076_12065_1_348 ec95076_12065_1_253) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_891 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec95076_12065_1_495 q p) ec95076_12065_1_133 Bool.true (nat_lit 692222) (ec95076_12065_1_501 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_12065_1_61 (nat_lit 0) ec95076_12065_1_93 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec95076_12065_1_495 q p)) (ec95076_12065_1_739 q p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec95076_12065_1_894 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_673 q p) (Nat.add ec95076_12065_1_262 ec95076_12065_1_319) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_680 q p (ec95076_12065_1_394 q p) ec95076_12065_1_153 ec95076_12065_1_262 ec95076_12065_1_319 (ec95076_12065_1_677 q p (ec95076_12065_1_378 q p) ec95076_12065_1_204 (nat_lit 4) (ec95076_12065_1_674 q p (nat_lit 1) (ec95076_12065_1_378 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9556)) (ec95076_12065_1_799 q p))) (ec95076_12065_1_677 q p ec95076_12065_1_61 ec95076_12065_1_264 (nat_lit 2125) (ec95076_12065_1_674 q p ec95076_12065_1_27 ec95076_12065_1_61 (ec95076_12065_1_425 q p) (ec95076_12065_1_794 q p))) (ec95076_12065_1_887 q p)

private theorem ec95076_12065_1_895 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec95076_12065_1_61 (ec95076_12065_1_352 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 2768900) ec95076_12065_1_46 (ec95076_12065_1_464 q p) (Nat.add ec95076_12065_1_348 ec95076_12065_1_253) ec95076_12065_1_61 (ec95076_12065_1_352 q p) ec95076_12065_1_93 (ec95076_12065_1_67 ec95076_12065_1_12) (ec95076_12065_1_739 q p) (ec95076_12065_1_494 q p ec95076_12065_1_12 (ec95076_12065_1_352 q p) ec95076_12065_1_215 (ec95076_12065_1_500 q p)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.true (ec95076_12065_1_893 q p)

private theorem ec95076_12065_1_896 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_673 q p) ec95076_12065_1_455 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_673 q p) (Nat.add ec95076_12065_1_419 ec95076_12065_1_455) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_678 q p ec95076_12065_1_419 ec95076_12065_1_455 Bool.false Bool.false (ec95076_12065_1_894 q p)

private theorem ec95076_12065_1_897 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) ec95076_12065_1_742 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_734 ec95076_12065_1_742) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_788 q p ec95076_12065_1_734 ec95076_12065_1_742 Bool.false Bool.true (ec95076_12065_1_892 q p)

private theorem ec95076_12065_1_898 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_652 q p) (Nat.add ec95076_12065_1_155 ec95076_12065_1_277) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec95076_12065_1_652 q p) ec95076_12065_1_61 (ec95076_12065_1_352 q p) ec95076_12065_1_155 ec95076_12065_1_277 (ec95076_12065_1_648 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec95076_12065_1_774 q p)) (ec95076_12065_1_751 q p) (ec95076_12065_1_895 q p)

private theorem ec95076_12065_1_899 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_641 ec95076_12065_1_626) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_843 q p (ec95076_12065_1_851 q p)

private theorem ec95076_12065_1_900 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_673 q p) (Nat.add ec95076_12065_1_419 ec95076_12065_1_455) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_896 q p (ec95076_12065_1_679 q p ec95076_12065_1_445 Bool.false (nat_lit 255) (ec95076_12065_1_680 q p ec95076_12065_1_358 ec95076_12065_1_61 ec95076_12065_1_330 ec95076_12065_1_297 (ec95076_12065_1_674 q p ec95076_12065_1_84 ec95076_12065_1_358 (ec95076_12065_1_538 q p) (ec95076_12065_1_672 q p)) (ec95076_12065_1_800 q p) ec95076_12065_1_584))

private theorem ec95076_12065_1_901 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_673 q p) ec95076_12065_1_479 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_673 q p) (Nat.add ec95076_12065_1_587 ec95076_12065_1_479) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_678 q p ec95076_12065_1_587 ec95076_12065_1_479 Bool.false Bool.true (ec95076_12065_1_900 q p)

private theorem ec95076_12065_1_902 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_652 q p) (Nat.add ec95076_12065_1_456 ec95076_12065_1_366) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_12065_1_652 q p) ec95076_12065_1_456 ec95076_12065_1_366 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec95076_12065_1_652 q p) (ec95076_12065_1_453 q p) (ec95076_12065_1_398 q p) ec95076_12065_1_222 ec95076_12065_1_371 (ec95076_12065_1_648 q p ec95076_12065_1_13 (ec95076_12065_1_453 q p) ec95076_12065_1_213 (ec95076_12065_1_752 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec95076_12065_1_652 q p) ec95076_12065_1_61 (ec95076_12065_1_352 q p) ec95076_12065_1_167 ec95076_12065_1_277 (ec95076_12065_1_647 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec95076_12065_1_774 q p)) (ec95076_12065_1_751 q p)) (ec95076_12065_1_404 q p)) (ec95076_12065_1_898 q p)

private theorem ec95076_12065_1_903 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_448 ec95076_12065_1_576) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_827 q p (ec95076_12065_1_860 q p)

private theorem ec95076_12065_1_904 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_673 q p) (Nat.add ec95076_12065_1_587 ec95076_12065_1_479) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_901 q p (ec95076_12065_1_678 q p ec95076_12065_1_354 ec95076_12065_1_342 Bool.false Bool.true (ec95076_12065_1_679 q p ec95076_12065_1_339 Bool.false (nat_lit 3) (ec95076_12065_1_680 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_12065_1_129 (nat_lit 0) ec95076_12065_1_311 (ec95076_12065_1_681 q p) (ec95076_12065_1_675 q p ec95076_12065_1_41 ec95076_12065_1_129 (ec95076_12065_1_489 q p) (ec95076_12065_1_760 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec95076_12065_1_129 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.true)))) (ec95076_12065_1_679 q p ec95076_12065_1_327 Bool.true (nat_lit 1868) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec95076_12065_1_673 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_12065_1_61 (nat_lit 0) ec95076_12065_1_297 (ec95076_12065_1_681 q p) (ec95076_12065_1_800 q p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))

private theorem ec95076_12065_1_905 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (ec95076_12065_1_453 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec95076_12065_1_352 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_149 (ec95076_12065_1_623 q p) (Nat.add ec95076_12065_1_456 ec95076_12065_1_366) (ec95076_12065_1_453 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec95076_12065_1_352 q p)) ec95076_12065_1_220 (Nat.mul (nat_lit 2) ec95076_12065_1_278) (ec95076_12065_1_647 q p ec95076_12065_1_13 (ec95076_12065_1_453 q p) ec95076_12065_1_213 (ec95076_12065_1_752 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_12065_1_652 q p) (ec95076_12065_1_352 q p) ec95076_12065_1_278 (nat_lit 2) (ec95076_12065_1_648 q p ec95076_12065_1_58 (ec95076_12065_1_352 q p) (ec95076_12065_1_518 q p) (ec95076_12065_1_646 q p))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec95076_12065_1_902 q p)

private theorem ec95076_12065_1_906 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (ec95076_12065_1_519 q p) ec95076_12065_1_129 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 9556) ec95076_12065_1_139 (ec95076_12065_1_654 q p) (Nat.add ec95076_12065_1_587 ec95076_12065_1_479) (ec95076_12065_1_519 q p) ec95076_12065_1_129 (Nat.add ec95076_12065_1_236 ec95076_12065_1_345) (ec95076_12065_1_188 ec95076_12065_1_41) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec95076_12065_1_673 q p) (ec95076_12065_1_378 q p) ec95076_12065_1_369 ec95076_12065_1_236 ec95076_12065_1_345 (ec95076_12065_1_675 q p (nat_lit 1) (ec95076_12065_1_378 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9556)) (ec95076_12065_1_799 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec95076_12065_1_673 q p) ec95076_12065_1_358 ec95076_12065_1_338 (nat_lit 64) (ec95076_12065_1_675 q p ec95076_12065_1_84 ec95076_12065_1_358 (ec95076_12065_1_538 q p) (ec95076_12065_1_672 q p)))) (ec95076_12065_1_674 q p ec95076_12065_1_41 ec95076_12065_1_129 (ec95076_12065_1_489 q p) (ec95076_12065_1_760 q p)) (nat_lit 3) (@Eq.refl Bool Bool.true) (ec95076_12065_1_904 q p)

private theorem ec95076_12065_1_907 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le ec95076_12065_1_61 (ec95076_12065_1_380 q p) → False :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le ec95076_12065_1_61 (ec95076_12065_1_380 q p)) ec95076_12065_1_129 (ec95076_12065_1_519 q p) (ec95076_12065_1_53 (nat_lit 64) ec95076_12065_1_61 (ec95076_12065_1_365 q p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule) (ec95076_12065_1_906 q p)

private theorem ec95076_12065_1_908 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (ec95076_12065_1_380 q p) ec95076_12065_1_61 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe ec95076_12065_1_61 (ec95076_12065_1_380 q p) (ec95076_12065_1_907 q p)

private theorem ec95076_12065_1_909 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_660 q p) (Nat.add ec95076_12065_1_320 ec95076_12065_1_141) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_664 q p (ec95076_12065_1_380 q p) ec95076_12065_1_61 ec95076_12065_1_320 ec95076_12065_1_141 (ec95076_12065_1_666 q p (ec95076_12065_1_365 q p) ec95076_12065_1_287 (nat_lit 18446744073709551616) (ec95076_12065_1_662 q p ec95076_12065_1_43 (ec95076_12065_1_365 q p) (ec95076_12065_1_514 q p) (ec95076_12065_1_659 q p))) (ec95076_12065_1_797 q p) (ec95076_12065_1_908 q p)

private theorem ec95076_12065_1_910 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_660 q p) (Nat.mul (Nat.succ (nat_lit 18446744073709551615)) ec95076_12065_1_379) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_665 q p ec95076_12065_1_379 Bool.true (nat_lit 18446744073709551615) (ec95076_12065_1_909 q p)

private theorem ec95076_12065_1_911 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_660 q p) ec95076_12065_1_496 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_660 q p) (Nat.add ec95076_12065_1_414 ec95076_12065_1_496) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_667 q p ec95076_12065_1_414 ec95076_12065_1_496 Bool.true Bool.true (ec95076_12065_1_910 q p)

private theorem ec95076_12065_1_912 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec95076_12065_1_453 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) (ec95076_12065_1_352 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_64 (ec95076_12065_1_453 q p) (ec95076_12065_1_352 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec95076_12065_1_80 (ec95076_12065_1_622 q p) (Nat.add ec95076_12065_1_211 ec95076_12065_1_527) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec95076_12065_1_453 q p) (nat_lit 0) (ec95076_12065_1_105 ec95076_12065_1_20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec95076_12065_1_650 q p)) (ec95076_12065_1_645 q p ec95076_12065_1_20 (ec95076_12065_1_453 q p) ec95076_12065_1_229 (ec95076_12065_1_750 q p)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec95076_12065_1_656 q p ec95076_12065_1_211 ec95076_12065_1_527 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec95076_12065_1_650 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_12065_1_61 (nat_lit 0) ec95076_12065_1_137 (ec95076_12065_1_655 q p) (ec95076_12065_1_653 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec95076_12065_1_775 q p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule) (ec95076_12065_1_656 q p ec95076_12065_1_315 ec95076_12065_1_460 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec95076_12065_1_650 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec95076_12065_1_352 q p) (nat_lit 0) ec95076_12065_1_279 (ec95076_12065_1_655 q p) (ec95076_12065_1_653 q p ec95076_12065_1_52 (ec95076_12065_1_352 q p) (ec95076_12065_1_516 q p) (ec95076_12065_1_644 q p)) (ec95076_12065_1_250 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec95076_12065_1_650 q p) (ec95076_12065_1_398 q p) (ec95076_12065_1_453 q p) ec95076_12065_1_368 ec95076_12065_1_231 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec95076_12065_1_650 q p) ec95076_12065_1_61 (ec95076_12065_1_352 q p) ec95076_12065_1_148 ec95076_12065_1_290 (ec95076_12065_1_645 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec95076_12065_1_775 q p)) (ec95076_12065_1_645 q p ec95076_12065_1_52 (ec95076_12065_1_352 q p) (ec95076_12065_1_516 q p) (ec95076_12065_1_644 q p))) (ec95076_12065_1_653 q p ec95076_12065_1_20 (ec95076_12065_1_453 q p) ec95076_12065_1_229 (ec95076_12065_1_750 q p)) (ec95076_12065_1_404 q p))))) (ec95076_12065_1_905 q p)

private theorem ec95076_12065_1_913 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_703 ec95076_12065_1_740) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_853 q p (ec95076_12065_1_870 q p)

private theorem ec95076_12065_1_914 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_726 q p) (Nat.add ec95076_12065_1_349 ec95076_12065_1_209) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_730 q p (ec95076_12065_1_380 q p) ec95076_12065_1_61 ec95076_12065_1_349 ec95076_12065_1_209 (ec95076_12065_1_729 q p (ec95076_12065_1_365 q p) ec95076_12065_1_336 (nat_lit 18446744073709551616) (ec95076_12065_1_727 q p ec95076_12065_1_83 (ec95076_12065_1_365 q p) (ec95076_12065_1_696 q p) (ec95076_12065_1_728 q p))) (ec95076_12065_1_809 q p) (ec95076_12065_1_908 q p)

private theorem ec95076_12065_1_915 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_726 q p) ec95076_12065_1_639 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_726 q p) (Nat.add ec95076_12065_1_440 ec95076_12065_1_639) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_731 q p ec95076_12065_1_440 ec95076_12065_1_639 Bool.true Bool.true (ec95076_12065_1_914 q p)

private theorem ec95076_12065_1_916 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) ec95076_12065_1_771 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_763 ec95076_12065_1_771) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_788 q p ec95076_12065_1_763 ec95076_12065_1_771 Bool.false Bool.true (ec95076_12065_1_913 q p)

private theorem ec95076_12065_1_917 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_669 ec95076_12065_1_722) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_788 q p ec95076_12065_1_669 ec95076_12065_1_722 Bool.false Bool.false (ec95076_12065_1_791 q p ec95076_12065_1_663 Bool.false (nat_lit 31) (ec95076_12065_1_789 q p (ec95076_12065_1_89 q p) (ec95076_12065_1_362 q p) ec95076_12065_1_511 ec95076_12065_1_487 (ec95076_12065_1_792 q p (ec95076_12065_1_44 q p) ec95076_12065_1_503 (nat_lit 4) (ec95076_12065_1_783 q p ec95076_12065_1_344 (ec95076_12065_1_44 q p) (ec95076_12065_1_764 q p) (ec95076_12065_1_813 q p))) (ec95076_12065_1_785 q p ec95076_12065_1_325 (ec95076_12065_1_362 q p) (ec95076_12065_1_756 q p) (ec95076_12065_1_816 q p)) (ec95076_12065_1_303 q p))) (ec95076_12065_1_899 q p)

private theorem ec95076_12065_1_918 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_467 ec95076_12065_1_586) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_888 q p (ec95076_12065_1_912 q p)

private theorem ec95076_12065_1_919 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.mul (Nat.succ (nat_lit 31)) ec95076_12065_1_683) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_791 q p ec95076_12065_1_683 Bool.false (nat_lit 31) (ec95076_12065_1_918 q p)

private theorem ec95076_12065_1_920 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) ec95076_12065_1_670 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_685 ec95076_12065_1_670) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_788 q p ec95076_12065_1_685 ec95076_12065_1_670 Bool.false Bool.true (ec95076_12065_1_919 q p)

private theorem ec95076_12065_1_921 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_685 ec95076_12065_1_670) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_920 q p (ec95076_12065_1_903 q p)

private theorem ec95076_12065_1_922 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) ec95076_12065_1_754 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_743 ec95076_12065_1_754) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_788 q p ec95076_12065_1_743 ec95076_12065_1_754 Bool.true Bool.false (ec95076_12065_1_921 q p)

private theorem ec95076_12065_1_923 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_743 ec95076_12065_1_754) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_922 q p (ec95076_12065_1_917 q p)

private theorem ec95076_12065_1_924 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) ec95076_12065_1_804 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_795 ec95076_12065_1_804) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_788 q p ec95076_12065_1_795 ec95076_12065_1_804 Bool.true Bool.true (ec95076_12065_1_923 q p)

private theorem ec95076_12065_1_925 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_726 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_726 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_729 q p

private theorem ec95076_12065_1_926 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_704 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_704 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_94 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_719 q p

private theorem ec95076_12065_1_927 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_709 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_709 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_709 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_710 q p

private theorem ec95076_12065_1_928 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3460) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3460) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3460) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_178 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_708 q p

private theorem ec95076_12065_1_931 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12259964326927113589125711584710181102159796136776302592) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_88 (ec95076_12065_1_636 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12259964326927113589125711584710181102159796136776302592) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12259964326927113589125711584710181102159796136776302592) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_88 (ec95076_12065_1_636 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_88 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_661 q p

private theorem ec95076_12065_1_932 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_709 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_709 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_712 q p

private theorem ec95076_12065_1_934 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p)) ec95076_12065_1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_178 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_807 q p

private theorem ec95076_12065_1_935 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p) ec95076_12065_1_47 ec95076_12065_1_375 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_801 q p

private theorem ec95076_12065_1_937 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p) ec95076_12065_1_79 ec95076_12065_1_530 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_777 q p

private theorem ec95076_12065_1_938 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12259964326927113589125711584710181102159796136776302592) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_88 (ec95076_12065_1_636 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12259964326927113589125711584710181102159796136776302592) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12259964326927113589125711584710181102159796136776302592) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_88 (ec95076_12065_1_636 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_88 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_662 q p

private theorem ec95076_12065_1_939 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_88 (ec95076_12065_1_636 q p) ec95076_12065_1_43 (ec95076_12065_1_514 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_755 q p

private theorem ec95076_12065_1_941 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_704 q p) ec95076_12065_1_13 (ec95076_12065_1_594 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_803 q p

private theorem ec95076_12065_1_944 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1764) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1764) ec95076_12065_1_97 (ec95076_12065_1_690 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1764) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1764) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1764) ec95076_12065_1_97 (ec95076_12065_1_690 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_97 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_697 q p

private theorem ec95076_12065_1_948 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1764) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1764) ec95076_12065_1_97 (ec95076_12065_1_690 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1764) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1764) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1764) ec95076_12065_1_97 (ec95076_12065_1_690 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_97 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_694 q p

private theorem ec95076_12065_1_949 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec95076_12065_1_453 q p) (ec95076_12065_1_365 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_12065_1_453 q p) (ec95076_12065_1_365 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_548 q p

private theorem ec95076_12065_1_950 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_709 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_709 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_709 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_714 q p

private theorem ec95076_12065_1_951 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_709 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_709 q p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_709 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_713 q p

private theorem ec95076_12065_1_952 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 664613997892458157812832414654791680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 664613997892458157812832414654791680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 664613997892458157812832414654791680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_147 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_727 q p

private theorem ec95076_12065_1_953 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p) ec95076_12065_1_42 (ec95076_12065_1_630 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_806 q p

private theorem ec95076_12065_1_954 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3460) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3460) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3460) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_178 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_706 q p

private theorem ec95076_12065_1_955 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_704 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_704 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_94 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_718 q p

private theorem ec95076_12065_1_956 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_791 q p

private theorem ec95076_12065_1_957 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_704 q p) ec95076_12065_1_94 (ec95076_12065_1_704 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_715 q p

private theorem ec95076_12065_1_958 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_660 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_660 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_665 q p

private theorem ec95076_12065_1_959 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 664613997892458157812832414654791680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 664613997892458157812832414654791680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 664613997892458157812832414654791680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_147 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_724 q p

private theorem ec95076_12065_1_960 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p) ec95076_12065_1_178 (ec95076_12065_1_701 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_705 q p

private theorem ec95076_12065_1_961 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p) ec95076_12065_1_83 (ec95076_12065_1_696 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_796 q p

private theorem ec95076_12065_1_963 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1764) ec95076_12065_1_97 (ec95076_12065_1_690 q p) ec95076_12065_1_50 (ec95076_12065_1_640 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_770 q p

private theorem ec95076_12065_1_967 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_726 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_726 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_732 q p

private theorem ec95076_12065_1_968 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_704 q p)) (ec95076_12065_1_453 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_94 ec95076_12065_1_13) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_802 q p

private theorem ec95076_12065_1_969 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_660 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_660 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_660 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_664 q p

private theorem ec95076_12065_1_970 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_709 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_709 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_711 q p

private theorem ec95076_12065_1_973 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec95076_12065_1_585 q p) (ec95076_12065_1_356 q p)) → @LT.lt Real Real.instLT (ec95076_12065_1_930 q p) (ec95076_12065_1_929 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec95076_12065_1_585 q p) (ec95076_12065_1_356 q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec95076_12065_1_929 q p) (ec95076_12065_1_930 q p) h

private theorem ec95076_12065_1_974 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec95076_12065_1_585 q p) (ec95076_12065_1_356 q p)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec95076_12065_1_929 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec95076_12065_1_585 q p) (ec95076_12065_1_356 q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec95076_12065_1_930 q p) (ec95076_12065_1_929 q p) (ec95076_12065_1_31 q p ec95076_12065_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 2))).1 (ec95076_12065_1_973 q p h)

private theorem ec95076_12065_1_975 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec95076_12065_1_585 q p) (ec95076_12065_1_356 q p)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_12065_1_930 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_12065_1_929 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec95076_12065_1_585 q p) (ec95076_12065_1_356 q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec95076_12065_1_930 q p) (ec95076_12065_1_929 q p) (ec95076_12065_1_973 q p h) ((ec95076_12065_1_300 q p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_12065_1_465 (ec95076_12065_1_8 q p) ec95076_12065_1_811 (ec95076_12065_1_24 q p)))

private theorem ec95076_12065_1_976 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec95076_12065_1_585 q p) (ec95076_12065_1_356 q p)) → False :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec95076_12065_1_585 q p) (ec95076_12065_1_356 q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p) (Nat.add ec95076_12065_1_795 ec95076_12065_1_804) (ec95076_12065_1_924 q p (ec95076_12065_1_916 q p (ec95076_12065_1_897 q p (ec95076_12065_1_788 q p ec95076_12065_1_637 ec95076_12065_1_688 Bool.true Bool.false (ec95076_12065_1_956 q p ec95076_12065_1_627 Bool.true (nat_lit 31) (ec95076_12065_1_834 q p (ec95076_12065_1_975 q p h))) (ec95076_12065_1_956 q p ec95076_12065_1_686 Bool.false (nat_lit 31) (ec95076_12065_1_885 q p (ec95076_12065_1_64 (ec95076_12065_1_929 q p) (ec95076_12065_1_971 q p) (ec95076_12065_1_974 q p h) (ec95076_12065_1_149 (ec95076_12065_1_704 q p) (Nat.add ec95076_12065_1_461 ec95076_12065_1_386) (ec95076_12065_1_929 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec95076_12065_1_971 q p)) ec95076_12065_1_167 (Nat.mul (nat_lit 2) ec95076_12065_1_222) (ec95076_12065_1_955 q p (nat_lit 1) (ec95076_12065_1_929 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec95076_12065_1_941 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_12065_1_942 q p) (ec95076_12065_1_971 q p) ec95076_12065_1_222 (nat_lit 2) (ec95076_12065_1_926 q p ec95076_12065_1_13 (ec95076_12065_1_971 q p) (ec95076_12065_1_594 q p) (ec95076_12065_1_780 q p))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_12065_1_942 q p) ec95076_12065_1_461 ec95076_12065_1_386 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec95076_12065_1_942 q p) (ec95076_12065_1_929 q p) (ec95076_12065_1_943 q p) ec95076_12065_1_155 ec95076_12065_1_387 (ec95076_12065_1_926 q p (nat_lit 1) (ec95076_12065_1_929 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec95076_12065_1_941 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec95076_12065_1_942 q p) (ec95076_12065_1_971 q p) (ec95076_12065_1_962 q p) ec95076_12065_1_220 ec95076_12065_1_277 (ec95076_12065_1_968 q p) (ec95076_12065_1_955 q p ec95076_12065_1_58 (ec95076_12065_1_962 q p) (ec95076_12065_1_936 q p) (ec95076_12065_1_957 q p))) (ec95076_12065_1_949 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec95076_12065_1_942 q p) (ec95076_12065_1_962 q p) (ec95076_12065_1_971 q p) ec95076_12065_1_278 ec95076_12065_1_220 (ec95076_12065_1_926 q p ec95076_12065_1_58 (ec95076_12065_1_962 q p) (ec95076_12065_1_936 q p) (ec95076_12065_1_957 q p)) (ec95076_12065_1_968 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_88 (ec95076_12065_1_636 q p) (Nat.add ec95076_12065_1_414 ec95076_12065_1_496) (ec95076_12065_1_962 q p) (ec95076_12065_1_971 q p) (ec95076_12065_1_119 ec95076_12065_1_43) (ec95076_12065_1_108 ec95076_12065_1_16) (ec95076_12065_1_931 q p ec95076_12065_1_43 (ec95076_12065_1_962 q p) (ec95076_12065_1_514 q p) (ec95076_12065_1_659 q p)) (ec95076_12065_1_938 q p ec95076_12065_1_16 (ec95076_12065_1_971 q p) ec95076_12065_1_206 (ec95076_12065_1_939 q p)) (nat_lit 340282366920938463463374607431768211455) (@Eq.refl Bool Bool.true) Bool.true (ec95076_12065_1_911 q p (ec95076_12065_1_667 q p ec95076_12065_1_412 ec95076_12065_1_301 Bool.true Bool.true (ec95076_12065_1_958 q p ec95076_12065_1_383 Bool.true (nat_lit 18446744073709551615) (ec95076_12065_1_969 q p ec95076_12065_1_128 (ec95076_12065_1_966 q p) ec95076_12065_1_224 ec95076_12065_1_273 (ec95076_12065_1_666 q p ec95076_12065_1_61 ec95076_12065_1_144 (nat_lit 166153499473114484112975882535043071) (ec95076_12065_1_938 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12259964326927113589125711584710181102159796136776302592)) (ec95076_12065_1_776 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec95076_12065_1_945 q p) (ec95076_12065_1_971 q p) ec95076_12065_1_190 (nat_lit 18446744073709551616) (ec95076_12065_1_931 q p ec95076_12065_1_16 (ec95076_12065_1_971 q p) ec95076_12065_1_206 (ec95076_12065_1_939 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p) (Nat.add ec95076_12065_1_440 ec95076_12065_1_639) ec95076_12065_1_128 (ec95076_12065_1_966 q p) (Nat.mul (nat_lit 166153499473114484112975882535043071) ec95076_12065_1_209) (Nat.mul (nat_lit 18446744073709551616) ec95076_12065_1_310) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec95076_12065_1_933 q p) ec95076_12065_1_61 ec95076_12065_1_209 (nat_lit 166153499473114484112975882535043071) (ec95076_12065_1_809 q p)) (ec95076_12065_1_925 q p (ec95076_12065_1_971 q p) ec95076_12065_1_310 (nat_lit 18446744073709551616) (ec95076_12065_1_952 q p ec95076_12065_1_42 (ec95076_12065_1_971 q p) (ec95076_12065_1_947 q p) (ec95076_12065_1_961 q p))) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec95076_12065_1_915 q p (ec95076_12065_1_731 q p ec95076_12065_1_426 ec95076_12065_1_522 Bool.true Bool.false (ec95076_12065_1_967 q p ec95076_12065_1_397 Bool.true (nat_lit 18446744073709551615) (ec95076_12065_1_730 q p ec95076_12065_1_107 (ec95076_12065_1_929 q p) ec95076_12065_1_281 ec95076_12065_1_267 (ec95076_12065_1_925 q p ec95076_12065_1_61 ec95076_12065_1_221 (nat_lit 9007199254740992) (ec95076_12065_1_952 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 664613997892458157812832414654791680)) (ec95076_12065_1_808 q p))) (ec95076_12065_1_959 q p ec95076_12065_1_15 (ec95076_12065_1_929 q p) ec95076_12065_1_205 (ec95076_12065_1_953 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec95076_12065_1_929 q p) ec95076_12065_1_107 (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec95076_12065_1_929 q p) ec95076_12065_1_107) (ec95076_12065_1_965 q p) ec95076_12065_1_446 (ec95076_12065_1_53 (nat_lit 53) (ec95076_12065_1_929 q p) ec95076_12065_1_61 (ec95076_12065_1_974 q p h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p) (Nat.add ec95076_12065_1_520 ec95076_12065_1_507) ec95076_12065_1_446 (ec95076_12065_1_965 q p) (Nat.add ec95076_12065_1_276 ec95076_12065_1_332) (ec95076_12065_1_180 ec95076_12065_1_79) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec95076_12065_1_964 q p) ec95076_12065_1_129 ec95076_12065_1_370 ec95076_12065_1_276 ec95076_12065_1_332 (ec95076_12065_1_954 q p ec95076_12065_1_18 ec95076_12065_1_129 ec95076_12065_1_199 (ec95076_12065_1_935 q p)) (ec95076_12065_1_970 q p ec95076_12065_1_358 ec95076_12065_1_313 (nat_lit 53) (ec95076_12065_1_954 q p ec95076_12065_1_47 ec95076_12065_1_358 ec95076_12065_1_375 (ec95076_12065_1_937 q p)))) (ec95076_12065_1_928 q p ec95076_12065_1_79 (ec95076_12065_1_965 q p) ec95076_12065_1_530 (ec95076_12065_1_960 q p)) (nat_lit 7) (@Eq.refl Bool Bool.true) (ec95076_12065_1_950 q p ec95076_12065_1_520 ec95076_12065_1_507 Bool.false Bool.true (ec95076_12065_1_950 q p ec95076_12065_1_341 ec95076_12065_1_436 Bool.false Bool.false (ec95076_12065_1_932 q p ec95076_12065_1_317 Bool.false (nat_lit 7) (ec95076_12065_1_951 q p ec95076_12065_1_129 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_12065_1_283 (nat_lit 0) (ec95076_12065_1_928 q p ec95076_12065_1_18 ec95076_12065_1_129 ec95076_12065_1_199 (ec95076_12065_1_935 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec95076_12065_1_964 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec95076_12065_1_129 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.true)))) (ec95076_12065_1_932 q p ec95076_12065_1_399 Bool.false (nat_lit 423) (ec95076_12065_1_951 q p ec95076_12065_1_358 ec95076_12065_1_61 ec95076_12065_1_312 ec95076_12065_1_207 (ec95076_12065_1_928 q p ec95076_12065_1_47 ec95076_12065_1_358 ec95076_12065_1_375 (ec95076_12065_1_937 q p)) (ec95076_12065_1_934 q p) ec95076_12065_1_584))) (ec95076_12065_1_950 q p ec95076_12065_1_454 ec95076_12065_1_261 Bool.true Bool.true (ec95076_12065_1_927 q p ec95076_12065_1_126 (ec95076_12065_1_940 q p) ec95076_12065_1_271 ec95076_12065_1_347 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_12065_1_964 q p) ec95076_12065_1_61 ec95076_12065_1_194 (nat_lit 425) (ec95076_12065_1_928 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3460)) (ec95076_12065_1_805 q p))) (ec95076_12065_1_970 q p (ec95076_12065_1_965 q p) ec95076_12065_1_335 (nat_lit 8) (ec95076_12065_1_954 q p ec95076_12065_1_79 (ec95076_12065_1_965 q p) ec95076_12065_1_530 (ec95076_12065_1_960 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1764) ec95076_12065_1_97 (ec95076_12065_1_690 q p) (Nat.add ec95076_12065_1_407 ec95076_12065_1_413) ec95076_12065_1_126 (ec95076_12065_1_940 q p) (Nat.mul (nat_lit 425) ec95076_12065_1_157) (Nat.mul (nat_lit 8) ec95076_12065_1_248) (ec95076_12065_1_698 q p ec95076_12065_1_61 ec95076_12065_1_157 (nat_lit 425) (ec95076_12065_1_948 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1764)) (ec95076_12065_1_798 q p))) (ec95076_12065_1_700 q p (ec95076_12065_1_965 q p) ec95076_12065_1_248 (nat_lit 8) (ec95076_12065_1_944 q p ec95076_12065_1_7 (ec95076_12065_1_965 q p) ec95076_12065_1_197 (ec95076_12065_1_963 q p))) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec95076_12065_1_883 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec95076_12065_1_946 q p) ec95076_12065_1_385 Bool.true (nat_lit 7) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec95076_12065_1_946 q p) (ec95076_12065_1_972 q p) (ec95076_12065_1_965 q p) ec95076_12065_1_293 ec95076_12065_1_227 (ec95076_12065_1_944 q p ec95076_12065_1_50 (ec95076_12065_1_972 q p) (ec95076_12065_1_640 q p) (ec95076_12065_1_693 q p)) (ec95076_12065_1_948 q p ec95076_12065_1_7 (ec95076_12065_1_965 q p) ec95076_12065_1_197 (ec95076_12065_1_963 q p)) (ec95076_12065_1_975 q p h)))))) (ec95076_12065_1_927 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_12065_1_61 (nat_lit 0) ec95076_12065_1_207 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec95076_12065_1_964 q p)) (ec95076_12065_1_934 q p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))))))) (ec95076_12065_1_967 q p ec95076_12065_1_509 Bool.false (nat_lit 18446744073709551615) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec95076_12065_1_933 q p) (ec95076_12065_1_929 q p) (ec95076_12065_1_943 q p) ec95076_12065_1_298 ec95076_12065_1_451 (ec95076_12065_1_952 q p ec95076_12065_1_15 (ec95076_12065_1_929 q p) ec95076_12065_1_205 (ec95076_12065_1_953 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec95076_12065_1_933 q p) (ec95076_12065_1_971 q p) (ec95076_12065_1_962 q p) ec95076_12065_1_307 ec95076_12065_1_333 (ec95076_12065_1_959 q p ec95076_12065_1_42 (ec95076_12065_1_971 q p) (ec95076_12065_1_947 q p) (ec95076_12065_1_961 q p)) (ec95076_12065_1_959 q p ec95076_12065_1_83 (ec95076_12065_1_962 q p) (ec95076_12065_1_696 q p) (ec95076_12065_1_728 q p))) (ec95076_12065_1_949 q p)))))))) (ec95076_12065_1_958 q p ec95076_12065_1_225 Bool.true (nat_lit 3064991081731777716716694054300618330343990096948101119) (ec95076_12065_1_969 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_12065_1_61 (nat_lit 0) ec95076_12065_1_141 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec95076_12065_1_945 q p)) (ec95076_12065_1_797 q p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))))))))))))) (@Eq.refl Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem buffer_paid (h : P ∈ l.buffer i) : l.aff i P + p.zeta ≤ p.B ^ 4 :=
  le_trans (add_le_add h.2 le_rfl) (by 
                                         exact (@Classical.byContradiction (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec95076_12065_1_585 q p) (ec95076_12065_1_356 q p)) (ec95076_12065_1_976 q p)))

theorem zone_paid (hi : 1 ≤ i) (hik : i ≤ p.k) (h : P ∈ l.zone i) :
    l.aff i P + p.zeta ≤ p.B ^ 4 :=
  buffer_paid (zone_buffer_q846 hi hik h)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Tangent_Grades
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instFintypeBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instInhabitedBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.seg_le _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.seg_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Window.trims_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.mem_retained _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Graded congruence

`Deep p x f` says all lanes of the formal vector `x` have depth `f` (units c).

Two useful families of such predicates:
* `High p x S`: depth at least B⁴ on S.
* `l.Tight i x S`: depth at least the affine function for tangent `l`
  in degree `i`, plus precision ζ off S. In particular `S = Set.univ`
  gives the graded component and `S = ∅` its negligible subspace.

We never form quotient rings or actual spectra. Instead use congruence
`l.Cong i x y` in the graded component modulo negligible vectors. Track
possible shallowness via `S`: multiplication adds these sets; `High` allows
cutting them down, sometimes to `∅`, by the maximum rule.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

open Probes (Depth)

variable {q : ℕ} {p : Params q} {l : Tangent p p.psi} {E : Type} {D : Depth q E}
  {n : ℕ}

variable {x y z : Vec D n} {f g : Plane → ℝ}

namespace Deep

theorem zero : Deep p (0 : Vec D n) f :=
  fun _ => D.zero _

theorem neg (hx : Deep p x f) : Deep p (-x) f :=
  fun a => (hx a).neg

theorem add (hx : Deep p x f) (hy : Deep p y f) : Deep p (x + y) f :=
  fun a => (hx a).add_same (hy a)

theorem sub (hx : Deep p x f) (hy : Deep p y f) : Deep p (x - y) f :=
  fun a => (hx a).sub_same (hy a)

theorem sum {ι : Type*} {s : Finset ι} {x : ι → Vec D n}
    (h : ∀ i ∈ s, Deep p (x i) f) : Deep p (∑ i ∈ s, x i) f := by
  intro a
  rw [Finset.sum_apply]
  exact Depth.sum fun i hi => h i hi a

theorem conv {e : Plane → ℝ} (hx : Deep p x f) (hy : Deep p y g)
    (h : ∀ P Q, e (P + Q) ≤ f P + g Q) : Deep p (x * y) e := by
  intro a
  refine (hx a).mul (hy a) fun P Q => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (h P Q) p.c_pos.le

end Deep

variable {S T U : Set Plane} {P : Plane}

namespace High

theorem restrict (hx : High p x S) (h : T ⊆ S) : High p x T :=
  hx.high fun _ ht => (cap_on (h ht)).ge

end High

variable {i j : ℕ}

theorem ask_off (h : P ∉ S) : l.ask i S P = l.aff i P + p.zeta := ite_eq_right h

theorem aff_le_ask : l.aff i P ≤ l.ask i S P := by
  unfold ask
  split
  · exact le_rfl
  · exact le_add_of_nonneg_right p.zeta_pos.le

namespace Tight

theorem enlarge (hx : l.Tight i x S) (h : S ⊆ T) : l.Tight i x T := by
  refine hx.mono fun P => ?_
  by_cases ht : P ∈ T
  · rw [ask_on ht]
    exact aff_le_ask
  · rw [ask_off (mt (@h P) ht)]
    exact ask_le

theorem univ (hx : l.Tight i x S) : l.Tight i x Set.univ :=
  hx.enlarge (Set.subset_univ _)

theorem inter (hx : l.Tight i x S) (hx' : l.Tight i x T) : l.Tight i x (S ∩ T) := by
  refine (hx.sup hx').mono fun P => ?_
  by_cases hs : P ∈ S
  · apply le_max_of_le_right
    by_cases ht : P ∈ T
    · rw [ask_on (Set.mem_inter hs ht)]
      exact aff_le_ask
    · rw [ask_off ht]
      exact ask_le
  · rw [ask_off hs]
    exact le_max_of_le_left ask_le

theorem add (hx : l.Tight i x S) (hy : l.Tight i y S) : l.Tight i (x + y) S :=
  Deep.add hx hy

theorem sub (hx : l.Tight i x S) (hy : l.Tight i y S) : l.Tight i (x - y) S :=
  Deep.sub hx hy

theorem sum {ι : Type*} {s : Finset ι} {x : ι → Vec D n}
    (h : ∀ a ∈ s, l.Tight i (x a) S) : l.Tight i (∑ a ∈ s, x a) S :=
  Deep.sum h

theorem mul (hx : l.Tight i x S) (hy : l.Tight j y T)
    (h : ∀ P ∈ S, ∀ Q ∈ T, P + Q ∈ U) : l.Tight (i + j) (x * y) U := by
  refine hx.conv hy fun P Q => ?_
  by_cases hs : P ∈ S
  · by_cases ht : Q ∈ T
    · rw [ask_on (h _ hs _ ht), aff_add]
      exact add_le_add aff_le_ask aff_le_ask
    · refine ask_le.trans ?_
      rw [ask_off ht, aff_add, add_assoc]
      exact add_le_add aff_le_ask le_rfl
  · refine ask_le.trans ?_
    rw [ask_off hs, aff_add, add_right_comm]
    exact add_le_add le_rfl aff_le_ask

/-- Cut the possible shallowness set down when an alternative expression
gives high depth on the points to remove. -/
theorem cut (hx : l.Tight i x S) (hx' : High p x T)
    (h : ∀ P ∈ S, P ∉ U → P ∈ T ∧ l.aff i P + p.zeta ≤ p.B ^ 4) :
    l.Tight i x U := by
  refine (hx.sup hx').mono fun P => ?_
  by_cases hs : P ∈ S
  · by_cases hu : P ∈ U
    · rw [ask_on hu]
      exact le_max_of_le_left aff_le_ask
    obtain ⟨ht, hle⟩ := h P hs hu
    rw [cap_on ht]
    exact le_max_of_le_right (ask_le.trans hle)
  · rw [ask_off hs]
    exact le_max_of_le_left ask_le

end Tight

theorem Tight.reflCong (hx : l.Tight i x S) : l.Cong i x x :=
  ⟨hx.univ, by rw [sub_self]; exact Deep.zero⟩

/-- Patch two localized expressions when they agree to high depth on the
entire region of possible shallowness. -/
theorem Tight.patch (hx : l.Tight i x S) (hy : l.Tight i y S)
    (h : ∀ P ∈ S, l.aff i P + p.zeta ≤ p.B ^ 4) (hdiff : High p (x - y) S) :
    l.Cong i x y :=
  ⟨hx.univ, (hx.sub hy).cut hdiff fun P hs _ => ⟨hs, h P hs⟩⟩

namespace Cong

theorem tight (h : l.Cong i x y) (hx : l.Tight i x S) : l.Tight i y S := by
  simpa only [sub_sub_cancel] using hx.sub (h.err.enlarge (Set.empty_subset S))

theorem symm (h : l.Cong i x y) : l.Cong i y x :=
  ⟨h.tight h.grade, by simpa only [neg_sub] using h.err.neg⟩

theorem trans (h : l.Cong i x y) (h' : l.Cong i y z) : l.Cong i x z :=
  ⟨h.grade, by simpa only [sub_add_sub_cancel] using h.err.add h'.err⟩

variable {x' y' : Vec D n}

theorem sub (h : l.Cong i x x') (h' : l.Cong i y y') : l.Cong i (x - y) (x' - y') :=
  ⟨h.grade.sub h'.grade, by rw [sub_sub_sub_comm]; exact h.err.sub h'.err⟩

theorem mul (h : l.Cong i x x') (h' : l.Cong j y y') :
    l.Cong (i + j) (x * y) (x' * y') := by
  refine ⟨h.grade.mul h'.grade (by simp), ?_⟩
  rw [show x * y - x' * y' = (x - x') * y + x' * (y - y') by
    rw [sub_mul, mul_sub, sub_add_sub_cancel]]
  exact Tight.add (h.err.mul h'.grade (by simp)) (h.symm.grade.mul h'.err (by simp))

theorem sum {ι : Type*} {s : Finset ι} {x y : ι → Vec D n}
    (h : ∀ a ∈ s, l.Cong i (x a) (y a)) :
    l.Cong i (∑ a ∈ s, x a) (∑ a ∈ s, y a) := by
  refine ⟨Tight.sum fun a ha => (h a ha).grade, ?_⟩
  rw [← Finset.sum_sub_distrib]
  exact Tight.sum fun a ha => (h a ha).err

end Cong

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Tangent_Split
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local representatives

We use a fixed symbolic split per genuine vector and degree. The local part
`l.rep` obeys the graded bound when the vector is ready (has depth both
at the common wall and at the curved profile on the band). More precisely
it is tight on the zone, by `locate`. The `l.rem` remainder has high depth
on the wider strip.

Additionally, we arrange that both pieces preserve any bin wall bound
(of a particular form; there are only finitely many bins). This is used
in the multiplication argument.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

open Probes (Depth)

variable {q : ℕ} {p : Params q} {l : Tangent p p.psi} {E : Type} {D : Depth q E}
  {n : ℕ}

variable (l) {i : ℕ} {x : Sig n E (ZMod q)}

variable (D)

variable {D}

namespace Ready

theorem tight (hx : Ready p D i x) : l.Tight i (l.rep D i x) (l.zone i) :=
  ((exists_rep l D i x).choose_spec hx).1

theorem rem_high (hx : Ready p D i x) : High p (l.rem D i x) (l.strip i) :=
  ((exists_rep l D i x).choose_spec hx).2.1

/-! ## Linear relations -/

end Ready

theorem Ready.models (hx : Ready p D i x) : l.Models i x (l.rep D i x) :=
  ⟨hx.tight l, (hx.rem_high l).restrict zone_strip⟩

variable {l} {y : Vec D n}

theorem Models.sub {x' : Sig n E (ZMod q)} {y' : Vec D n}
    (h : l.Models i x y) (h' : l.Models i x' y') : l.Models i (x - x') (y - y') := by
  refine ⟨h.tight.sub h'.tight, ?_⟩
  rw [map_sub, sub_sub_sub_comm]
  exact h.high.sub h'.high

theorem Models.sum {ι : Type*} {s : Finset ι} {x : ι → Sig n E (ZMod q)}
    {y : ι → Vec D n} (h : ∀ a ∈ s, l.Models i (x a) (y a)) :
    l.Models i (∑ a ∈ s, x a) (∑ a ∈ s, y a) := by
  refine ⟨Tight.sum fun a ha => (h a ha).tight, ?_⟩
  rw [map_sum, ← Finset.sum_sub_distrib]
  exact Deep.sum fun a ha => (h a ha).high

/-- In particular, linear relations transfer to congruences on representatives. -/
theorem Ready.cong (hx : Ready p D i x) (h : l.Models i x y) :
    l.Cong i (l.rep D i x) y := by
  refine (hx.tight l).patch h.tight (fun _ => zone_paid hx.pos hx.le) ?_
  simpa only [sub_sub_sub_cancel_left] using h.high.sub (hx.models l).high

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Tangent_Action
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.seg_le _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.seg_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Window.trims_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.mem_retained _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Controller operations

The permutation action respects congruences. Modulo the graded ideal,
it also commutes with taking representatives: here we match near the
tangent using a buffer to absorb the controller's small horizontal
perturbation.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

open Probes (Depth)

variable {q : ℕ} {p : Params q} {l : Tangent p p.psi} {E : Type} {D : Depth q E}
  {n : ℕ}

theorem act_inv (D : Depth q E) (π : E → Equiv.Perm (Fin n)) :
    act D π⁻¹ = (act D π).symm := scrambleOver_inv ..

variable {π : E → Equiv.Perm (Fin n)} {i : ℕ} {x y : Vec D n}

namespace PermWall

theorem inv (h : PermWall p D π) : PermWall p D π⁻¹ := by
  intro j a
  unfold col
  rw [permEntry_inv]
  exact h a j

end PermWall

theorem Cong.action (hxy : l.Cong i x y) (h : PermWall p D π) :
    l.Cong i (act D π x) (act D π y) := by
  refine ⟨hxy.grade.action_q846 h (by simp), ?_⟩
  rw [← map_sub]
  exact hxy.err.action_q846 h (by simp)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Tangent_Zones
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.seg_le _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.seg_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Window.trims_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.mem_retained _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# More estimates on tangent zones

In particular:
* Momenta within zones satisfy the fraction tolerance.
* Even the weaker pin error bound ensures a summand is in its wider strip.
* At contact points in the target, the precision margin covers the boost.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {q : ℕ} {p : Params q} (l : Tangent p p.psi)

variable {l} {i j : ℕ} {P Q : Plane}

theorem cover (p : Params q) :
    ∃ S : Finset (Tangent p p.psi), ∀ P ∈ p.boostRegion, ∃ l ∈ S, P ∈ l.contact := by
  obtain ⟨S, hS⟩ := p.psi_cover.2
  refine ⟨S, fun P hP => ?_⟩
  obtain ⟨l, hl, h⟩ := hS _ hP.1
  exact ⟨l, hl, hP, h⟩

private theorem ec64359_3263_1_1 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B_ge q p

private theorem ec64359_3263_1_11 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_3263_1_5 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_3263_1_5 q p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_3263_1_5 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_3263_1_5 q p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_3263_1_5 q p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_3263_1_5 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_3263_1_5 q p) → @LE.le Real Real.instLE (ec64359_3263_1_5 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_3263_1_5 q p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec64359_3263_1_5 q p)

private theorem ec64359_3263_1_35 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_3263_1_5 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_3263_1_5 q p) ec64359_3263_1_12)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_3263_1_5 q p) ec64359_3263_1_12)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec64359_3263_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_3263_1_5 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_3263_1_5 q p) → @LE.le Real Real.instLE (ec64359_3263_1_5 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_3263_1_5 q p) ec64359_3263_1_12) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec64359_3263_1_11 q p ec64359_3263_1_12 (@Eq.refl Bool Bool.true)).2

private theorem ec64359_3263_1_61 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec64359_3263_1_40 ec64359_3263_1_14) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec64359_3263_1_14) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec64359_3263_1_14) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec64359_3263_1_40 ec64359_3263_1_14 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

private theorem ec64359_3263_1_88 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec64359_3263_1_17 ec64359_3263_1_84 ec64359_3263_1_17 ec64359_3263_1_84 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40004) ec64359_3263_1_17 ec64359_3263_1_84

private theorem ec64359_3263_1_89 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec64359_3263_1_17 ec64359_3263_1_84 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec64359_3263_1_17 ec64359_3263_1_84) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_3263_1_17 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40004) ec64359_3263_1_17 ec64359_3263_1_84

private theorem ec64359_3263_1_90 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec64359_3263_1_17 ec64359_3263_1_84 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec64359_3263_1_17 ec64359_3263_1_84) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_3263_1_17 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40004) ec64359_3263_1_17 ec64359_3263_1_84

private theorem ec64359_3263_1_118 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec64359_3263_1_17 ec64359_3263_1_84 ec64359_3263_1_4 ec64359_3263_1_31 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40004) ec64359_3263_1_17 ec64359_3263_1_84 ec64359_3263_1_4 ec64359_3263_1_72 ec64359_3263_1_31 ec64359_3263_1_88

private theorem ec64359_3263_1_124 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 64976) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64976) ec64359_3263_1_45 (ec64359_3263_1_123 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64976) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 64976) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 64976) ec64359_3263_1_45 (ec64359_3263_1_123 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_3263_1_45 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 64976) ec64359_3263_1_45 (ec64359_3263_1_123 q p)

private theorem ec64359_3263_1_126 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64976) ec64359_3263_1_45 (ec64359_3263_1_123 q p) ec64359_3263_1_45 (ec64359_3263_1_123 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 64976) ec64359_3263_1_45 (ec64359_3263_1_123 q p)

private theorem ec64359_3263_1_127 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 64976) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64976) ec64359_3263_1_45 (ec64359_3263_1_123 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64976) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 64976) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64976) ec64359_3263_1_45 (ec64359_3263_1_123 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 64976) ec64359_3263_1_45 (ec64359_3263_1_123 q p)

private theorem ec64359_3263_1_128 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 64976) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64976) ec64359_3263_1_45 (ec64359_3263_1_123 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64976) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 64976) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 64976) ec64359_3263_1_45 (ec64359_3263_1_123 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_3263_1_45 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 64976) ec64359_3263_1_45 (ec64359_3263_1_123 q p)

private theorem ec64359_3263_1_129 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_3263_1_125 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_3263_1_125 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_3263_1_125 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec64359_3263_1_125 q p)

private theorem ec64359_3263_1_130 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_3263_1_125 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_3263_1_125 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec64359_3263_1_125 q p)

private theorem ec64359_3263_1_131 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_3263_1_125 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_3263_1_125 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec64359_3263_1_125 q p)

private theorem ec64359_3263_1_132 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_3263_1_125 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_3263_1_125 q p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_3263_1_125 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec64359_3263_1_125 q p)

private theorem ec64359_3263_1_133 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_3263_1_125 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_3263_1_125 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec64359_3263_1_125 q p)

private theorem ec64359_3263_1_134 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_3263_1_125 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_3263_1_125 q p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_3263_1_125 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec64359_3263_1_125 q p)

private theorem ec64359_3263_1_137 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64976) ec64359_3263_1_45 (ec64359_3263_1_123 q p) ec64359_3263_1_39 (ec64359_3263_1_119 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_3263_1_127 q p ec64359_3263_1_39 ec64359_3263_1_75 (ec64359_3263_1_119 q p) (ec64359_3263_1_126 q p)

private theorem ec64359_3263_1_138 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64976) ec64359_3263_1_45 (ec64359_3263_1_123 q p) ec64359_3263_1_38 (ec64359_3263_1_115 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_3263_1_127 q p ec64359_3263_1_38 (ec64359_3263_1_50 q p) (ec64359_3263_1_115 q p) (ec64359_3263_1_137 q p)

private theorem ec64359_3263_1_139 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_3263_1_72 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40004) ec64359_3263_1_17 ec64359_3263_1_84 (Nat.add ec64359_3263_1_32 ec64359_3263_1_41) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_3263_1_72 (nat_lit 0) (ec64359_3263_1_18 ec64359_3263_1_4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec64359_3263_1_87) (ec64359_3263_1_89 ec64359_3263_1_4 ec64359_3263_1_72 ec64359_3263_1_31 ec64359_3263_1_88) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec64359_3263_1_87 ec64359_3263_1_32 ec64359_3263_1_41 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec64359_3263_1_87 ec64359_3263_1_27 Bool.true (nat_lit 9999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec64359_3263_1_87 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_3263_1_19 (nat_lit 0) ec64359_3263_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec64359_3263_1_87) (ec64359_3263_1_90 (nat_lit 1) ec64359_3263_1_19 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec64359_3263_1_118) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec64359_3263_1_87 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) ec64359_3263_1_19) ec64359_3263_1_72 ec64359_3263_1_28 ec64359_3263_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec64359_3263_1_87 ec64359_3263_1_19 ec64359_3263_1_23 (nat_lit 10000) (ec64359_3263_1_89 (nat_lit 1) ec64359_3263_1_19 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec64359_3263_1_118)) (ec64359_3263_1_90 ec64359_3263_1_4 ec64359_3263_1_72 ec64359_3263_1_31 ec64359_3263_1_88) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec64359_3263_1_72 ec64359_3263_1_19 Bool.false (nat_lit 10000) (nat_lit 0) ec64359_3263_1_61)))

private theorem ec64359_3263_1_140 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 64976) ec64359_3263_1_45 (ec64359_3263_1_123 q p)) (ec64359_3263_1_15 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_3263_1_45 ec64359_3263_1_37) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_3263_1_124 q p ec64359_3263_1_37 (ec64359_3263_1_15 q p) (ec64359_3263_1_113 q p) (ec64359_3263_1_138 q p)

private theorem ec64359_3263_1_141 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64976) ec64359_3263_1_45 (ec64359_3263_1_123 q p) ec64359_3263_1_37 (ec64359_3263_1_113 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_3263_1_127 q p ec64359_3263_1_37 (ec64359_3263_1_15 q p) (ec64359_3263_1_113 q p) (ec64359_3263_1_138 q p)

private theorem ec64359_3263_1_142 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64976) ec64359_3263_1_45 (ec64359_3263_1_123 q p) ec64359_3263_1_34 ec64359_3263_1_111 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_3263_1_127 q p ec64359_3263_1_34 (ec64359_3263_1_48 q p) ec64359_3263_1_111 (ec64359_3263_1_141 q p)

private theorem ec64359_3263_1_143 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64976) ec64359_3263_1_45 (ec64359_3263_1_123 q p) ec64359_3263_1_29 ec64359_3263_1_102 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_3263_1_127 q p ec64359_3263_1_29 ec64359_3263_1_7 ec64359_3263_1_102 (ec64359_3263_1_142 q p)

private theorem ec64359_3263_1_144 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64976) ec64359_3263_1_45 (ec64359_3263_1_123 q p) ec64359_3263_1_26 ec64359_3263_1_92 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_3263_1_127 q p ec64359_3263_1_26 ec64359_3263_1_8 ec64359_3263_1_92 (ec64359_3263_1_143 q p)

private theorem ec64359_3263_1_145 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64976) ec64359_3263_1_45 (ec64359_3263_1_123 q p) ec64359_3263_1_24 ec64359_3263_1_82 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_3263_1_127 q p ec64359_3263_1_24 ec64359_3263_1_9 ec64359_3263_1_82 (ec64359_3263_1_144 q p)

private theorem ec64359_3263_1_146 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64976) ec64359_3263_1_45 (ec64359_3263_1_123 q p) ec64359_3263_1_13 ec64359_3263_1_42 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_3263_1_127 q p ec64359_3263_1_13 ec64359_3263_1_46 ec64359_3263_1_42 (ec64359_3263_1_145 q p)

private theorem ec64359_3263_1_147 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 64976) ec64359_3263_1_45 (ec64359_3263_1_123 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec64359_3263_1_46) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_3263_1_45 ec64359_3263_1_13) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_3263_1_128 q p ec64359_3263_1_13 ec64359_3263_1_46 ec64359_3263_1_42 (ec64359_3263_1_145 q p)

private theorem ec64359_3263_1_148 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64976) ec64359_3263_1_45 (ec64359_3263_1_123 q p) ec64359_3263_1_2 ec64359_3263_1_30 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_3263_1_127 q p ec64359_3263_1_2 ec64359_3263_1_10 ec64359_3263_1_30 (ec64359_3263_1_146 q p)

private theorem ec64359_3263_1_149 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec64359_3263_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec64359_3263_1_20 ec64359_3263_1_8) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_3263_1_125 q p) (Nat.add ec64359_3263_1_93 ec64359_3263_1_53) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_3263_1_134 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec64359_3263_1_20 ec64359_3263_1_8) ec64359_3263_1_10 ec64359_3263_1_93 ec64359_3263_1_53 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec64359_3263_1_125 q p) ec64359_3263_1_20 ec64359_3263_1_8 ec64359_3263_1_64 ec64359_3263_1_63 (ec64359_3263_1_131 q p ec64359_3263_1_9 ec64359_3263_1_60 (nat_lit 4) (ec64359_3263_1_128 q p ec64359_3263_1_24 ec64359_3263_1_9 ec64359_3263_1_82 (ec64359_3263_1_144 q p))) (ec64359_3263_1_128 q p ec64359_3263_1_26 ec64359_3263_1_8 ec64359_3263_1_92 (ec64359_3263_1_143 q p))) (ec64359_3263_1_124 q p ec64359_3263_1_2 ec64359_3263_1_10 ec64359_3263_1_30 (ec64359_3263_1_146 q p))

private theorem ec64359_3263_1_150 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_3263_1_125 q p) (Nat.add ec64359_3263_1_93 ec64359_3263_1_53) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_3263_1_149 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true))

private theorem ec64359_3263_1_151 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_3263_1_125 q p) (Nat.mul (Nat.succ (nat_lit 319)) ec64359_3263_1_109) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_3263_1_133 q p ec64359_3263_1_109 Bool.false (nat_lit 319) (ec64359_3263_1_150 q p)

private theorem ec64359_3263_1_152 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_3263_1_125 q p) ec64359_3263_1_91 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_3263_1_125 q p) (Nat.add ec64359_3263_1_110 ec64359_3263_1_91) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_3263_1_129 q p ec64359_3263_1_110 ec64359_3263_1_91 Bool.false Bool.false (ec64359_3263_1_151 q p)

private theorem ec64359_3263_1_153 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_3263_1_125 q p) (Nat.add ec64359_3263_1_97 ec64359_3263_1_107) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_3263_1_129 q p ec64359_3263_1_97 ec64359_3263_1_107 Bool.false Bool.false (ec64359_3263_1_133 q p ec64359_3263_1_94 Bool.false (nat_lit 4) (ec64359_3263_1_132 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec64359_3263_1_46) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec64359_3263_1_7) ec64359_3263_1_62 ec64359_3263_1_68 (ec64359_3263_1_131 q p ec64359_3263_1_46 ec64359_3263_1_57 (nat_lit 594) (ec64359_3263_1_147 q p)) (ec64359_3263_1_130 q p ec64359_3263_1_7 ec64359_3263_1_66 (nat_lit 256) (ec64359_3263_1_124 q p ec64359_3263_1_29 ec64359_3263_1_7 ec64359_3263_1_102 (ec64359_3263_1_142 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)).1)) (ec64359_3263_1_133 q p ec64359_3263_1_106 Bool.false (nat_lit 319) (ec64359_3263_1_132 q p ec64359_3263_1_75 (ec64359_3263_1_15 q p) ec64359_3263_1_81 ec64359_3263_1_73 (ec64359_3263_1_128 q p ec64359_3263_1_39 ec64359_3263_1_75 (ec64359_3263_1_119 q p) (ec64359_3263_1_126 q p)) (ec64359_3263_1_140 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec64359_3263_1_72 (ec64359_3263_1_5 q p) (ec64359_3263_1_1 q p) ec64359_3263_1_139)))

private theorem ec64359_3263_1_154 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_3263_1_125 q p) (Nat.add ec64359_3263_1_85 ec64359_3263_1_117) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_3263_1_129 q p ec64359_3263_1_85 ec64359_3263_1_117 Bool.false Bool.false (ec64359_3263_1_133 q p ec64359_3263_1_83 Bool.false (nat_lit 4249) (ec64359_3263_1_134 q p ec64359_3263_1_19 ec64359_3263_1_46 ec64359_3263_1_51 ec64359_3263_1_56 (ec64359_3263_1_128 q p (nat_lit 1) ec64359_3263_1_19 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 64976)) (ec64359_3263_1_148 q p)) (ec64359_3263_1_124 q p ec64359_3263_1_13 ec64359_3263_1_46 ec64359_3263_1_42 (ec64359_3263_1_145 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec64359_3263_1_46 ec64359_3263_1_19 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo))) (ec64359_3263_1_129 q p ec64359_3263_1_104 ec64359_3263_1_108 Bool.false Bool.false (ec64359_3263_1_133 q p ec64359_3263_1_101 Bool.false (nat_lit 31) (ec64359_3263_1_134 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 130) (ec64359_3263_1_15 q p)) (ec64359_3263_1_48 q p) ec64359_3263_1_79 ec64359_3263_1_71 (ec64359_3263_1_131 q p (ec64359_3263_1_15 q p) ec64359_3263_1_74 (nat_lit 130) (ec64359_3263_1_128 q p ec64359_3263_1_37 (ec64359_3263_1_15 q p) (ec64359_3263_1_113 q p) (ec64359_3263_1_138 q p))) (ec64359_3263_1_124 q p ec64359_3263_1_34 (ec64359_3263_1_48 q p) ec64359_3263_1_111 (ec64359_3263_1_141 q p)) (ec64359_3263_1_35 q p).2.1)) (ec64359_3263_1_133 q p ec64359_3263_1_105 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec64359_3263_1_125 q p) (ec64359_3263_1_50 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 120) (ec64359_3263_1_15 q p)) ec64359_3263_1_76 ec64359_3263_1_78 (ec64359_3263_1_128 q p ec64359_3263_1_38 (ec64359_3263_1_50 q p) (ec64359_3263_1_115 q p) (ec64359_3263_1_137 q p)) (ec64359_3263_1_130 q p (ec64359_3263_1_15 q p) ec64359_3263_1_73 (nat_lit 120) (ec64359_3263_1_140 q p)) (ec64359_3263_1_11 q p ec64359_3263_1_16 (@Eq.refl Bool Bool.true)).2.2.1)))

private theorem ec64359_3263_1_155 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_3263_1_125 q p) (Nat.add ec64359_3263_1_110 ec64359_3263_1_91) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_3263_1_152 q p (ec64359_3263_1_133 q p ec64359_3263_1_86 Bool.false (nat_lit 1279) (ec64359_3263_1_134 q p ec64359_3263_1_46 ec64359_3263_1_9 ec64359_3263_1_57 ec64359_3263_1_59 (ec64359_3263_1_147 q p) (ec64359_3263_1_124 q p ec64359_3263_1_24 ec64359_3263_1_9 ec64359_3263_1_82 (ec64359_3263_1_144 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)))

private theorem ec64359_3263_1_156 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_3263_1_125 q p) (Nat.add ec64359_3263_1_98 ec64359_3263_1_114) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_3263_1_129 q p ec64359_3263_1_98 ec64359_3263_1_114 Bool.false Bool.false (ec64359_3263_1_133 q p ec64359_3263_1_95 Bool.false (nat_lit 319) (ec64359_3263_1_134 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec64359_3263_1_7) ec64359_3263_1_8 ec64359_3263_1_69 ec64359_3263_1_65 (ec64359_3263_1_131 q p ec64359_3263_1_7 ec64359_3263_1_67 (nat_lit 4) (ec64359_3263_1_128 q p ec64359_3263_1_29 ec64359_3263_1_7 ec64359_3263_1_102 (ec64359_3263_1_142 q p))) (ec64359_3263_1_124 q p ec64359_3263_1_26 ec64359_3263_1_8 ec64359_3263_1_92 (ec64359_3263_1_143 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 625) (nat_lit 4) (nat_lit 5) (@Eq.refl Bool Bool.true)))) (ec64359_3263_1_153 q p)

private theorem ec64359_3263_1_157 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_3263_1_125 q p) (Nat.add ec64359_3263_1_99 ec64359_3263_1_116) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_3263_1_129 q p ec64359_3263_1_99 ec64359_3263_1_116 Bool.false Bool.false (ec64359_3263_1_133 q p ec64359_3263_1_96 Bool.false (nat_lit 319) (ec64359_3263_1_134 q p ec64359_3263_1_10 ec64359_3263_1_75 ec64359_3263_1_54 ec64359_3263_1_80 (ec64359_3263_1_128 q p ec64359_3263_1_2 ec64359_3263_1_10 ec64359_3263_1_30 (ec64359_3263_1_146 q p)) (ec64359_3263_1_124 q p ec64359_3263_1_39 ec64359_3263_1_75 (ec64359_3263_1_119 q p) (ec64359_3263_1_126 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec64359_3263_1_72 Bool.false (nat_lit 10000) (nat_lit 1) ec64359_3263_1_61))) (ec64359_3263_1_155 q p)

private theorem ec64359_3263_1_158 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_3263_1_125 q p) ec64359_3263_1_121 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_3263_1_125 q p) (Nat.add ec64359_3263_1_122 ec64359_3263_1_121) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_3263_1_129 q p ec64359_3263_1_122 ec64359_3263_1_121 Bool.false Bool.false (ec64359_3263_1_157 q p)

private theorem ec64359_3263_1_159 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_3263_1_125 q p) (Nat.add ec64359_3263_1_122 ec64359_3263_1_121) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_3263_1_158 q p (ec64359_3263_1_156 q p)

private theorem ec64359_3263_1_160 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_3263_1_125 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_3263_1_125 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_3263_1_133 q p

private theorem ec64359_3263_1_161 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 64976) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64976) ec64359_3263_1_45 (ec64359_3263_1_123 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64976) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 64976) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 64976) ec64359_3263_1_45 (ec64359_3263_1_123 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_3263_1_45 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_3263_1_124 q p

private theorem ec64359_3263_1_165 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_3263_1_125 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_3263_1_125 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_3263_1_125 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_3263_1_129 q p

private theorem ec64359_3263_1_168 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), Not (@LT.lt Real (@Preorder.toLT Real Real.instPreorder) (ec64359_3263_1_44 q p) (ec64359_3263_1_43 q p)) → False :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Not (@LT.lt Real (@Preorder.toLT Real Real.instPreorder) (ec64359_3263_1_44 q p) (ec64359_3263_1_43 q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 64976) ec64359_3263_1_45 (ec64359_3263_1_123 q p) (Nat.add ec64359_3263_1_135 ec64359_3263_1_136) (ec64359_3263_1_165 q p ec64359_3263_1_135 ec64359_3263_1_136 Bool.true Bool.false (ec64359_3263_1_165 q p ec64359_3263_1_112 ec64359_3263_1_120 Bool.true Bool.false (ec64359_3263_1_165 q p ec64359_3263_1_103 ec64359_3263_1_58 Bool.false Bool.true (ec64359_3263_1_160 q p ec64359_3263_1_100 Bool.false (nat_lit 31) (ec64359_3263_1_132 q p (ec64359_3263_1_166 q p) (ec64359_3263_1_163 q p) ec64359_3263_1_70 ec64359_3263_1_77 (ec64359_3263_1_128 q p ec64359_3263_1_34 (ec64359_3263_1_166 q p) ec64359_3263_1_111 (ec64359_3263_1_141 q p)) (ec64359_3263_1_161 q p ec64359_3263_1_38 (ec64359_3263_1_163 q p) (ec64359_3263_1_115 q p) (ec64359_3263_1_137 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec64359_3263_1_164 q p) (ec64359_3263_1_162 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLt (ec64359_3263_1_162 q p) (ec64359_3263_1_164 q p) h) ((ec64359_3263_1_35 q p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_3263_1_72 (ec64359_3263_1_5 q p) ec64359_3263_1_139 (ec64359_3263_1_1 q p)))))) (ec64359_3263_1_160 q p ec64359_3263_1_55 Bool.true (nat_lit 4249) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec64359_3263_1_167 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_3263_1_19 (nat_lit 0) ec64359_3263_1_52 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec64359_3263_1_167 q p)) (ec64359_3263_1_161 q p (nat_lit 1) ec64359_3263_1_19 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 64976)) (ec64359_3263_1_148 q p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec64359_3263_1_154 q p)) (ec64359_3263_1_159 q p)) (@Eq.refl Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem contact_zone : l.contact ⊆ l.zone p.k := by
  rintro P ⟨⟨⟨hl, hu⟩, hs⟩, he⟩
  have hin : P 0 / p.k ∈ Set.Icc 1 (q : ℝ) :=
    ⟨by linarith [p.eta_pos], by linarith [p.eta_pos]⟩
  have hp : 0 < P 0 := lt_of_lt_of_le zero_lt_one (hz_one p.k_pos hin.1)
  refine ⟨?_, ?_, ?_⟩
  · by_contra! h
    linarith [l.gap _ hin h, p.zeta_pos]
  · rw [← le_div_iff₀ hp]
    exact le_trans (by linarith [p.T_pos]) hs.1
  · rw [← div_lt_iff₀ hp]
    exact hs.2.trans_lt (by 
                              exact (@Classical.byContradiction (@LT.lt Real (@Preorder.toLT Real Real.instPreorder) (ec64359_3263_1_44 q p) (ec64359_3263_1_43 q p)) (ec64359_3263_1_168 q p)))

theorem contact_strip_unit (h : P ∈ l.contact) : (p.k : ℝ)⁻¹ • P ∈ l.strip 1 := by
  have hs := zone_strip (contact_zone h)
  change |P 0 / p.k - l.t0| ≤ _ at hs
  simpa [strip, dev, div_eq_inv_mul] using hs

theorem goal_small (h : P ∈ l.contact) : goal p P ≤ p.B ^ 4 :=
  (goal_bound_q846 h).trans (zone_paid p.k_pos le_rfl (contact_zone h))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Tangent_Power
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Recovering the power

We apply filtered multiplication to each pair of bins, linearity across
the fans, and controller compatibility across the two branches. Then
cancel the lower packet in the graded quotient: we can even do this
locally, at each stage independently, because the product we compare
to is already made of two upward factors.

Thus in the quotient the pulse computes an ordinary power: the power
of a single representative.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

open Probes (Depth)

variable {q : ℕ} {p : Params q} {l : Tangent p p.psi} {E : Type} {D : Depth q E}
  {n : ℕ} {V : View Plane E} {s : Setup p V n (ZMod q)}

variable {i h : ℕ} {x y : Sig n E (ZMod q)} {U : Cell}

namespace Context

variable (t : Context s D)

include t

theorem permWall : PermWall p D s.ctrl := by
  intro j
  let z := fun a => permEntry (ZMod q) s.ctrl a j
  have hz : Held V p.S z := fun a =>
    s.hctrl.map fun π => if j = π.symm a then 1 else 0
  exact (t.cell hz).mono p.S_lower

theorem wall_off {b : p.Bin} (hx : Held V (U ⊔ s.walls.poly b) x) :
    High p (lift D x) (off b) :=
  (t.cell (hx.mono le_sup_right)).high fun P h => h.2.trans (s.walls.wall b P h.1)

theorem slope_up (l : Tangent p p.psi) (hx : Ready p D i x) (hw : Held V p.Kup x) :
    l.Tight i (l.rep D i x) (up p) :=
  t.slope_tight_q846 l hx hw fun h hs => (p.Kup_slope h hs).le

theorem slope_down (l : Tangent p p.psi) (hx : Ready p D i x) (hU : U = p.Kin ∨ U = p.Kdown)
    (hw : Held V U x) : l.Tight i (l.rep D i x) (down p) := by
  refine t.slope_tight_q846 l hx hw ?_
  rcases hU with rfl | rfl
  · exact fun h hs => (p.Kin_slope_q846 h hs).le
  · exact fun h hs => (p.Kdown_slope h hs).le

theorem upper (l : Tangent p p.psi) (hx : Ready p D i x) (hw : Held V p.Kup x) :
    l.Tight i (l.rep D i x) {P | 0 ≤ P 1} := by
  refine ((hx.tight l).inter (t.slope_up l hx hw)).enlarge ?_
  rintro P ⟨hz, hs⟩
  have := (le_div_iff₀ (zone_pos_q846 hx.pos hz)).mp
    (show 0 ≤ slope P from le_trans (by linarith [p.g_pos]) hs)
  rwa [zero_mul] at this

theorem lower (l : Tangent p p.psi) (hx : Ready p D i x) (hw : Held V p.Kdown x) :
    l.Tight i (l.rep D i x) {P | P 1 < 0} := by
  refine ((hx.tight l).inter (t.slope_down l hx (.inr rfl) hw)).enlarge ?_
  rintro P ⟨hz, hs⟩
  have hn : slope P < 0 := lt_of_le_of_lt hs (by linarith [p.g_pos])
  have := (div_lt_iff₀ (zone_pos_q846 hx.pos hz)).mp hn
  rwa [zero_mul] at this

/-- Branch output represents the product. -/
theorem branch (l : Tangent p p.psi) (hik : i + 1 ≤ p.k) (hh : h + 1 ≤ 4 * p.k)
    (hU : U = p.Kin ∨ U = p.Kdown) {g : Branch p n E (ZMod q)}
    (hg : g.Valid V s.walls U x y) (dx : Derived s 1 h x) (dy : Derived s i h y) :
    l.Cong (i + 1) (l.rep D (i + 1) (g.out (i + 1))) (l.rep D 1 x * l.rep D i y) := by
  have hcom : p.Kcom ≤ U := by
    rcases hU with rfl | rfl
    · exact p.Kcom_le_Kin
    · exact p.Kcom_le_Kdown
  have rx := t.ready dx (by omega) (by omega)
  have ry := t.ready dy (by omega) (by omega)
  have rout := t.ready (hg.derived_out hcom dx dy) hik hh
  have rb b := t.ready (hg.derived_x hcom dx b) rx.le (by omega)
  have rc c := t.ready (hg.derived_y dy c) ry.le (by omega)
  have rw' b c w (hw : w ∈ retained (i + 1) b c) :=
    t.ready (hg.derived_w hcom dx dy (mem_retained.mp hw)) hik hh
  -- Expand both factors into packet representatives.
  have mx : l.Cong 1 (l.rep D 1 x) (∑ b, l.rep D 1 (g.x b)) := by
    apply rx.cong
    rw [← hg.sum_x]
    exact Models.sum fun b _ => (rb b).models l
  have my : l.Cong i (l.rep D i y) (∑ c, l.rep D i (g.y c)) := by
    apply ry.cong
    rw [← hg.sum_y]
    exact Models.sum fun c _ => (rc c).models l
  -- Expand the output similarly, and compare at each pair of bins.
  refine (rout.cong (Models.sum fun b _ =>
    Models.sum fun c _ => Models.sum fun w hw => (rw' b c w hw).models l)).trans ?_
  have hm := mx.mul my
  rw [add_comm 1 i] at hm
  simp_rw [Finset.sum_mul, Finset.mul_sum] at hm
  refine (Cong.sum fun b _ => Cong.sum fun c _ => ?_).trans hm.symm
  exact multiply_q846 hik (rb b) (rc c)
    (t.wall_off (hg.held_x b)) (t.wall_off (hg.held_y c))
    (t.slope_down l (rb b) hU ((hg.held_x b).mono le_sup_left))
    (t.slope_up l (rc c) ((hg.held_y c).mono le_sup_left))
    (fun _ => mem_retained) (rw' b c)
    (fun w => t.wall_off (hg.held_w b c w)) (hg.sum_w b c)

variable {u a v : Sig n E (ZMod q)} {f : Fork p n E (ZMod q)}

theorem ready_u (hr : Run s u a i v) : Ready p D 1 u :=
  t.ready hr.derived_u p.k_pos (by have := p.k_pos; omega)

theorem ready_v (hr : Run s u a i v) (hik : i ≤ p.k) : Ready p D i v :=
  t.ready hr.derived hik (by omega)

/-- The two branches combine to one multiplication. -/
theorem fork (l : Tangent p p.psi) (hr : Run s u a i v)
    (hf : f.Valid s a v) (hik : i + 1 ≤ p.k) :
    l.Cong (i + 1) (l.rep D (i + 1) (f.raw s.ctrl (i + 1))) (l.rep D 1 u * l.rep D i v) := by
  -- Branch inputs, at height 3i+1.
  have dY : Derived s 1 (3 * i + 1) s.Y := Derived.input.mono (by omega)
  have dinv := hr.derived.perm s.hctrl_inv
  have da := hr.derived_a.mono (show 1 ≤ 3 * i + 1 by omega)
  have dv := hr.derived.mono (Nat.le_succ _)
  have rY := t.ready dY p.k_pos (by omega)
  have rb := t.ready s.derived_b p.k_pos (by omega)
  have ra := t.ready da p.k_pos (by omega)
  have rv := t.ready_v hr (by omega)
  have rinv := t.ready dinv rv.le (by omega)
  -- First branch, after permutation, represents b times v.
  have df := hf.fst.derived_out p.Kcom_le_Kin dY dinv
  have rf := t.ready df hik (by omega)
  have rp := t.ready (df.perm s.hctrl) hik (by omega)
  have first : l.Cong (i + 1) (l.rep D (i + 1) (scramble s.ctrl (f.fst.out (i + 1))))
      (l.rep D 1 s.b * l.rep D i v) := by
    refine (rf.action_q846 l rp t.permWall).trans ?_
    have br := t.branch l hik (by omega) (.inl rfl) hf.fst dY dinv
    refine (br.action t.permWall).trans ?_
    rw [map_mul, add_comm i 1]
    refine (rY.action_q846 l rb t.permWall).symm.mul ?_
    simpa only [act_inv, RingEquiv.apply_symm_apply] using
      (rv.action_q846 l rinv t.permWall.inv).action t.permWall
  -- Second branch represents a times v. Combine.
  have rs := t.ready (hf.snd.derived_out p.Kcom_le_Kdown da dv) hik (by omega)
  have second := t.branch l hik (by omega) (.inr rfl) hf.snd da dv
  have rr := t.ready (hr.derived_raw hf) hik (by omega)
  refine (rr.cong ((rp.models l).sub (rs.models l))).trans ((first.sub second).trans ?_)
  rw [← sub_mul, add_comm i 1]
  refine Cong.mul ?_ (rv.tight l).reflCong
  apply Cong.symm
  apply (t.ready_u hr).cong
  rw [← show s.b - a = u by rw [← hr.initial.add_eq, add_sub_cancel_right]]
  exact (rb.models l).sub (ra.models l)

/-- The gap split of an already upper-localized result preserves it
modulo the ideal: possible shallowness of the difference would have to
be simultaneously upstairs and downstairs. -/
theorem gap {z : Sig n E (ZMod q)}
    (hz : Ready p D i z) (hx : Ready p D i x) (hy : Ready p D i y)
    (sp : Gap p V z x y) (h : l.Tight i (l.rep D i z) {P | 0 ≤ P 1}) :
    l.Cong i (l.rep D i x) (l.rep D i z) := by
  have hc : l.Cong i (l.rep D i y) (l.rep D i z - l.rep D i x) := by
    apply hy.cong
    rw [← show z - x = y by rw [← sp.add_eq, add_sub_cancel_left]]
    exact (hz.models l).sub (hx.models l)
  apply Cong.symm
  refine ⟨h.univ, ?_⟩
  exact ((hc.tight (t.lower l hy sp.held_down)).inter (h.sub (t.upper l hx sp.held_up))).enlarge
    (fun P hp => not_lt_of_ge (show 0 ≤ P 1 from hp.2) hp.1)

theorem step (l : Tangent p p.psi) (hr : Run s u a i v)
    (hf : f.Valid s a v) (hik : i + 1 ≤ p.k)
    (sp : Gap p V (f.raw s.ctrl (i + 1)) x y) :
    l.Cong (i + 1) (l.rep D (i + 1) x) (l.rep D 1 u * l.rep D i v) := by
  have dz := hr.derived_raw hf
  have rz := t.ready dz hik (by omega)
  have rx := t.ready (dz.gap sp) hik (by omega)
  have ry := t.ready (dz.gap_down sp) hik (by omega)
  have hf' := t.fork l hr hf hik
  refine (t.gap rz rx ry sp (hf'.symm.tight ?_)).trans hf'
  rw [add_comm i 1]
  exact (t.upper l (t.ready_u hr) hr.initial.held_up).mul
    (t.upper l (t.ready_v hr (by omega)) hr.held) fun P hp Q hq =>
      show 0 ≤ P 1 + Q 1 from add_nonneg hp hq

theorem run (l : Tangent p p.psi) (hr : Run s u a i v) (hik : i ≤ p.k) :
    l.Cong i (l.rep D i v) ((l.rep D 1 u) ^ i) := by
  induction hr with
  | start sp =>
    rw [pow_one]
    exact ((t.ready_u (.start sp)).tight l).reflCong
  | step prev hf sp ih =>
    refine (t.step l prev hf hik sp).trans ?_
    rw [pow_succ', Nat.add_comm _ 1]
    exact ((t.ready_u prev).tight l).reflCong.mul (ih (by omega))

theorem raw (l : Tangent p p.psi) (hr : Run s u a i v)
    (hf : f.Valid s a v) (hik : i + 1 ≤ p.k) :
    l.Cong (i + 1) (l.rep D (i + 1) (f.raw s.ctrl (i + 1))) ((l.rep D 1 u) ^ (i + 1)) := by
  refine (t.fork l hr hf hik).trans ?_
  rw [pow_succ', Nat.add_comm i 1]
  exact ((t.ready_u hr).tight l).reflCong.mul (t.run l hr (by omega))

/-- **Power in the graded quotient** (t:power, final degree). -/
theorem power (l : Tangent p p.psi) {o : Sig n E (ZMod q)} (ho : Pulse s o) :
    Ready p D p.k o ∧ ∃ u a, Gap p V s.b u a ∧ Ready p D 1 u ∧
      l.Cong p.k (l.rep D p.k o) ((l.rep D 1 u) ^ p.k) := by
  refine ⟨t.ready ho.derived le_rfl (by omega), ?_⟩
  rcases ho with ⟨_, ⟨u, a, _, hr, hf⟩, rfl⟩
  refine ⟨u, a, hr.initial, t.ready_u hr, ?_⟩
  have e := Nat.sub_add_cancel p.k_pos
  simpa only [e] using t.raw l hr hf e.le

end Context

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Tangent_Boost
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Frobenius and the boost

The exponent in the power computation is a power of q, so *before*
passing to the quotient we have an exact identity: the power of a
representative plus that of the remainder recovers the genuine
signal. (No Frobenius fixed-point property on general
formal vectors is needed.) We check depth after this rewrite on the
contact set of the tangent, then take the finite maximum.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

open Probes (Depth)

variable {q : ℕ} {p : Params q} {l : Tangent p p.psi} {E : Type} {D : Depth q E}
  {n : ℕ} {V : View Plane E} {s : Setup p V n (ZMod q)}

variable {o u a : Sig n E (ZMod q)}

theorem Deep.pow_k {x : Vec D n} {f : Plane → ℝ} (hx : Deep p x f) :
    Deep p (x ^ p.k) (fun P => p.k * f ((p.k : ℝ)⁻¹ • P)) := by
  obtain ⟨j, hj⟩ := p.k_pow
  intro a
  simp only [hj, Pi.pow_apply, Nat.cast_pow]
  exact ((hx a).pow j).mono fun _ => (mul_left_comm ..).le

private theorem high_unit (l : Tangent p p.psi) (hu : Ready p D 1 u) :
    High p ((l.rem D 1 u) ^ p.k) l.contact := by
  refine (hu.rem_high l).pow_k.high fun _ hp => ?_
  rw [cap_on (contact_strip_unit hp)]
  exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast p.k_pos)

private theorem ec90730_1983_1_48 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec90730_1983_1_37 ec90730_1983_1_12) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec90730_1983_1_12) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec90730_1983_1_12) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec90730_1983_1_37 ec90730_1983_1_12 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

private theorem ec90730_1983_1_88 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec90730_1983_1_14 ec90730_1983_1_82 ec90730_1983_1_14 ec90730_1983_1_82 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40004) ec90730_1983_1_14 ec90730_1983_1_82

private theorem ec90730_1983_1_89 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec90730_1983_1_14 ec90730_1983_1_82 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec90730_1983_1_14 ec90730_1983_1_82) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec90730_1983_1_14 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40004) ec90730_1983_1_14 ec90730_1983_1_82

private theorem ec90730_1983_1_90 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec90730_1983_1_14 ec90730_1983_1_82 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec90730_1983_1_14 ec90730_1983_1_82) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec90730_1983_1_14 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40004) ec90730_1983_1_14 ec90730_1983_1_82

private theorem ec90730_1983_1_120 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec90730_1983_1_14 ec90730_1983_1_82 ec90730_1983_1_4 ec90730_1983_1_28 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40004) ec90730_1983_1_14 ec90730_1983_1_82 ec90730_1983_1_4 ec90730_1983_1_59 ec90730_1983_1_28 ec90730_1983_1_88

private theorem ec90730_1983_1_130 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec90730_1983_1_59 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40004) ec90730_1983_1_14 ec90730_1983_1_82 (Nat.add ec90730_1983_1_31 ec90730_1983_1_36) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec90730_1983_1_59 (nat_lit 0) (ec90730_1983_1_17 ec90730_1983_1_4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec90730_1983_1_87) (ec90730_1983_1_89 ec90730_1983_1_4 ec90730_1983_1_59 ec90730_1983_1_28 ec90730_1983_1_88) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec90730_1983_1_87 ec90730_1983_1_31 ec90730_1983_1_36 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec90730_1983_1_87 ec90730_1983_1_23 Bool.true (nat_lit 9999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec90730_1983_1_87 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec90730_1983_1_16 (nat_lit 0) ec90730_1983_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec90730_1983_1_87) (ec90730_1983_1_90 (nat_lit 1) ec90730_1983_1_16 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec90730_1983_1_120) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec90730_1983_1_87 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) ec90730_1983_1_16) ec90730_1983_1_59 ec90730_1983_1_26 ec90730_1983_1_24 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec90730_1983_1_87 ec90730_1983_1_16 ec90730_1983_1_21 (nat_lit 10000) (ec90730_1983_1_89 (nat_lit 1) ec90730_1983_1_16 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec90730_1983_1_120)) (ec90730_1983_1_90 ec90730_1983_1_4 ec90730_1983_1_59 ec90730_1983_1_28 ec90730_1983_1_88) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec90730_1983_1_59 ec90730_1983_1_16 Bool.false (nat_lit 10000) (nat_lit 0) ec90730_1983_1_48)))

set_option maxRecDepth 4000000 in
private theorem high_lower (l : Tangent p p.psi) (t : Context s D)
    (ha : Held V p.Kdown a) : High p (lift D a) l.contact := by
  refine (t.cell ha).high fun P hp => ?_
  have hz := contact_zone hp
  have h1 := zone_one p.k_pos hz
  refine le_trans ?_ (p.Kdown_lower (zone_pos_q846 p.k_pos hz)
    (le_trans (by linarith [p.g_pos]) hp.1.2.1))
  exact (let cse_0 := @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B_ge q p;
let cse_1 := @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p;
let cse_2 := ec90730_1983_1_30 cse_1;
let cse_3 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_1;
let cse_4 := cse_2 ec90730_1983_1_12;
let cse_5 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true cse_1;
let cse_6 := cse_2 ec90730_1983_1_11;
let cse_7 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_6;
let cse_8 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_4;
let cse_9 := (cse_5 ec90730_1983_1_11 (@Eq.refl Bool Bool.true)).2;
let cse_10 := @WithLp.ofLp (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin ec90730_1983_1_9 → Real) P (@OfNat.ofNat (Fin ec90730_1983_1_9) (nat_lit 0) (@Fin.instOfNat ec90730_1983_1_9 (@Nat.instNeZeroSucc ec90730_1983_1_13) (nat_lit 0)));
let cse_11 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_10;
let cse_12 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true cse_6 cse_10;
let cse_13 := @HMul.hMul Real Real Real (@instHMul Real Real.instMul) cse_6 cse_10;
let cse_14 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_13;
let cse_15 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30768) ec90730_1983_1_20 cse_14 ec90730_1983_1_81;
let cse_16 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30768) ec90730_1983_1_25 cse_7 cse_15;
let cse_17 := cse_12.1 (cse_9.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec90730_1983_1_59 cse_1 ec90730_1983_1_130 cse_0)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec90730_1983_1_16 cse_10 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule h1);
let cse_18 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30768) ec90730_1983_1_27 cse_11 cse_16;
let cse_19 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30768) ec90730_1983_1_32 cse_8 cse_18;
let cse_20 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30768) ec90730_1983_1_33 cse_3 cse_19;
let cse_21 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30768) ec90730_1983_1_34 ec90730_1983_1_63 cse_20;
let cse_22 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30768) ec90730_1983_1_35 ec90730_1983_1_7 cse_21;
let cse_23 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30768) ec90730_1983_1_39 ec90730_1983_1_8 cse_22;
let cse_24 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30768) ec90730_1983_1_40 ec90730_1983_1_5 cse_23;
let cse_25 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30768) ec90730_1983_1_42 ec90730_1983_1_6 cse_24;
let cse_26 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 30768) ec90730_1983_1_43 cse_25;
let cse_27 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 30768) ec90730_1983_1_43 cse_25;
let cse_28 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30768) ec90730_1983_1_43 cse_25;
let cse_29 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 30768) ec90730_1983_1_43 cse_25;
let cse_30 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 30768) ec90730_1983_1_43 cse_25;
let cse_31 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM cse_28;
let cse_32 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev cse_28;
let cse_33 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM cse_28;
let cse_34 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_28;
let cse_35 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE cse_28;
let cse_36 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_28;
let cse_37 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul cse_28;
let cse_38 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_28;
let cse_39 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_28;
let cse_40 := cse_29 ec90730_1983_1_42 ec90730_1983_1_6 cse_24 cse_26;
let cse_41 := cse_29 ec90730_1983_1_40 ec90730_1983_1_5 cse_23 cse_40;
let cse_42 := cse_29 ec90730_1983_1_39 ec90730_1983_1_8 cse_22 cse_41;
let cse_43 := cse_29 ec90730_1983_1_35 ec90730_1983_1_7 cse_21 cse_42;
let cse_44 := cse_29 ec90730_1983_1_34 ec90730_1983_1_63 cse_20 cse_43;
let cse_45 := cse_27 ec90730_1983_1_33 cse_3 cse_19 cse_44;
let cse_46 := cse_29 ec90730_1983_1_33 cse_3 cse_19 cse_44;
let cse_47 := cse_29 ec90730_1983_1_32 cse_8 cse_18 cse_46;
let cse_48 := cse_29 ec90730_1983_1_27 cse_11 cse_16 cse_47;
let cse_49 := cse_29 ec90730_1983_1_25 cse_7 cse_15 cse_48;
let cse_50 := cse_29 ec90730_1983_1_20 cse_14 ec90730_1983_1_81 cse_49;
let cse_51 := cse_29 ec90730_1983_1_10 ec90730_1983_1_38 ec90730_1983_1_41 cse_50;
let cse_52 := cse_30 ec90730_1983_1_10 ec90730_1983_1_38 ec90730_1983_1_41 cse_50;
let cse_53 := cse_29 ec90730_1983_1_2 ec90730_1983_1_22 ec90730_1983_1_29 cse_51;
@Classical.byContradiction (@LE.le Real (@Preorder.toLE Real Real.instPreorder) cse_4 cse_13) fun (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) cse_4 cse_13)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 30768) ec90730_1983_1_43 cse_25 (Nat.add ec90730_1983_1_128 ec90730_1983_1_129) (cse_34 ec90730_1983_1_128 ec90730_1983_1_129 Bool.true Bool.false (cse_34 ec90730_1983_1_117 ec90730_1983_1_125 Bool.true Bool.false (cse_34 ec90730_1983_1_98 ec90730_1983_1_93 Bool.true Bool.true (cse_37 ec90730_1983_1_96 Bool.true (nat_lit 31) (cse_38 cse_14 cse_8 ec90730_1983_1_58 ec90730_1983_1_67 (cse_30 ec90730_1983_1_20 cse_14 ec90730_1983_1_81 cse_49) (cse_27 ec90730_1983_1_32 cse_8 cse_18 cse_46) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true cse_13 cse_4 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe cse_4 cse_13 h) cse_17))) (cse_34 ec90730_1983_1_55 ec90730_1983_1_60 Bool.true Bool.false (cse_37 ec90730_1983_1_51 Bool.true (nat_lit 2549) (cse_38 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec90730_1983_1_16 (nat_lit 0) ec90730_1983_1_47 cse_31 (cse_27 (nat_lit 1) ec90730_1983_1_16 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 30768)) cse_53) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (cse_37 ec90730_1983_1_54 Bool.false (nat_lit 31) (cse_32 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec90730_1983_1_22 (nat_lit 0) ec90730_1983_1_50 cse_31 (cse_27 ec90730_1983_1_2 ec90730_1983_1_22 ec90730_1983_1_29 cse_51) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.true))))) (cse_34 ec90730_1983_1_119 ec90730_1983_1_121 Bool.false Bool.false (cse_34 ec90730_1983_1_92 ec90730_1983_1_105 Bool.false Bool.false (cse_37 ec90730_1983_1_91 Bool.false (nat_lit 2549) (cse_32 ec90730_1983_1_16 ec90730_1983_1_38 ec90730_1983_1_46 ec90730_1983_1_52 (cse_30 (nat_lit 1) ec90730_1983_1_16 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 30768)) cse_53) (cse_27 ec90730_1983_1_10 ec90730_1983_1_38 ec90730_1983_1_41 cse_50) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec90730_1983_1_38 ec90730_1983_1_16 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo))) (cse_37 ec90730_1983_1_103 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq cse_28 cse_8 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) cse_3) ec90730_1983_1_66 ec90730_1983_1_72 (cse_30 ec90730_1983_1_32 cse_8 cse_18 cse_46) (cse_39 cse_3 ec90730_1983_1_68 (nat_lit 4) cse_45) (cse_5 ec90730_1983_1_12 (@Eq.refl Bool Bool.true)).2.2.1))) (cse_34 ec90730_1983_1_102 ec90730_1983_1_110 Bool.false Bool.false (cse_37 ec90730_1983_1_99 Bool.false (nat_lit 31) (cse_32 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) cse_3) cse_7 ec90730_1983_1_73 ec90730_1983_1_61 (cse_36 cse_3 ec90730_1983_1_69 (nat_lit 10) (cse_30 ec90730_1983_1_33 cse_3 cse_19 cse_44)) (cse_27 ec90730_1983_1_25 cse_7 cse_15 cse_48) cse_9.2.1)) (cse_37 ec90730_1983_1_108 Bool.false (nat_lit 191) (cse_32 ec90730_1983_1_7 ec90730_1983_1_63 ec90730_1983_1_75 ec90730_1983_1_71 (cse_30 ec90730_1983_1_35 ec90730_1983_1_7 cse_21 cse_42) (cse_27 ec90730_1983_1_34 ec90730_1983_1_63 cse_20 cse_43) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec90730_1983_1_59 Bool.false (nat_lit 10000) (nat_lit 1) ec90730_1983_1_48)))))) (cse_34 ec90730_1983_1_126 ec90730_1983_1_127 Bool.false Bool.false (cse_34 ec90730_1983_1_118 ec90730_1983_1_124 Bool.false Bool.false (cse_37 ec90730_1983_1_116 Bool.false (nat_lit 191) (cse_32 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec90730_1983_1_18 ec90730_1983_1_5) ec90730_1983_1_7 ec90730_1983_1_111 ec90730_1983_1_74 (cse_33 ec90730_1983_1_18 ec90730_1983_1_5 ec90730_1983_1_78 ec90730_1983_1_80 (cse_36 ec90730_1983_1_8 ec90730_1983_1_76 (nat_lit 4) (cse_30 ec90730_1983_1_39 ec90730_1983_1_8 cse_22 cse_41)) (cse_30 ec90730_1983_1_40 ec90730_1983_1_5 cse_23 cse_40)) (cse_27 ec90730_1983_1_35 ec90730_1983_1_7 cse_21 cse_42) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)))) (cse_34 ec90730_1983_1_101 ec90730_1983_1_113 Bool.false Bool.false (cse_37 ec90730_1983_1_100 Bool.false (nat_lit 767) (cse_32 ec90730_1983_1_38 ec90730_1983_1_8 ec90730_1983_1_53 ec90730_1983_1_77 cse_52 (cse_27 ec90730_1983_1_39 ec90730_1983_1_8 cse_22 cse_41) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true))) (cse_37 ec90730_1983_1_112 Bool.false (nat_lit 191) (cse_32 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec90730_1983_1_6) ec90730_1983_1_5 ec90730_1983_1_85 ec90730_1983_1_79 (cse_36 ec90730_1983_1_6 ec90730_1983_1_84 (nat_lit 4) (cse_30 ec90730_1983_1_42 ec90730_1983_1_6 cse_24 cse_26)) (cse_27 ec90730_1983_1_40 ec90730_1983_1_5 cse_23 cse_40) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 625) (nat_lit 4) (nat_lit 5) (@Eq.refl Bool Bool.true)))))) (cse_34 ec90730_1983_1_122 ec90730_1983_1_123 Bool.false Bool.false (cse_34 ec90730_1983_1_109 ec90730_1983_1_107 Bool.false Bool.false (cse_37 ec90730_1983_1_106 Bool.false (nat_lit 2) (cse_35 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec90730_1983_1_38) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec90730_1983_1_6) ec90730_1983_1_57 ec90730_1983_1_86 (cse_36 ec90730_1983_1_38 ec90730_1983_1_53 (nat_lit 594) cse_52) (cse_39 ec90730_1983_1_6 ec90730_1983_1_83 (nat_lit 256) (cse_27 ec90730_1983_1_42 ec90730_1983_1_6 cse_24 cse_26)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)).1)) (cse_37 ec90730_1983_1_104 Bool.false (nat_lit 191) (cse_35 ec90730_1983_1_63 cse_3 ec90730_1983_1_70 ec90730_1983_1_68 (cse_30 ec90730_1983_1_34 ec90730_1983_1_63 cse_20 cse_43) cse_45 (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec90730_1983_1_59 cse_1 cse_0 ec90730_1983_1_130)))) (cse_34 ec90730_1983_1_95 ec90730_1983_1_115 Bool.false Bool.false (cse_37 ec90730_1983_1_94 Bool.false (nat_lit 31) (cse_35 ec90730_1983_1_22 cse_11 ec90730_1983_1_49 ec90730_1983_1_64 (cse_30 ec90730_1983_1_2 ec90730_1983_1_22 ec90730_1983_1_29 cse_51) (cse_27 ec90730_1983_1_27 cse_11 cse_16 cse_47) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec90730_1983_1_16 cse_10 h1 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (cse_37 ec90730_1983_1_114 Bool.false (nat_lit 31) (cse_32 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_7 cse_11) cse_14 ec90730_1983_1_97 ec90730_1983_1_56 (cse_33 cse_7 cse_11 ec90730_1983_1_62 ec90730_1983_1_65 (cse_30 ec90730_1983_1_25 cse_7 cse_15 cse_48) (cse_30 ec90730_1983_1_27 cse_11 cse_16 cse_47)) (cse_27 ec90730_1983_1_20 cse_14 ec90730_1983_1_81 cse_49) (cse_12.2.2.2.2.2.2.2.2.2.2.1 cse_17))))))) (@Eq.refl Bool Bool.true))

variable [Fact q.Prime]

/-- Frobenius fixes genuine vectors. -/
theorem pow_fix (p : Params q) (D : Depth q E) (u : Sig n E (ZMod q)) :
    (lift D u) ^ p.k = lift D u := by
  obtain ⟨j, hj⟩ := p.k_pow
  rw [← map_pow, hj]
  congr 1
  funext i e
  exact ZMod.pow_card_pow _

private theorem rem_pow :
    (l.rem D 1 u) ^ p.k = lift D u - (l.rep D 1 u) ^ p.k := by
  have hh (x y : Vec D n) : (x - y) ^ p.k = x ^ p.k - y ^ p.k := by
    obtain ⟨j, hj⟩ := p.k_pow
    rw [hj]
    funext i
    simp only [Pi.pow_apply, Pi.sub_apply]
    exact sub_pow_char_pow ..
  rw [rem, hh, pow_fix]

/-- Boost for one tangent, on its contact set. -/
theorem Context.local_boost (t : Context s D) (l : Tangent p p.psi) (ho : Pulse s o) :
    Deep p (lift D (o - s.b)) (l.contact.indicator (goal p)) := by
  obtain ⟨ro, u, a, sp, ru, hc⟩ := t.power l ho
  have h :
      lift D (o - s.b) = (l.rep D p.k o - (l.rep D 1 u) ^ p.k) +
        (l.rem D p.k o - (l.rem D 1 u) ^ p.k - lift D a) := by
    rw [rem_pow, rem, ← sp.add_eq, map_sub, map_add]
    abel
  rw [h]
  apply Deep.add
  · refine (hc.err.sup Deep.bot).mono fun P => ?_
    by_cases hp : P ∈ l.contact
    · rw [Set.indicator_of_mem hp, ask_off (Set.notMem_empty _)]
      exact le_max_of_le_left (goal_bound_q846 hp)
    · rw [Set.indicator_of_notMem hp]
      exact le_max_right _ _
  · have hout : High p (l.rem D p.k o) l.contact :=
      (ro.rem_high l).restrict (contact_zone.trans zone_strip)
    refine ((hout.sub (high_unit l ru)).sub (high_lower l t sp.held_down)).mono fun P => ?_
    by_cases hp : P ∈ l.contact
    · rw [Set.indicator_of_mem hp, cap_on hp]
      exact goal_small hp
    · rw [Set.indicator_of_notMem hp]
      exact cap_nonneg

theorem Context.boost (t : Context s D) (ho : Pulse s o) (j : Fin n) :
    D.Has (D.ι ((o - s.b) j)) p.boostDep := by
  obtain ⟨S, hS⟩ := cover p
  refine Depth.cover_finset (fun l (_ : l ∈ S) => t.local_boost l ho j) fun P h => ?_
  have hp : P ∈ p.boostRegion := by
    by_contra hn
    rw [Params.boostDep, Set.indicator_of_notMem hn] at h
    exact lt_irrefl _ h
  obtain ⟨l, hl, hm⟩ := hS P hp
  refine ⟨l, hl, ?_⟩
  rw [Params.boostDep, Set.indicator_of_mem hp, Set.indicator_of_mem hm]
  simp only [goal, mul_assoc, le_refl]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Tangent_Transfer
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Depth transfer (t:transfer)

We conclude by unpacking the input bounds in units of c and applying
the localization result.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Probes (Depth)

namespace Tangent

variable {q : ℕ} {p : Params q} {E : Type} {V : View Plane E} {D : Depth q E}
  {n : ℕ} {s : Setup p V n (ZMod q)}

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
private theorem cell_depth (hsup : D.Supports V) {U : Cell} {x : Sig n E (ZMod q)}
    (hx : Held V U x) : Deep p (lift D x) U.support :=
  fun j => (hsup (hx j)).mono fun P =>
    mul_le_of_le_one_left (U.support_nonneg P) (by 
                                                     exact (@Classical.byContradiction (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real (@MulOne.toOne Real (@MulOneClass.toMulOne Real (@MulZeroOneClass.toMulOneClass Real (@instMulZeroOneClassOfSemiring Real Real.semiring))))))) fun (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real (@MulOne.toOne Real (@MulOneClass.toMulOne Real (@MulZeroOneClass.toMulOneClass Real (@instMulZeroOneClassOfSemiring Real Real.semiring)))))))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 484))))) (Nat.add (Nat.add (Nat.mul (Nat.succ (nat_lit 59)) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)))))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1))) (nat_lit 0))) (Nat.add (Nat.mul (Nat.succ (nat_lit 59)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)))) (nat_lit 1)))) (Nat.add (Nat.mul (nat_lit 60) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 484) (nat_lit 1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 484)))))) (Nat.add (Nat.mul (Nat.succ (nat_lit 59)) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)))))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1))) (nat_lit 0))) (Nat.add (Nat.mul (Nat.succ (nat_lit 59)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)))) (nat_lit 1)))) (Nat.add (Nat.mul (nat_lit 60) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 484) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1))))) Bool.true Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))
    (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 484)))))) (Nat.mul (Nat.succ (nat_lit 59)) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)))))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1))) (nat_lit 0)) Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 484)))))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 484) (nat_lit 1)))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1))))) Bool.false (nat_lit 59) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)
    (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 484)))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484)
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 484))))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 484)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484)
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 484))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 484))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail
    (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 484))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 484)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real
    (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 484))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60)))))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 484))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 484)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 484))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true
    (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real
    (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k_ge q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))) (Nat.add (Nat.mul (Nat.succ (nat_lit 1)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (nat_lit 1)))) (Nat.add (Nat.mul (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))))) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))))) (Nat.mul (Nat.succ (nat_lit 1)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (nat_lit 1)))) (Nat.add (Nat.mul (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)))) Bool.true Bool.false
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))))) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (nat_lit 1))) Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast
    (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))))))) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real
    (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (Nat.mul (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real
    (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (nat_lit 1)) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real
    (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1)
    (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p)) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k_le q p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast
    (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))) (Nat.add (Nat.mul (Nat.succ (nat_lit 1)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (nat_lit 1)))) (Nat.add (Nat.mul (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real
    (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
    (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))))) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))))) (Nat.mul (Nat.succ (nat_lit 1)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (nat_lit 1)))) (Nat.add
    (Nat.mul (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)))) Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))))) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (nat_lit 1))) Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil
    (nat_lit 12)))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil
    (nat_lit 12))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))))))) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc
    (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (Nat.mul (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12)
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (nat_lit 1)) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1)
    (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k_ge q p))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484)
    (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 484)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)))
    (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 484))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real
    (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 484))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 484) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 484))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 484)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 484)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 484))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real
    (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (Nat.add (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)
    (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)
    (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))))) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)))) Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv
    (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60)))))) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat
    (nat_lit 60) (instOfNatNat (nat_lit 60)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)
    (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)
    (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)
    (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.true)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real
    (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real (@MulOne.toOne Real (@MulOneClass.toMulOne Real (@MulZeroOneClass.toMulOneClass Real (@instMulZeroOneClassOfSemiring Real Real.semiring)))))) h) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)
    (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))
    (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real
    (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60)))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (@HPow.hPow Real Nat Real
    (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))).1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil
    (nat_lit 484)))))) (Nat.mul (Nat.succ (nat_lit 59)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)))) (nat_lit 1)))) (Nat.add (Nat.mul (nat_lit 60) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)))) Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 484)))))) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)))) (nat_lit 1))) Bool.true (nat_lit 59) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 484)))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1))))
    (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 484))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 484))))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 484)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 484) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 484))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (nat_lit 1)
    (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 484))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 484))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 484) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 484)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 484))))))))) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true
    (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 484)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 60) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (Nat.mul (nat_lit 60) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 484))))))
    (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)))) (nat_lit 60) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)
    (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 484))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 484)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1))))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 484)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)))
    (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 484))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 484))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 484))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 484)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real
    (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 484)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))) (@Eq.refl Bool Bool.true)).2.2.1))) (@Eq.refl Bool Bool.true)))

private theorem context (hsup : D.Supports V) (hseed : s.Seeded D) : Context s D := by
  refine ⟨fun hx => cell_depth hsup hx, ?_⟩
  intro i h x hx hi hh
  have hband : Deep p (lift D x) (fun P => p.seedDep i P / p.c) :=
    fun j => (hseed hx hi hh j).mono fun _ => (mul_div_cancel₀ _ p.c_pos.ne').le
  refine ⟨hx.pos, hi, _, (cell_depth hsup hx.held).sup hband, ?_, ?_⟩
  · intro P
    apply le_max_of_le_left
    rw [mul_max_of_nonneg _ _ p.W_pos.le, mul_zero]
    exact max_le (p.Kcom.support_nonneg P) (p.Kcom_lower P)
  · intro P hp
    apply le_max_of_le_right
    rw [Params.seedDep, ite_eq_left ⟨hp.1, hp.2⟩, mul_assoc, mul_div_cancel_left₀ _ p.c_pos.ne']

end Tangent

/-- **Depth transfer** for the filtered pulse in a depth model. -/
theorem depthTransfer_q846_oai : DepthTransfer := by
  intro q hq p E V n s D o ho hsup hseed
  exact (Tangent.context hsup hseed).boost ho

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.depthTransfer_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.depthTransfer_q846_oai
