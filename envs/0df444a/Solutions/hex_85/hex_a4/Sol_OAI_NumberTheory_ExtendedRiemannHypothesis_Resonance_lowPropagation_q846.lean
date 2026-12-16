-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.lowPropagation_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T16:01:12.574574+00:00
-- url     : https://prove2.me/submissions/b86c9e2c-7102-48e0-ab44-f68535a94a1a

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
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.ZMod.Basic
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
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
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
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.EReal.Lemmas
import Definitions.hex_3f.hex_54.Def_OAIQ846ER042
import Theorems.hex_5e.hex_a3.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Params_Bin_Retain_pin_of_near_q846
import Theorems.hex_29.hex_94.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Params_Bin_Wall_sector_q846

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Transfer_SpectralAlgebra
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

variable {A}

lemma Pass.smul (hx : A.Pass i x P) (c : k) : A.Pass i (c • x) P :=
  fun hp => hx (A.spec_smul_subset i c x hp)

end OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra
end
end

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

lemma Has.holds (h : V.Has s x) : V.Holds s x :=
  .actual h

namespace Holds

lemma congr (hx : V.Holds s x) {x' : E → X} (h : ∀ e, x e = x' e) :
    V.Holds s x' :=
  funext h ▸ hx

end Holds

end View
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Comparison_CoreTest
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

lemma eval_const (c : 𝓞 K) : t.eval (fun _ => c) = algebraMap k A (t.red c) :=
  t.φ.commutes (t.red c)

lemma eval_smul (c : 𝓞 K) (x : E → 𝓞 K) :
    t.eval (c • x) = (t.red c) • t.eval x := by
  change t.eval ((fun _ => c) * x) = _
  rw [map_mul, eval_const, Algebra.smul_def]

end CoreTest
end OAI.NumberTheory.ExtendedRiemannHypothesis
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
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Comparison_LowSignal
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Low signals of the finite comparison

* `Low Q E`: one low signal and its data (apart from the centered label tensor).
* `V.withLows lows`: add residue copies (`V` and such extensions are used as
  **centered** labels, as in `p.center`).
* `charge lows`: the nominal price increase.
* `LowOK V n lows M B`: holdings, angular budget per lane ≤ M, size bounds B.

Relative to "Height and angular budgets":

* We ask for polynomial (rather than QP) bounds, but only on the
  quantities needed.
* We use a weighted angular budget (twice destination depth, normalized
  here by the undoubled depth). This also suffices: on the set where
  the unweighted angular integral at e.g. factor 1.5 is charged,
  this weight dominates half the horizontal coordinate.
* We allow holding in the convex-deterministic closure.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Primes MeasureTheory

variable {K : Type} [Field K] [NumberField K]

variable {Q : DigitPrime K} {E ι : Type}

namespace View

variable (V : View Plane E) [Finite ι] (lows : ι → Low Q E)

lemma le_withLows : V ≤ V.withLows lows :=
  le_sup_left

lemma has_withLows (i : ι) :
    (V.withLows lows).Has (lows i).dest (lows i).res :=
  fun _ _ h => h.2 i rfl

end View

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Primes_Scale
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Digit.instDecidableLow _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Digit.instFinite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Digit.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Regular scales

Data and asymptotic parameter in the finite comparison, following Definition a:regular
with some harmless adjustments:

* Use integer powers rather than repeatedly handling floors and real powers. Our `J`
  is large (`≥100000`), fixed. `b` is the *integer* quantity corresponding to `m^ξ` (not
  the variable for log-period in Theorem a:oneinterval). We take `m=b^J`, `X=m^2 b^100`.
  Thus we are tuning the exponents to `δ=25/(J+50)` and `ξ=1/J` rather than `ξ=δ/1000`.
  There is still plenty of slack: e.g. `m^(2+60ξ) / X = b^(-40)`.
* Drop some unused regularity conditions on the bands (such as lower bounds on lengths
  of gaps). Allow the intervals making up bands to touch. Fix the buffer and interval
  count exponents to 100.
* Use a filter for the asymptotics rather than passing everywhere to sequences.

This file also defines `BandExcess` for arbitrary prime weights; for the weights from
an inverse Frobenius, see `Scale.Excess`.
-/

section
noncomputable section

open Filter Real Set

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

namespace Scale

variable {q : ℕ} {P : ScaleParams} (s : Scale q P)

lemma m_ge : 2 ≤ s.m := s.b_ge.trans s.b_le_m

end Scale

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Read_Certificates
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.seg_le _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.seg_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.center_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_id _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_empty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copy_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copy_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.expand_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.has_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.join_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.join_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.map_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.map_id _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_finset_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.separates_map_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_layout _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_map _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View
open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

variable {E D : Type}

namespace Knows
variable {V : View Plane E} {q : ℕ}
  {G : Type} [AddCommGroup G] {x y : E → G} {f g h : Plane → ℝ}

lemma of_holds_single {a : Plane} (hx : V.center.Holds a x) :
    V.Knows q x (fun P => max ⟪a, P⟫ 0) :=
  .of_holds {a} (by simpa using hx) (by
    intro P
    rcases le_total ⟪a, P⟫ 0 with h | h
    · exact Or.inl (max_le h le_rfl)
    · exact Or.inr ⟨a, by simp, max_le le_rfl h⟩)

lemma const_mul {R : Type} [Ring R] [Finite R] {x : E → R}
    (hx : V.Knows q x f) (a : R) : V.Knows q (fun e => a * x e) f :=
  hx.map (AddMonoidHom.mul a)

end Knows
end OAI.NumberTheory.ExtendedRiemannHypothesis.View
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Reflection_Fan_Tree
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.seg_le _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.seg_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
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

theorem q_le : (q : ℝ) ≤ p.B := by
  linarith [p.q_bound, show 0 ≤ (q : ℝ) by positivity]

theorem g_pos : 0 < p.g := inv_pos.mpr (pow_pos p.B_pos _)

end Params
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Geometry_Defs
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

end Params

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Sig
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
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

theorem scramble_apply_eq_sum (x : Sig n E R) (i : Fin n) :
    scramble π x i = ∑ j, permEntry R π i j * x j := by
  funext e
  simp [scramble, permEntry, ite_mul]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_CircuitOps
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

variable [CommRing R]

omit [CommRing R] in
theorem Setup.hctrl_inv (s : Setup p V n R) : V.center.HoldsOn p.S (s.ctrl⁻¹) :=
  s.hctrl.map (·⁻¹)

variable {s : Setup p V n R} {u a v : Sig n E R} {d : ℕ}

theorem Run.initial (hr : Run s u a d v) : Gap p V s.b u a := by
  induction hr with
  | start sp => exact sp
  | step _ _ _ ih => exact ih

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

noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Rules

variable {b : Bool} {x y : ℝ}

-- The shape of the following lemmas is used by a light-weight rule parser.
section

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

section Natural
variable (m n : ℕ)

theorem nat_mul : ((m * n : ℕ):ℝ) = m * n := Nat.cast_mul ..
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
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Geometry_BinGeometry
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.seg_le _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.seg_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Window.trims_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.mem_retained _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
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

variable {p} {P : Plane}

namespace Bin

variable {i : p.Bin}

private theorem inner_x : ⟪p.fan.x, P⟫ = P 0 := by
  simp [fan, PiLp.inner_apply, Fin.sum_univ_two]

private theorem inner_y : ⟪p.fan.y, P⟫ = P 1 := by
  simp [fan, PiLp.inner_apply, Fin.sum_univ_two]

/-- For regular bins, the open sector is exactly the open interval of
slopes in the positive-horizontal half-plane. -/
theorem reg.sector_iff (h : i.reg) :
    P ∈ i.sector ↔ 0 < P 0 ∧ slope P ∈ Ioo i.lo i.hi := by
  obtain ⟨j, rfl⟩ := reg_iff.mp h
  simp only [_root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.Bin.sector, Fan.inside, mem_ofPred_eq, inner_x, inner_y,
    slope, mem_Ioo, lo, hi]
  refine and_congr_right fun h => ?_
  rw [lt_div_iff₀ h, div_lt_iff₀ h]

theorem reg.sector (h : i.reg) (hP : P ∈ i.sector) :
    0 < P 0 ∧ slope P ∈ i.I :=
  (h.sector_iff.mp hP).imp_right fun h => ⟨h.1.le, h.2.le⟩

end Bin

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
end
end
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

theorem S_lower :
    p.B ^ 6000 * (|P 0| + max (-P 1) 0) ≤ p.S.support P := by
  change p.extent * _ ≤ _
  have he : 0 ≤ p.extent := pow_nonneg p.B_pos.le _
  rw [mul_comm, add_mul, abs_eq_max_neg, max_mul_of_nonneg _ _ he, max_mul_of_nonneg _ _ he,
    neg_mul, ← mul_neg, neg_mul, ← mul_neg, show 0 * p.extent = P 1 * 0 by simp]
  simp only [max_def]; split_ifs
  all_goals exact coords P _ _ (Cell.mem_hull (by simp [Ssites]))

theorem S_horizontal :
    p.B ^ 6000 * |P 0| ≤ p.S.support P :=
  le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (le_max_right _ _))
    (pow_nonneg p.B_pos.le _)) (p.S_lower P)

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

/-- At most one of the two gap packets can have small support. -/
theorem gap_unique (h : p.eta ≤ P 0) :
    p.B ^ 4 < p.Kup.support P ∨ p.B ^ 4 < p.Kdown.support P := by
  by_contra! hh
  linarith only [p.Kup_slope h hh.1, p.Kdown_slope h hh.2, p.g_pos]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Geometry_Wall
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Fan walls

For sufficiently positive horizontal coordinate, small support at a wall
forces membership in the open sector, hence walls for all other bins have
large support.
Here we apply the pin estimate to two wall profiles; their arguments need
not separately be away from the origin.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {q : ℕ} (p : Params q) {P : Plane}

variable {p}

namespace Bin

variable {i j : p.Bin} {U V : Cell}

theorem eq_of_sector_cover (hi : P ∈ i.sector) (hj : P ∈ p.fan.cover j) : i = j :=
  p.fan.unique hi hj

theorem eq_of_sector (hi : P ∈ i.sector) (hj : P ∈ j.sector) : i = j :=
  eq_of_sector_cover hi (p.fan.inside_subset_cover j hj)

theorem Wall.unique (hi : i.Wall U) (hj : j.Wall V)
    (hP : p.eta ≤ P 0) (hU : U.support P ≤ p.B ^ 4) (hV : V.support P ≤ p.B ^ 4) :
    i = j :=
  eq_of_sector (hi.sector_q846 hP hU) (hj.sector_q846 hP hV)

theorem Wall.near (h : i.Wall U) (hs : U.support P ≤ p.B ^ 4) :
    P ∈ i.sector ∨ p.W * ‖P‖ ≤ p.B ^ 4 :=
  or_iff_not_imp_left.mpr fun hp => (h P hp).trans hs

/-- Pinning used for propagation through a filtered product. -/
theorem Retain.pin {x y w : p.Bin} {d : ℕ} {X Y : Plane}
    (h : x.Retain y w (d + 1)) (hd : 0 < d)
    (hx : x.Wall U) (hy : y.Wall V)
    (hX : U.support X ≤ p.B ^ 4) (hY : V.support Y ≤ p.B ^ 4)
    (e : X + Y = P) (hP : 0 < P 0) (hB : P 0 ≤ p.B ^ 2)
    (hs : slope P ∈ w.I) :
    |X 0 - P 0 / (d + 1 : ℕ)| ≤ (p.B ^ 8)⁻¹ ∧
      |Y 0 / d - P 0 / (d + 1 : ℕ)| ≤ (p.B ^ 8)⁻¹ :=
  h.pin_of_near_q846 hd (hx.near hX) (hy.near hY) e hP hB hs

end Bin

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Propagate_Band
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instFintypeBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instInhabitedBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The band of normalized horizontal momentum

In the propagation lemma (t:prop), an estimate is sought at each node
when the normalized horizontal momentum (horizontal momentum divided
by assigned degree) lies in the node's band. This is a fixed interval
(the window) progressively trimmed with node height.

This file controls errors when the estimate is propagated across

* a multiplication with pinning as in (t:pin);
* a permutation, using the large wall of the controller.

In each case we want to propagate through a product `x * y`. If output
momentum `P = Px + Py` is in band, the relevant operand momenta are
again in band: their normalized horizontals are sufficiently close to
the output's. Across other gates propagation costs no band loss.
-/

section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open OAI.NumberTheory.Transcendence.Tensor
variable {q : ℕ}

namespace Propagate

namespace Window

variable {p : Params q}

variable (w : Window p) {h h' i : ℕ} {P : Plane}

lemma band_antitone : Antitone (w.band i) :=
  fun _ _ h _ hP => w.trims_antitone h hP

end Window
end Propagate
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Propagate_Engine
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The propagation induction

An interface `Propagator` capturing the three variants of the propagation
induction: tags, knowledge of lower coefficients, convex depth.

In our implementation the full pulse circuit computes a pair (leading, full).
For Peel we do not track the lower coefficients separately; rather we
propagate knowledge bounds directly on the residual “full minus leading term”.

The inductive invariant will be a predicate `Good i x U` for

* a degree `i`;
* a signal `x`, i.e., a scalar label function (e.g. into a ring of pairs);
* a region `U` of the momentum plane.

It asserts success in attaining the target throughout `U`. We aim to
establish it for every lane of every node on the corresponding band.
For knowledge and probe depth, the invariant requires an appropriate
derivation attaining the target *simultaneously* everywhere on `U`,
not merely separate derivations for each momentum.

For Tags, the invariant asks for passing on momenta of the compactification
that are approximated rigidly by `U`, roughly including "points at infinity
of `U`". In the interface itself we only use actual plane geometry.

Fix pulse parameters, a window (of momentum per degree), the view,
and the signal ring. To carry out propagation it suffices to provide
the data below. This is proved in `Propagator.propagate`.
-/

section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate

open OAI.NumberTheory.Transcendence.Tensor

variable {q : ℕ}

variable {p : Params q}

variable {E : Type}

namespace Propagator

variable {w : Window p} {V : View Plane E} {R : Type} [CommRing R]
  (T : Propagator w V R)
variable {i h : ℕ} {U : Set Plane}

lemma add {x y : E → R} (hx : T.Good i x U) (hy : T.Good i y U) :
    T.Good i (x + y) U := by
  simpa only [zero_sub, sub_neg_eq_add] using T.sub hx (T.sub T.zero hy)

lemma sum {ι : Type} (s : Finset ι) (x : ι → E → R)
    (h : ∀ a ∈ s, T.Good i (x a) U) : T.Good i (∑ a ∈ s, x a) U :=
  Finset.sum_induction x (fun y => T.Good i y U) (fun _ _ => T.add) T.zero h

/-- Propagate to a packet in a split if

* on the band, its thin region is disjoint from each other packet's thin region,
* on the intersection of the band with its thin region we have attained
  the target for the whole (the sum).

The packet recovers the target on the part where it didn't have enough
support, by subtracting all the *other* packets (which there have
plenty of support) from the sum.
-/
lemma split {ι : Type} [Fintype ι] {x : ι → E → R}
    (K : ι → Cell) (hc : ∀ a, V.center.HoldsOn (K a) (x a))
    (hik : i ≤ p.k)
    (hd : ∀ P ∈ w.band i h, ∀ a b, P ∈ thin p (K a) → P ∈ thin p (K b) → a = b)
    (a : ι)
    (hx : T.Good i (∑ b, x b) (w.band i h ∩ thin p (K a))) :
    T.Good i (x a) (w.band i h) := by
  classical
  suffices hh : T.Good i (x a) (w.band i h ∩ thin p (K a)) by
    simpa only [← Set.inter_union_distrib_left, Set.union_compl_self, Set.inter_univ]
      using T.union hh (T.wall (h := h) (hc a) hik)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at hx
  rw [← add_sub_cancel_right (x a) (∑ b ∈ Finset.univ.erase a, x b)]
  refine T.sub hx (T.sum _ _ fun b hb => ?_)
  exact T.subset (T.wall (h := h) (hc b) hik) fun P hP =>
    ⟨hP.1, fun hbad => (Finset.mem_erase.mp hb).1 (hd P hP.1 b a hbad hP.2)⟩

/-- Permutation step by sum of products with controller entries. -/
lemma perm {n : ℕ} {x : Sig n E R} {π : E → Equiv.Perm (Fin n)} {K : Cell}
    (hc : V.center.HoldsOn K π) (hw : Wide p K)
    (hi : 0 < i) (hik : i ≤ p.k)
    (hx : ∀ j, T.Good i (x j) (w.band i h)) :
    ∀ j, T.Good i (scramble π x j) (w.band i (h + 1)) := by
  intro j
  rw [scramble_apply_eq_sum]
  refine T.sum _ _ fun l _ => T.bit ?_ hw ?_ (hx l) hi hik
  · exact hc.map (fun π' => if l = π'.symm j then 1 else 0)
  · intro e
    simp only [permEntry]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl

end Propagator
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate

/-!
## Shared propagation induction

The pulse geometry ensures that the operations supplied by a
`Propagator` suffice to attain the targets at the bands of
*all* derived nodes of degree up to `k`, assuming attainment
at the input.

Proved once here for the three variants of (t:prop).
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate
open OAI.NumberTheory.Transcendence.Tensor

variable {q : ℕ} {p : Params q} {E : Type} {V : View Plane E}
  {R : Type} [CommRing R] {w : Window p}

/-- For a product split, the operand bands suffice at the retained packet.
The small wall bounds force both factors to receive the correct
horizontal fractions. -/
private lemma retained_step (W : Walls p)
    {i j l : p.Bin} {d h : ℕ}
    (hr : i.Retain j l (d + 1)) (hd : 0 < d) (hdk : d + 1 ≤ p.k)
    (X Y : Plane) (hp : X + Y ∈ w.band (d + 1) (h + 1) ∩ thin p (W.poly l))
    (hX : X ∈ thin p (W.poly i)) (hY : Y ∈ thin p (W.poly j)) :
    X ∈ w.band 1 h ∧ Y ∈ w.band d h := by
  -- Output momentum is in the open sector for l, a regular bin.
  obtain ⟨hpos, hs⟩ := hr.regW.sector
    ((W.wall l).sector_q846 (w.eta_le (Nat.succ_pos _) hp.1) hp.2)
  have hB : (X + Y) 0 ≤ p.B ^ 2 := by
    rw [sq]
    exact ((div_le_iff₀ (by positivity)).mp (w.div_le hp.1)).trans
      (mul_le_mul p.q_le ((Nat.cast_le.mpr hdk).trans p.k_le) (by positivity) p.B_pos.le)
  obtain ⟨hx, hy⟩ := hr.pin hd (W.wall i) (W.wall j) hX hY rfl hpos hB hs
  exact ⟨w.backstep hp.1 (by simpa using hx), w.backstep hp.1 hy⟩

namespace Propagator

variable (T : Propagator w V R) {n : ℕ} {s : Setup p V n R}
  {d h : ℕ}

private lemma gap {x u a : Sig n E R}
    (sp : Gap p V x u a) (hd : 0 < d) (hdk : d ≤ p.k) (r : Fin n)
    (hx : T.Good d (x r) (w.band d h)) :
    T.Good d (u r) (w.band d h) := by
  refine T.split (x := fun b => cond b (u r) (a r))
    (fun b => cond b p.Kup p.Kdown) ?_ hdk ?_ true ?_
  · rintro (_|_)
    · exact sp.held_down r
    · exact sp.held_up r
  · intro P hp
    have hne (hu : P ∈ thin p p.Kup) (hdn : P ∈ thin p p.Kdown) : False :=
      (p.gap_unique (w.eta_le hd hp)).elim (fun h => h.not_ge hu) (fun h => h.not_ge hdn)
    rintro (_|_) (_|_) hi hj
    exacts [rfl, (hne hj hi).elim, (hne hi hj).elim, rfl]
  · rw [Fintype.sum_bool]
    rw [← sp.add_eq] at hx
    exact T.subset hx Set.inter_subset_left

private lemma fan {z : p.Bin → Sig n E R} (W : Walls p)
    (held : ∀ i, Held V (p.Kcom ⊔ W.poly i) (z i))
    (hd : 0 < d) (hdk : d ≤ p.k) (i : p.Bin) (r : Fin n)
    (hx : T.Good d ((∑ j, z j) r) (w.band d h ∩ thin p (W.poly i))) :
    T.Good d (z i r) (w.band d h) := by
  rw [Finset.sum_apply] at hx
  exact T.split W.poly (fun j => (held j).mono le_sup_right r) hdk
    (fun _ hp i j => (W.wall i).unique (W.wall j) (w.eta_le hd hp)) i hx

/-- If we meet the target for the input, we meet it at all derived signals,
on their respective bands, up to degree `k`. -/
theorem propagate {x : Sig n E R} (hx : Derived s d h x) (hdk : d ≤ p.k)
    (hY : ∀ r, T.Good 1 (s.Y r) (w.band 1 0)) :
    ∀ r, T.Good d (x r) (w.band d h) := by
  induction hx with
  | input => exact hY
  | mono _ le ih => exact fun r => T.subset (ih hdk r) (w.band_antitone le)
  | zero => exact fun _ => T.zero
  | sub _ _ ix iy => exact fun r => T.sub (ix hdk r) (iy hdk r)
  | perm dx hπ ih => exact T.perm hπ p.S_horizontal dx.pos hdk (ih hdk)
  | gap dx sp ih => exact fun r => T.gap sp dx.pos hdk r (ih hdk r)
  | fan dz held i ih =>
    intro r
    apply T.fan s.walls held dz.pos hdk
    exact T.subset (ih hdk r) Set.inter_subset_left
  | filtered _ dy hx hy sum held retain ix iy =>
    intro r
    -- Needn't attain the unsplit product on the whole band;
    -- only inside the thin region of this retained packet.
    apply T.fan s.walls held (Nat.succ_pos _) hdk
    rw [sum, Pi.mul_apply]
    exact T.mul (hx.mono le_sup_right r) (hy.mono le_sup_right r)
      (ix p.k_pos r) (iy (Nat.le_of_succ_le hdk) r) dy.pos hdk
      (retained_step s.walls retain dy.pos hdk)

end Propagator
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate

/-!
## Target-depth indicators

A convenient way to request a depth bound `f` on `U` is by the target
`U.indicator f`: outside `U` this only asks for depth zero.

Both Peel and Probe use depth rules formulated to allow targets of
such crude form. We collect a few estimates used for both.
-/
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Propagate_LowBand
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Digit.instDecidableLow _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Digit.instFinite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Digit.instFintype _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instFintypeBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instInhabitedBin _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Band.carrier_single _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.mem_retained _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.TagTest.project_l _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.TagTest.project_toCoreTest
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The low-digit window

Across powers up to degree k=m we will stay near horizontal
momentum 1/k per degree. The regularity assumptions on the scale
data ensure the low input gets a tag throughout the window.
-/

section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate

open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

variable {q : ℕ}

variable (p : Params q) {f : ℝ}

private theorem ec75964_1196_1_3 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B_ge q p

private theorem ec75964_1196_1_54 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec75964_1196_1_36 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec75964_1196_1_36 q p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec75964_1196_1_36 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec75964_1196_1_36 q p))) (And (@LT.lt Real Real.instLT (ec75964_1196_1_36 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec75964_1196_1_36 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec75964_1196_1_36 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec75964_1196_1_36 q p))) (@LE.le Real Real.instLE (ec75964_1196_1_36 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec75964_1196_1_36 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec75964_1196_1_36 q p)

private theorem ec75964_1196_1_57 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec75964_1196_1_36 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec75964_1196_1_36 q p))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec75964_1196_1_54 q p).1

private theorem ec75964_1196_1_90 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)).1

private theorem ec75964_1196_1_97 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec75964_1196_1_12 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec75964_1196_1_12 q p) ec75964_1196_1_28)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec75964_1196_1_12 q p) ec75964_1196_1_28)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec75964_1196_1_28 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec75964_1196_1_12 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec75964_1196_1_12 q p) → @LE.le Real Real.instLE (ec75964_1196_1_12 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec75964_1196_1_12 q p) ec75964_1196_1_28) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec75964_1196_1_12 q p) ec75964_1196_1_28 (@Eq.refl Bool Bool.true)).2

private theorem ec75964_1196_1_103 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec75964_1196_1_65 q p)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec75964_1196_1_65 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec75964_1196_1_65 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) y) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.true Bool.false Bool.false (nat_lit 0) (nat_lit 1) (ec75964_1196_1_65 q p)

private theorem ec75964_1196_1_134 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec75964_1196_1_123 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec75964_1196_1_123 q p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec75964_1196_1_123 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec75964_1196_1_123 q p))) (And (@LT.lt Real Real.instLT (ec75964_1196_1_123 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec75964_1196_1_123 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec75964_1196_1_123 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec75964_1196_1_123 q p))) (@LE.le Real Real.instLE (ec75964_1196_1_123 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec75964_1196_1_123 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec75964_1196_1_123 q p)

private theorem ec75964_1196_1_161 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec75964_1196_1_115 ec75964_1196_1_28) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec75964_1196_1_28) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec75964_1196_1_28) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec75964_1196_1_115 ec75964_1196_1_28 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

private theorem ec75964_1196_1_164 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec75964_1196_1_115 (ec75964_1196_1_36 q p)) (ec75964_1196_1_36 q p) Bool.false (nat_lit 10) (nat_lit 1) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec75964_1196_1_115 (ec75964_1196_1_36 q p) Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

private theorem ec75964_1196_1_172 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec75964_1196_1_126) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec75964_1196_1_41)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec75964_1196_1_126 ec75964_1196_1_41 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo

private theorem ec75964_1196_1_189 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec75964_1196_1_171 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) f → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec75964_1196_1_171 q p) f)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec75964_1196_1_171 q p) → @LT.lt Real Real.instLT f (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec75964_1196_1_171 q p) f) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec75964_1196_1_171 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) f → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec75964_1196_1_171 q p) f) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec75964_1196_1_171 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT f (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec75964_1196_1_171 q p) f)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec75964_1196_1_171 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) f → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec75964_1196_1_171 q p) f)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec75964_1196_1_171 q p) → @LE.le Real Real.instLE f (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec75964_1196_1_171 q p) f) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec75964_1196_1_171 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) f → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec75964_1196_1_171 q p) f) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec75964_1196_1_171 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE f (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec75964_1196_1_171 q p) f)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec75964_1196_1_171 q p) → @LE.le Real Real.instLE (ec75964_1196_1_171 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec75964_1196_1_171 q p) f) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) f → @LE.le Real Real.instLE f (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec75964_1196_1_171 q p) f) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec75964_1196_1_171 q p) f) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec75964_1196_1_171 q p) f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec75964_1196_1_171 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true f))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec75964_1196_1_171 q p) f) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec75964_1196_1_171 q p) f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec75964_1196_1_171 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true f))))))))))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec75964_1196_1_171 q p) f

private theorem ec75964_1196_1_217 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec75964_1196_1_26 ec75964_1196_1_187 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec75964_1196_1_26 ec75964_1196_1_187) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec75964_1196_1_26 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec75964_1196_1_26 ec75964_1196_1_187

private theorem ec75964_1196_1_219 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec75964_1196_1_26 ec75964_1196_1_187 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec75964_1196_1_26 ec75964_1196_1_187) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec75964_1196_1_26 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec75964_1196_1_26 ec75964_1196_1_187

private theorem ec75964_1196_1_220 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec75964_1196_1_26 ec75964_1196_1_187 ec75964_1196_1_26 ec75964_1196_1_187 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec75964_1196_1_26 ec75964_1196_1_187

private theorem ec75964_1196_1_231 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (ec75964_1196_1_129 q p) (ec75964_1196_1_137 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec75964_1196_1_129 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec75964_1196_1_137 q p))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sub_rule (ec75964_1196_1_129 q p) (ec75964_1196_1_137 q p)

private theorem ec75964_1196_1_246 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec75964_1196_1_31 (ec75964_1196_1_237 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec75964_1196_1_31 (ec75964_1196_1_237 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec75964_1196_1_31 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 44) ec75964_1196_1_31 (ec75964_1196_1_237 q p)

private theorem ec75964_1196_1_247 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec75964_1196_1_132 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec75964_1196_1_65 q p))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec75964_1196_1_132 q p) (ec75964_1196_1_65 q p) Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec75964_1196_1_41 (ec75964_1196_1_65 q p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one)

private theorem ec75964_1196_1_249 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec75964_1196_1_31 (ec75964_1196_1_237 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec75964_1196_1_31 (ec75964_1196_1_237 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec75964_1196_1_31 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 44) ec75964_1196_1_31 (ec75964_1196_1_237 q p)

private theorem ec75964_1196_1_250 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec75964_1196_1_31 (ec75964_1196_1_237 q p) ec75964_1196_1_31 (ec75964_1196_1_237 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 44) ec75964_1196_1_31 (ec75964_1196_1_237 q p)

private theorem ec75964_1196_1_254 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec75964_1196_1_29 ec75964_1196_1_245 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec75964_1196_1_29 ec75964_1196_1_245) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec75964_1196_1_29 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40004) ec75964_1196_1_29 ec75964_1196_1_245

private theorem ec75964_1196_1_256 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec75964_1196_1_29 ec75964_1196_1_245 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec75964_1196_1_29 ec75964_1196_1_245) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec75964_1196_1_29 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40004) ec75964_1196_1_29 ec75964_1196_1_245

private theorem ec75964_1196_1_257 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec75964_1196_1_29 ec75964_1196_1_245 ec75964_1196_1_29 ec75964_1196_1_245 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40004) ec75964_1196_1_29 ec75964_1196_1_245

private theorem ec75964_1196_1_316 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec75964_1196_1_26 ec75964_1196_1_187 ec75964_1196_1_7 ec75964_1196_1_78 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec75964_1196_1_26 ec75964_1196_1_187 ec75964_1196_1_7 ec75964_1196_1_112 ec75964_1196_1_78 ec75964_1196_1_220

private theorem ec75964_1196_1_329 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec75964_1196_1_77 (ec75964_1196_1_325 q p f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40) ec75964_1196_1_77 (ec75964_1196_1_325 q p f)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec75964_1196_1_77 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40) ec75964_1196_1_77 (ec75964_1196_1_325 q p f)

private theorem ec75964_1196_1_331 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec75964_1196_1_77 (ec75964_1196_1_325 q p f) ec75964_1196_1_77 (ec75964_1196_1_325 q p f) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40) ec75964_1196_1_77 (ec75964_1196_1_325 q p f)

private theorem ec75964_1196_1_332 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec75964_1196_1_77 (ec75964_1196_1_325 q p f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec75964_1196_1_77 (ec75964_1196_1_325 q p f) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40) ec75964_1196_1_77 (ec75964_1196_1_325 q p f)

private theorem ec75964_1196_1_334 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec75964_1196_1_77 (ec75964_1196_1_325 q p f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40) ec75964_1196_1_77 (ec75964_1196_1_325 q p f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec75964_1196_1_77 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40) ec75964_1196_1_77 (ec75964_1196_1_325 q p f)

private theorem ec75964_1196_1_335 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec75964_1196_1_31 (ec75964_1196_1_237 q p) ec75964_1196_1_13 (ec75964_1196_1_73 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 44) ec75964_1196_1_31 (ec75964_1196_1_237 q p) ec75964_1196_1_13 (ec75964_1196_1_171 q p) (ec75964_1196_1_73 q p) (ec75964_1196_1_250 q p)

private theorem ec75964_1196_1_336 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec75964_1196_1_74 (ec75964_1196_1_323 q p f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec75964_1196_1_74 (ec75964_1196_1_323 q p f)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec75964_1196_1_74 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 24) ec75964_1196_1_74 (ec75964_1196_1_323 q p f)

private theorem ec75964_1196_1_337 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec75964_1196_1_74 (ec75964_1196_1_323 q p f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec75964_1196_1_74 (ec75964_1196_1_323 q p f) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 24) ec75964_1196_1_74 (ec75964_1196_1_323 q p f)

private theorem ec75964_1196_1_338 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec75964_1196_1_74 (ec75964_1196_1_323 q p f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec75964_1196_1_74 (ec75964_1196_1_323 q p f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec75964_1196_1_74 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 24) ec75964_1196_1_74 (ec75964_1196_1_323 q p f)

private theorem ec75964_1196_1_339 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec75964_1196_1_74 (ec75964_1196_1_323 q p f) ec75964_1196_1_74 (ec75964_1196_1_323 q p f) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 24) ec75964_1196_1_74 (ec75964_1196_1_323 q p f)

private theorem ec75964_1196_1_340 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_333 q p f) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_333 q p f) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_333 q p f) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec75964_1196_1_333 q p f)

private theorem ec75964_1196_1_341 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1196_1_333 q p f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1196_1_333 q p f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec75964_1196_1_333 q p f)

private theorem ec75964_1196_1_342 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_330 q p f) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_330 q p f) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_330 q p f) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec75964_1196_1_330 q p f)

private theorem ec75964_1196_1_343 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1196_1_330 q p f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1196_1_330 q p f) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_330 q p f) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec75964_1196_1_330 q p f)

private theorem ec75964_1196_1_344 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1196_1_333 q p f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1196_1_333 q p f) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_333 q p f) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec75964_1196_1_333 q p f)

private theorem ec75964_1196_1_345 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1196_1_330 q p f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1196_1_330 q p f) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_330 q p f) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec75964_1196_1_330 q p f)

private theorem ec75964_1196_1_346 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_333 q p f) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_333 q p f) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec75964_1196_1_333 q p f)

private theorem ec75964_1196_1_349 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec75964_1196_1_29 ec75964_1196_1_245 ec75964_1196_1_10 ec75964_1196_1_76 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40004) ec75964_1196_1_29 ec75964_1196_1_245 ec75964_1196_1_10 ec75964_1196_1_195 ec75964_1196_1_76 ec75964_1196_1_257

private theorem ec75964_1196_1_369 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14992) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14992) ec75964_1196_1_139 (ec75964_1196_1_366 q p f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14992) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14992) ec75964_1196_1_139 (ec75964_1196_1_366 q p f) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 14992) ec75964_1196_1_139 (ec75964_1196_1_366 q p f)

private theorem ec75964_1196_1_370 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14992) ec75964_1196_1_139 (ec75964_1196_1_366 q p f) ec75964_1196_1_139 (ec75964_1196_1_366 q p f) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 14992) ec75964_1196_1_139 (ec75964_1196_1_366 q p f)

private theorem ec75964_1196_1_371 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14992) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14992) ec75964_1196_1_139 (ec75964_1196_1_366 q p f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14992) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14992) ec75964_1196_1_139 (ec75964_1196_1_366 q p f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec75964_1196_1_139 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 14992) ec75964_1196_1_139 (ec75964_1196_1_366 q p f)

private theorem ec75964_1196_1_372 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14992) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14992) ec75964_1196_1_139 (ec75964_1196_1_366 q p f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14992) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14992) ec75964_1196_1_139 (ec75964_1196_1_366 q p f)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec75964_1196_1_139 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 14992) ec75964_1196_1_139 (ec75964_1196_1_366 q p f)

private theorem ec75964_1196_1_373 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1196_1_368 q p f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1196_1_368 q p f) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_368 q p f) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec75964_1196_1_368 q p f)

private theorem ec75964_1196_1_374 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1196_1_368 q p f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1196_1_368 q p f) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_368 q p f) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec75964_1196_1_368 q p f)

private theorem ec75964_1196_1_375 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1196_1_368 q p f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1196_1_368 q p f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1196_1_368 q p f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec75964_1196_1_368 q p f)

private theorem ec75964_1196_1_376 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1196_1_368 q p f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1196_1_368 q p f) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_368 q p f) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec75964_1196_1_368 q p f)

private theorem ec75964_1196_1_377 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1196_1_368 q p f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1196_1_368 q p f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec75964_1196_1_368 q p f)

private theorem ec75964_1196_1_378 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_368 q p f) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_368 q p f) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec75964_1196_1_368 q p f)

private theorem ec75964_1196_1_379 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1196_1_368 q p f) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1196_1_368 q p f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec75964_1196_1_368 q p f)

private theorem ec75964_1196_1_380 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_368 q p f) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_368 q p f) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_368 q p f) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec75964_1196_1_368 q p f)

private theorem ec75964_1196_1_384 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30640) ec75964_1196_1_147 (ec75964_1196_1_381 q p) ec75964_1196_1_147 (ec75964_1196_1_381 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 30640) ec75964_1196_1_147 (ec75964_1196_1_381 q p)

private theorem ec75964_1196_1_385 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30640) ec75964_1196_1_147 (ec75964_1196_1_381 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30640) ec75964_1196_1_147 (ec75964_1196_1_381 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 30640) ec75964_1196_1_147 (ec75964_1196_1_381 q p)

private theorem ec75964_1196_1_386 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30640) ec75964_1196_1_147 (ec75964_1196_1_381 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30640) ec75964_1196_1_147 (ec75964_1196_1_381 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec75964_1196_1_147 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 30640) ec75964_1196_1_147 (ec75964_1196_1_381 q p)

private theorem ec75964_1196_1_387 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30640) ec75964_1196_1_147 (ec75964_1196_1_381 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30640) ec75964_1196_1_147 (ec75964_1196_1_381 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec75964_1196_1_147 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 30640) ec75964_1196_1_147 (ec75964_1196_1_381 q p)

private theorem ec75964_1196_1_388 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_383 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_383 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec75964_1196_1_383 q p)

private theorem ec75964_1196_1_389 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1196_1_383 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1196_1_383 q p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_383 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec75964_1196_1_383 q p)

private theorem ec75964_1196_1_390 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1196_1_383 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1196_1_383 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec75964_1196_1_383 q p)

private theorem ec75964_1196_1_391 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1196_1_383 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1196_1_383 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec75964_1196_1_383 q p)

private theorem ec75964_1196_1_392 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_383 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_383 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_383 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec75964_1196_1_383 q p)

private theorem ec75964_1196_1_393 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1196_1_383 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1196_1_383 q p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_383 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec75964_1196_1_383 q p)

private theorem ec75964_1196_1_395 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec75964_1196_1_74 (ec75964_1196_1_323 q p f) ec75964_1196_1_60 (ec75964_1196_1_311 q p f) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ ec75964_1196_1_337 q p f ec75964_1196_1_60 (ec75964_1196_1_137 q p) (ec75964_1196_1_311 q p f) (ec75964_1196_1_339 q p f)

private theorem ec75964_1196_1_396 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec75964_1196_1_74 (ec75964_1196_1_323 q p f)) (ec75964_1196_1_137 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec75964_1196_1_74 ec75964_1196_1_60) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ ec75964_1196_1_336 q p f ec75964_1196_1_60 (ec75964_1196_1_137 q p) (ec75964_1196_1_311 q p f) (ec75964_1196_1_339 q p f)

private theorem ec75964_1196_1_397 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec75964_1196_1_77 (ec75964_1196_1_325 q p f) ec75964_1196_1_71 (ec75964_1196_1_312 q p f) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ ec75964_1196_1_332 q p f ec75964_1196_1_71 (ec75964_1196_1_137 q p) (ec75964_1196_1_312 q p f) (ec75964_1196_1_331 q p f)

private theorem ec75964_1196_1_400 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec75964_1196_1_74 (ec75964_1196_1_323 q p f) ec75964_1196_1_46 (ec75964_1196_1_282 q p f) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ ec75964_1196_1_337 q p f ec75964_1196_1_46 (ec75964_1196_1_132 q p) (ec75964_1196_1_282 q p f) (ec75964_1196_1_395 q p f)

private theorem ec75964_1196_1_401 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec75964_1196_1_77 (ec75964_1196_1_325 q p f) ec75964_1196_1_47 (ec75964_1196_1_278 q p f) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ ec75964_1196_1_332 q p f ec75964_1196_1_47 (ec75964_1196_1_132 q p) (ec75964_1196_1_278 q p f) (ec75964_1196_1_397 q p f)

private theorem ec75964_1196_1_402 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14992) ec75964_1196_1_139 (ec75964_1196_1_366 q p f) ec75964_1196_1_127 (ec75964_1196_1_359 q p f) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ ec75964_1196_1_369 q p f ec75964_1196_1_127 (ec75964_1196_1_218 q p f) (ec75964_1196_1_359 q p f) (ec75964_1196_1_370 q p f)

private theorem ec75964_1196_1_403 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec75964_1196_1_77 (ec75964_1196_1_325 q p f) ec75964_1196_1_30 (ec75964_1196_1_269 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ ec75964_1196_1_332 q p f ec75964_1196_1_30 f (ec75964_1196_1_269 q p) (ec75964_1196_1_401 q p f)

private theorem ec75964_1196_1_404 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec75964_1196_1_74 (ec75964_1196_1_323 q p f) ec75964_1196_1_24 (ec75964_1196_1_270 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ ec75964_1196_1_337 q p f ec75964_1196_1_24 f (ec75964_1196_1_270 q p) (ec75964_1196_1_400 q p f)

private theorem ec75964_1196_1_405 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30640) ec75964_1196_1_147 (ec75964_1196_1_381 q p) ec75964_1196_1_141 (ec75964_1196_1_362 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1196_1_385 q p ec75964_1196_1_141 ec75964_1196_1_203 (ec75964_1196_1_362 q p) (ec75964_1196_1_384 q p)

private theorem ec75964_1196_1_406 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec75964_1196_1_36 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec75964_1196_1_112 (ec75964_1196_1_36 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec75964_1196_1_26 ec75964_1196_1_187 (Nat.add ec75964_1196_1_87 ec75964_1196_1_116) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec75964_1196_1_112 (nat_lit 0) (ec75964_1196_1_38 ec75964_1196_1_7) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec75964_1196_1_216) (ec75964_1196_1_217 ec75964_1196_1_7 ec75964_1196_1_112 ec75964_1196_1_78 ec75964_1196_1_220) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec75964_1196_1_216 ec75964_1196_1_87 ec75964_1196_1_116 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec75964_1196_1_216 ec75964_1196_1_69 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec75964_1196_1_216 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec75964_1196_1_41 (nat_lit 0) ec75964_1196_1_48 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec75964_1196_1_216) (ec75964_1196_1_219 (nat_lit 1) ec75964_1196_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec75964_1196_1_316) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec75964_1196_1_216 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec75964_1196_1_41) ec75964_1196_1_112 ec75964_1196_1_58 ec75964_1196_1_70 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec75964_1196_1_216 ec75964_1196_1_41 ec75964_1196_1_45 (nat_lit 2) (ec75964_1196_1_217 (nat_lit 1) ec75964_1196_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec75964_1196_1_316)) (ec75964_1196_1_219 ec75964_1196_1_7 ec75964_1196_1_112 ec75964_1196_1_78 ec75964_1196_1_220) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec75964_1196_1_112 ec75964_1196_1_41 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (ec75964_1196_1_6 q p) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k_ge q p))

private theorem ec75964_1196_1_407 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec75964_1196_1_77 (ec75964_1196_1_325 q p f) ec75964_1196_1_1 (ec75964_1196_1_98 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ ec75964_1196_1_332 q p f ec75964_1196_1_1 (ec75964_1196_1_244 q p) (ec75964_1196_1_98 q p) (ec75964_1196_1_403 q p f)

private theorem ec75964_1196_1_408 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec75964_1196_1_74 (ec75964_1196_1_323 q p f) ec75964_1196_1_4 (ec75964_1196_1_99 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ ec75964_1196_1_337 q p f ec75964_1196_1_4 (ec75964_1196_1_244 q p) (ec75964_1196_1_99 q p) (ec75964_1196_1_404 q p f)

private theorem ec75964_1196_1_409 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec75964_1196_1_36 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec75964_1196_1_54 q p).2.1 (ec75964_1196_1_406 q p)

private theorem ec75964_1196_1_410 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40) ec75964_1196_1_77 (ec75964_1196_1_325 q p f)) (ec75964_1196_1_65 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec75964_1196_1_77 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ ec75964_1196_1_329 q p f (nat_lit 1) (ec75964_1196_1_65 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40)) (ec75964_1196_1_407 q p f)

private theorem ec75964_1196_1_411 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14992) ec75964_1196_1_139 (ec75964_1196_1_366 q p f) ec75964_1196_1_118 (ec75964_1196_1_356 q p f) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ ec75964_1196_1_369 q p f ec75964_1196_1_118 ec75964_1196_1_19 (ec75964_1196_1_356 q p f) (ec75964_1196_1_402 q p f)

private theorem ec75964_1196_1_412 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec75964_1196_1_195 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40004) ec75964_1196_1_29 ec75964_1196_1_245 (Nat.add ec75964_1196_1_89 ec75964_1196_1_117) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec75964_1196_1_195 (nat_lit 0) (ec75964_1196_1_33 ec75964_1196_1_10) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec75964_1196_1_258) (ec75964_1196_1_256 ec75964_1196_1_10 ec75964_1196_1_195 ec75964_1196_1_76 ec75964_1196_1_257) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec75964_1196_1_258 ec75964_1196_1_89 ec75964_1196_1_117 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec75964_1196_1_258 ec75964_1196_1_72 Bool.true (nat_lit 9999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec75964_1196_1_258 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec75964_1196_1_41 (nat_lit 0) ec75964_1196_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec75964_1196_1_258) (ec75964_1196_1_254 (nat_lit 1) ec75964_1196_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec75964_1196_1_349) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec75964_1196_1_258 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) ec75964_1196_1_41) ec75964_1196_1_195 ec75964_1196_1_66 ec75964_1196_1_68 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec75964_1196_1_258 ec75964_1196_1_41 ec75964_1196_1_49 (nat_lit 10000) (ec75964_1196_1_256 (nat_lit 1) ec75964_1196_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec75964_1196_1_349)) (ec75964_1196_1_254 ec75964_1196_1_10 ec75964_1196_1_195 ec75964_1196_1_76 ec75964_1196_1_257) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec75964_1196_1_195 ec75964_1196_1_41 Bool.false (nat_lit 10000) (nat_lit 0) ec75964_1196_1_161)))

private theorem ec75964_1196_1_413 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30640) ec75964_1196_1_147 (ec75964_1196_1_381 q p) ec75964_1196_1_125 (ec75964_1196_1_361 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1196_1_385 q p ec75964_1196_1_125 ec75964_1196_1_19 (ec75964_1196_1_361 q p) (ec75964_1196_1_405 q p)

private theorem ec75964_1196_1_414 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14992) ec75964_1196_1_139 (ec75964_1196_1_366 q p f) ec75964_1196_1_111 (ec75964_1196_1_350 q p f) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ ec75964_1196_1_369 q p f ec75964_1196_1_111 ec75964_1196_1_22 (ec75964_1196_1_350 q p f) (ec75964_1196_1_411 q p f)

private theorem ec75964_1196_1_415 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30640) ec75964_1196_1_147 (ec75964_1196_1_381 q p) ec75964_1196_1_122 (ec75964_1196_1_357 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1196_1_385 q p ec75964_1196_1_122 ec75964_1196_1_22 (ec75964_1196_1_357 q p) (ec75964_1196_1_413 q p)

private theorem ec75964_1196_1_416 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14992) ec75964_1196_1_139 (ec75964_1196_1_366 q p f) ec75964_1196_1_106 (ec75964_1196_1_327 q p f) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ ec75964_1196_1_369 q p f ec75964_1196_1_106 (ec75964_1196_1_81 q p) (ec75964_1196_1_327 q p f) (ec75964_1196_1_414 q p f)

private theorem ec75964_1196_1_417 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30640) ec75964_1196_1_147 (ec75964_1196_1_381 q p)) (ec75964_1196_1_23 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec75964_1196_1_147 ec75964_1196_1_110) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1196_1_386 q p ec75964_1196_1_110 (ec75964_1196_1_23 q p) (ec75964_1196_1_354 q p) (ec75964_1196_1_415 q p)

private theorem ec75964_1196_1_418 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30640) ec75964_1196_1_147 (ec75964_1196_1_381 q p) ec75964_1196_1_110 (ec75964_1196_1_354 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1196_1_385 q p ec75964_1196_1_110 (ec75964_1196_1_23 q p) (ec75964_1196_1_354 q p) (ec75964_1196_1_415 q p)

private theorem ec75964_1196_1_419 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14992) ec75964_1196_1_139 (ec75964_1196_1_366 q p f) ec75964_1196_1_91 (ec75964_1196_1_321 q p f) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ ec75964_1196_1_369 q p f ec75964_1196_1_91 ec75964_1196_1_20 (ec75964_1196_1_321 q p f) (ec75964_1196_1_416 q p f)

private theorem ec75964_1196_1_420 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30640) ec75964_1196_1_147 (ec75964_1196_1_381 q p) ec75964_1196_1_105 (ec75964_1196_1_328 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1196_1_385 q p ec75964_1196_1_105 (ec75964_1196_1_81 q p) (ec75964_1196_1_328 q p) (ec75964_1196_1_418 q p)

private theorem ec75964_1196_1_421 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14992) ec75964_1196_1_139 (ec75964_1196_1_366 q p f) ec75964_1196_1_79 (ec75964_1196_1_313 q p f) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ ec75964_1196_1_369 q p f ec75964_1196_1_79 (ec75964_1196_1_56 q p) (ec75964_1196_1_313 q p f) (ec75964_1196_1_419 q p f)

private theorem ec75964_1196_1_422 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14992) ec75964_1196_1_139 (ec75964_1196_1_366 q p f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec75964_1196_1_126) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec75964_1196_1_139 ec75964_1196_1_61) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ ec75964_1196_1_371 q p f ec75964_1196_1_61 ec75964_1196_1_126 (ec75964_1196_1_276 q p f) (ec75964_1196_1_421 q p f)

private theorem ec75964_1196_1_423 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14992) ec75964_1196_1_139 (ec75964_1196_1_366 q p f)) ec75964_1196_1_126 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec75964_1196_1_139 ec75964_1196_1_61) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ ec75964_1196_1_372 q p f ec75964_1196_1_61 ec75964_1196_1_126 (ec75964_1196_1_276 q p f) (ec75964_1196_1_421 q p f)

private theorem ec75964_1196_1_424 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14992) ec75964_1196_1_139 (ec75964_1196_1_366 q p f) ec75964_1196_1_61 (ec75964_1196_1_276 q p f) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ ec75964_1196_1_369 q p f ec75964_1196_1_61 ec75964_1196_1_126 (ec75964_1196_1_276 q p f) (ec75964_1196_1_421 q p f)

private theorem ec75964_1196_1_425 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30640) ec75964_1196_1_147 (ec75964_1196_1_381 q p) ec75964_1196_1_92 (ec75964_1196_1_322 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1196_1_385 q p ec75964_1196_1_92 ec75964_1196_1_18 (ec75964_1196_1_322 q p) (ec75964_1196_1_420 q p)

private theorem ec75964_1196_1_426 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14992) ec75964_1196_1_139 (ec75964_1196_1_366 q p f) ec75964_1196_1_52 (ec75964_1196_1_265 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ ec75964_1196_1_369 q p f ec75964_1196_1_52 (ec75964_1196_1_2 f) (ec75964_1196_1_265 q p) (ec75964_1196_1_424 q p f)

private theorem ec75964_1196_1_427 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30640) ec75964_1196_1_147 (ec75964_1196_1_381 q p) ec75964_1196_1_75 (ec75964_1196_1_315 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1196_1_385 q p ec75964_1196_1_75 (ec75964_1196_1_56 q p) (ec75964_1196_1_315 q p) (ec75964_1196_1_425 q p)

private theorem ec75964_1196_1_428 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14992) ec75964_1196_1_139 (ec75964_1196_1_366 q p f) ec75964_1196_1_25 (ec75964_1196_1_243 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ ec75964_1196_1_369 q p f ec75964_1196_1_25 ec75964_1196_1_55 (ec75964_1196_1_243 q p) (ec75964_1196_1_426 q p f)

private theorem ec75964_1196_1_429 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30640) ec75964_1196_1_147 (ec75964_1196_1_381 q p) ec75964_1196_1_63 (ec75964_1196_1_306 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1196_1_385 q p ec75964_1196_1_63 ec75964_1196_1_21 (ec75964_1196_1_306 q p) (ec75964_1196_1_427 q p)

private theorem ec75964_1196_1_430 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14992) ec75964_1196_1_139 (ec75964_1196_1_366 q p f) ec75964_1196_1_5 (ec75964_1196_1_208 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ ec75964_1196_1_369 q p f ec75964_1196_1_5 ec75964_1196_1_41 (ec75964_1196_1_208 q p) (ec75964_1196_1_428 q p f)

private theorem ec75964_1196_1_431 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30640) ec75964_1196_1_147 (ec75964_1196_1_381 q p) ec75964_1196_1_53 (ec75964_1196_1_268 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1196_1_385 q p ec75964_1196_1_53 (ec75964_1196_1_133 q p) (ec75964_1196_1_268 q p) (ec75964_1196_1_429 q p)

private theorem ec75964_1196_1_432 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30640) ec75964_1196_1_147 (ec75964_1196_1_381 q p)) ec75964_1196_1_126 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec75964_1196_1_147 ec75964_1196_1_27) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1196_1_386 q p ec75964_1196_1_27 ec75964_1196_1_126 (ec75964_1196_1_210 q p) (ec75964_1196_1_431 q p)

private theorem ec75964_1196_1_433 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30640) ec75964_1196_1_147 (ec75964_1196_1_381 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec75964_1196_1_126) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec75964_1196_1_147 ec75964_1196_1_27) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1196_1_387 q p ec75964_1196_1_27 ec75964_1196_1_126 (ec75964_1196_1_210 q p) (ec75964_1196_1_431 q p)

private theorem ec75964_1196_1_434 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30640) ec75964_1196_1_147 (ec75964_1196_1_381 q p) ec75964_1196_1_27 (ec75964_1196_1_210 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1196_1_385 q p ec75964_1196_1_27 ec75964_1196_1_126 (ec75964_1196_1_210 q p) (ec75964_1196_1_431 q p)

private theorem ec75964_1196_1_435 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30640) ec75964_1196_1_147 (ec75964_1196_1_381 q p) ec75964_1196_1_0 ec75964_1196_1_80 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1196_1_385 q p ec75964_1196_1_0 (ec75964_1196_1_150 q p) ec75964_1196_1_80 (ec75964_1196_1_434 q p)

private theorem ec75964_1196_1_436 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1196_1_368 q p f) (ec75964_1196_1_218 q p f) ec75964_1196_1_230 → @Eq Real (ec75964_1196_1_218 q p f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec75964_1196_1_184 q p) (ec75964_1196_1_2 f)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_368 q p f) (Nat.add ec75964_1196_1_253 ec75964_1196_1_230) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ ec75964_1196_1_376 q p f (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec75964_1196_1_184 q p) (ec75964_1196_1_2 f)) (ec75964_1196_1_218 q p f) ec75964_1196_1_253 ec75964_1196_1_230 (ec75964_1196_1_375 q p f (ec75964_1196_1_184 q p) (ec75964_1196_1_2 f) ec75964_1196_1_148 ec75964_1196_1_165 (ec75964_1196_1_371 q p f (nat_lit 1) (ec75964_1196_1_184 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14992)) (ec75964_1196_1_430 q p f)) (ec75964_1196_1_371 q p f ec75964_1196_1_52 (ec75964_1196_1_2 f) (ec75964_1196_1_265 q p) (ec75964_1196_1_424 q p f)))

private theorem ec75964_1196_1_437 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real), @Eq Real (ec75964_1196_1_218 q p f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec75964_1196_1_184 q p) (ec75964_1196_1_2 f)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_368 q p f) (Nat.add ec75964_1196_1_253 ec75964_1196_1_230) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ ec75964_1196_1_436 q p f (ec75964_1196_1_372 q p f ec75964_1196_1_127 (ec75964_1196_1_218 q p f) (ec75964_1196_1_359 q p f) (ec75964_1196_1_370 q p f))

private theorem ec75964_1196_1_438 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec75964_1196_1_150 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec75964_1196_1_133 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_383 q p) (Nat.add ec75964_1196_1_162 ec75964_1196_1_183) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec75964_1196_1_383 q p) (ec75964_1196_1_150 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec75964_1196_1_133 q p)) ec75964_1196_1_162 ec75964_1196_1_183 (ec75964_1196_1_387 q p ec75964_1196_1_0 (ec75964_1196_1_150 q p) ec75964_1196_1_80 (ec75964_1196_1_434 q p)) (ec75964_1196_1_387 q p ec75964_1196_1_53 (ec75964_1196_1_133 q p) (ec75964_1196_1_268 q p) (ec75964_1196_1_429 q p))

private theorem ec75964_1196_1_439 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_383 q p) (Nat.add ec75964_1196_1_162 ec75964_1196_1_183) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1196_1_438 q p (ec75964_1196_1_134 q p).1

private theorem ec75964_1196_1_440 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real), @LE.le Real Real.instLE (ec75964_1196_1_81 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec75964_1196_1_2 f) ec75964_1196_1_140) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_368 q p f) (Nat.add ec75964_1196_1_205 ec75964_1196_1_267) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ ec75964_1196_1_374 q p f (ec75964_1196_1_81 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec75964_1196_1_2 f) ec75964_1196_1_140) ec75964_1196_1_205 ec75964_1196_1_267 (ec75964_1196_1_371 q p f ec75964_1196_1_106 (ec75964_1196_1_81 q p) (ec75964_1196_1_327 q p f) (ec75964_1196_1_414 q p f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec75964_1196_1_368 q p f) (ec75964_1196_1_2 f) ec75964_1196_1_140 ec75964_1196_1_169 ec75964_1196_1_192 (ec75964_1196_1_372 q p f ec75964_1196_1_52 (ec75964_1196_1_2 f) (ec75964_1196_1_265 q p) (ec75964_1196_1_424 q p f)) (ec75964_1196_1_379 q p f ec75964_1196_1_126 ec75964_1196_1_178 (nat_lit 1) (ec75964_1196_1_423 q p f)))

private theorem ec75964_1196_1_441 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec75964_1196_1_21 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec75964_1196_1_35 ec75964_1196_1_18) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_383 q p) (Nat.add ec75964_1196_1_294 ec75964_1196_1_193) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1196_1_389 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec75964_1196_1_35 ec75964_1196_1_18) ec75964_1196_1_21 ec75964_1196_1_294 ec75964_1196_1_193 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec75964_1196_1_383 q p) ec75964_1196_1_35 ec75964_1196_1_18 ec75964_1196_1_235 ec75964_1196_1_206 (ec75964_1196_1_390 q p ec75964_1196_1_22 ec75964_1196_1_226 (nat_lit 4) (ec75964_1196_1_387 q p ec75964_1196_1_122 ec75964_1196_1_22 (ec75964_1196_1_357 q p) (ec75964_1196_1_413 q p))) (ec75964_1196_1_387 q p ec75964_1196_1_92 ec75964_1196_1_18 (ec75964_1196_1_322 q p) (ec75964_1196_1_420 q p))) (ec75964_1196_1_386 q p ec75964_1196_1_63 ec75964_1196_1_21 (ec75964_1196_1_306 q p) (ec75964_1196_1_427 q p))

private theorem ec75964_1196_1_442 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_383 q p) (Nat.mul (Nat.succ (nat_lit 63)) ec75964_1196_1_263) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1196_1_388 q p ec75964_1196_1_263 Bool.false (nat_lit 63) (ec75964_1196_1_439 q p)

private theorem ec75964_1196_1_443 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_383 q p) (Nat.add ec75964_1196_1_294 ec75964_1196_1_193) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1196_1_441 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true))

private theorem ec75964_1196_1_444 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec75964_1196_1_126 ec75964_1196_1_41 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_383 q p) (Nat.add ec75964_1196_1_156 ec75964_1196_1_168) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1196_1_389 q p ec75964_1196_1_41 ec75964_1196_1_126 ec75964_1196_1_156 ec75964_1196_1_168 (ec75964_1196_1_387 q p (nat_lit 1) ec75964_1196_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 30640)) (ec75964_1196_1_435 q p)) (ec75964_1196_1_432 q p)

private theorem ec75964_1196_1_445 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_383 q p) (Nat.add ec75964_1196_1_156 ec75964_1196_1_168) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1196_1_444 q p ec75964_1196_1_172

private theorem ec75964_1196_1_446 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real), @Eq Real (ec75964_1196_1_184 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec75964_1196_1_56 q p) ec75964_1196_1_20) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_368 q p f) (Nat.add ec75964_1196_1_271 ec75964_1196_1_146) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ ec75964_1196_1_376 q p f (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec75964_1196_1_56 q p) ec75964_1196_1_20) (ec75964_1196_1_184 q p) ec75964_1196_1_271 ec75964_1196_1_146 (ec75964_1196_1_375 q p f (ec75964_1196_1_56 q p) ec75964_1196_1_20 ec75964_1196_1_186 ec75964_1196_1_198 (ec75964_1196_1_371 q p f ec75964_1196_1_79 (ec75964_1196_1_56 q p) (ec75964_1196_1_313 q p f) (ec75964_1196_1_419 q p f)) (ec75964_1196_1_371 q p f ec75964_1196_1_91 ec75964_1196_1_20 (ec75964_1196_1_321 q p f) (ec75964_1196_1_416 q p f))) (ec75964_1196_1_372 q p f (nat_lit 1) (ec75964_1196_1_184 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14992)) (ec75964_1196_1_430 q p f))

private theorem ec75964_1196_1_447 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1196_1_383 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec75964_1196_1_150 q p) ec75964_1196_1_140) (Nat.add ec75964_1196_1_158 ec75964_1196_1_181) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec75964_1196_1_383 q p) (ec75964_1196_1_150 q p) ec75964_1196_1_140 ec75964_1196_1_158 ec75964_1196_1_181 (ec75964_1196_1_386 q p ec75964_1196_1_0 (ec75964_1196_1_150 q p) ec75964_1196_1_80 (ec75964_1196_1_434 q p)) (ec75964_1196_1_391 q p ec75964_1196_1_126 ec75964_1196_1_168 (nat_lit 1) (ec75964_1196_1_432 q p))

private theorem ec75964_1196_1_448 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_383 q p) (Nat.mul (Nat.succ (nat_lit 191)) ec75964_1196_1_317) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1196_1_388 q p ec75964_1196_1_317 Bool.false (nat_lit 191) (ec75964_1196_1_443 q p)

private theorem ec75964_1196_1_449 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_383 q p) ec75964_1196_1_348 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_383 q p) (Nat.add ec75964_1196_1_266 ec75964_1196_1_348) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1196_1_392 q p ec75964_1196_1_266 ec75964_1196_1_348 Bool.false Bool.false (ec75964_1196_1_442 q p)

private theorem ec75964_1196_1_450 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_383 q p) (Nat.mul (Nat.succ (nat_lit 2485)) ec75964_1196_1_255) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1196_1_388 q p ec75964_1196_1_255 Bool.false (nat_lit 2485) (ec75964_1196_1_445 q p)

private theorem ec75964_1196_1_451 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_368 q p f) (Nat.add ec75964_1196_1_280 ec75964_1196_1_287) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ ec75964_1196_1_380 q p f ec75964_1196_1_280 ec75964_1196_1_287 Bool.false Bool.false (ec75964_1196_1_378 q p f ec75964_1196_1_274 Bool.false (nat_lit 255) (ec75964_1196_1_376 q p f ec75964_1196_1_126 ec75964_1196_1_22 ec75964_1196_1_177 ec75964_1196_1_213 (ec75964_1196_1_422 q p f) (ec75964_1196_1_372 q p f ec75964_1196_1_111 ec75964_1196_1_22 (ec75964_1196_1_350 q p f) (ec75964_1196_1_411 q p f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true))) (ec75964_1196_1_374 q p f ec75964_1196_1_138 ec75964_1196_1_42 ec75964_1196_1_191 ec75964_1196_1_228 (ec75964_1196_1_377 q p f ec75964_1196_1_126 ec75964_1196_1_177 (nat_lit 594) (ec75964_1196_1_422 q p f)) (ec75964_1196_1_379 q p f ec75964_1196_1_19 ec75964_1196_1_222 (nat_lit 256) (ec75964_1196_1_372 q p f ec75964_1196_1_118 ec75964_1196_1_19 (ec75964_1196_1_356 q p f) (ec75964_1196_1_402 q p f))) ec75964_1196_1_90)

private theorem ec75964_1196_1_452 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_368 q p f) (Nat.add ec75964_1196_1_271 ec75964_1196_1_146) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ ec75964_1196_1_446 q p f ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec75964_1196_1_171 q p) (ec75964_1196_1_36 q p) Bool.false (nat_lit 10) (nat_lit 1) (ec75964_1196_1_164 q p) (@Eq.refl Bool Bool.true)).1 (ec75964_1196_1_406 q p))

private theorem ec75964_1196_1_453 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30640) ec75964_1196_1_147 (ec75964_1196_1_381 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec75964_1196_1_81 q p)) (ec75964_1196_1_151 ec75964_1196_1_105) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 30640) ec75964_1196_1_147 (Nat.add (Nat.add ec75964_1196_1_394 ec75964_1196_1_398) (Nat.mul (Nat.succ n) (Nat.add (ec75964_1196_1_151 ec75964_1196_1_105) (Nat.add ec75964_1196_1_158 ec75964_1196_1_181))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30640) ec75964_1196_1_147 (ec75964_1196_1_381 q p)) (Nat.add ec75964_1196_1_394 ec75964_1196_1_398) Bool.true → @LT.lt Real Real.instLT (ec75964_1196_1_241 q p) (ec75964_1196_1_81 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 30640) ec75964_1196_1_147 (ec75964_1196_1_381 q p) (Nat.add ec75964_1196_1_394 ec75964_1196_1_398) (ec75964_1196_1_241 q p) (ec75964_1196_1_81 q p) (Nat.add ec75964_1196_1_158 ec75964_1196_1_181) (ec75964_1196_1_151 ec75964_1196_1_105) (ec75964_1196_1_447 q p)

private theorem ec75964_1196_1_454 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_368 q p f) (Nat.mul (Nat.succ (nat_lit 255)) ec75964_1196_1_305) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ ec75964_1196_1_378 q p f ec75964_1196_1_305 Bool.false (nat_lit 255) (ec75964_1196_1_452 q p f)

private theorem ec75964_1196_1_455 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_368 q p f) ec75964_1196_1_355 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_368 q p f) (Nat.add ec75964_1196_1_307 ec75964_1196_1_355) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ ec75964_1196_1_380 q p f ec75964_1196_1_307 ec75964_1196_1_355 Bool.false Bool.true (ec75964_1196_1_454 q p f)

private theorem ec75964_1196_1_456 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_383 q p) (Nat.add ec75964_1196_1_303 ec75964_1196_1_291) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1196_1_392 q p ec75964_1196_1_303 ec75964_1196_1_291 Bool.false Bool.false (ec75964_1196_1_388 q p ec75964_1196_1_300 Bool.false (nat_lit 191) (ec75964_1196_1_393 q p ec75964_1196_1_203 (ec75964_1196_1_23 q p) ec75964_1196_1_238 ec75964_1196_1_224 (ec75964_1196_1_387 q p ec75964_1196_1_141 ec75964_1196_1_203 (ec75964_1196_1_362 q p) (ec75964_1196_1_384 q p)) (ec75964_1196_1_417 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec75964_1196_1_195 (ec75964_1196_1_12 q p) (ec75964_1196_1_3 q p) ec75964_1196_1_412))) (ec75964_1196_1_388 q p ec75964_1196_1_286 Bool.false (nat_lit 63) (ec75964_1196_1_393 q p (ec75964_1196_1_56 q p) (ec75964_1196_1_23 q p) ec75964_1196_1_197 ec75964_1196_1_224 (ec75964_1196_1_387 q p ec75964_1196_1_75 (ec75964_1196_1_56 q p) (ec75964_1196_1_315 q p) (ec75964_1196_1_425 q p)) (ec75964_1196_1_417 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec75964_1196_1_36 q p) (ec75964_1196_1_12 q p) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k_le q p) (ec75964_1196_1_406 q p))))

private theorem ec75964_1196_1_457 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_368 q p f) (Nat.add ec75964_1196_1_264 ec75964_1196_1_279) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ ec75964_1196_1_380 q p f ec75964_1196_1_264 ec75964_1196_1_279 Bool.false Bool.false (ec75964_1196_1_378 q p f ec75964_1196_1_261 Bool.false (nat_lit 593) (ec75964_1196_1_376 q p f ec75964_1196_1_41 ec75964_1196_1_126 ec75964_1196_1_153 ec75964_1196_1_178 (ec75964_1196_1_371 q p f ec75964_1196_1_5 ec75964_1196_1_41 (ec75964_1196_1_208 q p) (ec75964_1196_1_428 q p f)) (ec75964_1196_1_423 q p f) ec75964_1196_1_172)) (ec75964_1196_1_378 q p f ec75964_1196_1_275 Bool.false (nat_lit 255) (ec75964_1196_1_376 q p f (ec75964_1196_1_62 q p) (ec75964_1196_1_81 q p) ec75964_1196_1_190 ec75964_1196_1_204 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec75964_1196_1_368 q p f) (ec75964_1196_1_56 q p) ec75964_1196_1_190 (ec75964_1196_1_372 q p f ec75964_1196_1_79 (ec75964_1196_1_56 q p) (ec75964_1196_1_313 q p f) (ec75964_1196_1_419 q p f))) (ec75964_1196_1_372 q p f ec75964_1196_1_106 (ec75964_1196_1_81 q p) (ec75964_1196_1_327 q p f) (ec75964_1196_1_414 q p f)) (ec75964_1196_1_57 q p)))

private theorem ec75964_1196_1_458 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 30640) ec75964_1196_1_147 (Nat.add (Nat.add ec75964_1196_1_394 ec75964_1196_1_398) (Nat.mul (Nat.succ n) (Nat.add (ec75964_1196_1_151 ec75964_1196_1_105) (Nat.add ec75964_1196_1_158 ec75964_1196_1_181))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30640) ec75964_1196_1_147 (ec75964_1196_1_381 q p)) (Nat.add ec75964_1196_1_394 ec75964_1196_1_398) Bool.true → @LT.lt Real Real.instLT (ec75964_1196_1_241 q p) (ec75964_1196_1_81 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1196_1_453 q p (ec75964_1196_1_387 q p ec75964_1196_1_105 (ec75964_1196_1_81 q p) (ec75964_1196_1_328 q p) (ec75964_1196_1_418 q p))

private theorem ec75964_1196_1_459 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 30640) ec75964_1196_1_147 (Nat.add (Nat.add ec75964_1196_1_394 ec75964_1196_1_398) (Nat.mul (Nat.succ (nat_lit 63)) (Nat.add (ec75964_1196_1_151 ec75964_1196_1_105) (Nat.add ec75964_1196_1_158 ec75964_1196_1_181))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30640) ec75964_1196_1_147 (ec75964_1196_1_381 q p)) (Nat.add ec75964_1196_1_394 ec75964_1196_1_398) Bool.true → @LT.lt Real Real.instLT (ec75964_1196_1_241 q p) (ec75964_1196_1_81 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1196_1_458 q p (nat_lit 63)

private theorem ec75964_1196_1_460 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30640) ec75964_1196_1_147 (ec75964_1196_1_381 q p)) (Nat.add ec75964_1196_1_394 ec75964_1196_1_398) Bool.true → @LT.lt Real Real.instLT (ec75964_1196_1_241 q p) (ec75964_1196_1_81 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1196_1_459 q p (@Eq.refl Bool Bool.true)

private theorem ec75964_1196_1_461 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_383 q p) (Nat.add ec75964_1196_1_288 ec75964_1196_1_289) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1196_1_392 q p ec75964_1196_1_288 ec75964_1196_1_289 Bool.false Bool.false (ec75964_1196_1_388 q p ec75964_1196_1_284 Bool.false (nat_lit 63) (ec75964_1196_1_389 q p (ec75964_1196_1_62 q p) (ec75964_1196_1_81 q p) ec75964_1196_1_199 ec75964_1196_1_214 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec75964_1196_1_383 q p) (ec75964_1196_1_56 q p) ec75964_1196_1_199 (ec75964_1196_1_386 q p ec75964_1196_1_75 (ec75964_1196_1_56 q p) (ec75964_1196_1_315 q p) (ec75964_1196_1_425 q p))) (ec75964_1196_1_386 q p ec75964_1196_1_105 (ec75964_1196_1_81 q p) (ec75964_1196_1_328 q p) (ec75964_1196_1_418 q p)) (ec75964_1196_1_57 q p))) (ec75964_1196_1_388 q p ec75964_1196_1_283 Bool.false (nat_lit 63) (ec75964_1196_1_389 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec75964_1196_1_23 q p)) (ec75964_1196_1_133 q p) ec75964_1196_1_227 ec75964_1196_1_180 (ec75964_1196_1_390 q p (ec75964_1196_1_23 q p) ec75964_1196_1_225 (nat_lit 4) (ec75964_1196_1_387 q p ec75964_1196_1_110 (ec75964_1196_1_23 q p) (ec75964_1196_1_354 q p) (ec75964_1196_1_415 q p))) (ec75964_1196_1_386 q p ec75964_1196_1_53 (ec75964_1196_1_133 q p) (ec75964_1196_1_268 q p) (ec75964_1196_1_429 q p)) (ec75964_1196_1_97 q p).2.1))

private theorem ec75964_1196_1_462 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_383 q p) (Nat.add ec75964_1196_1_296 ec75964_1196_1_319) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1196_1_392 q p ec75964_1196_1_296 ec75964_1196_1_319 Bool.false Bool.false (ec75964_1196_1_388 q p ec75964_1196_1_292 Bool.false (nat_lit 191) (ec75964_1196_1_389 q p ec75964_1196_1_21 ec75964_1196_1_203 ec75964_1196_1_188 ec75964_1196_1_239 (ec75964_1196_1_387 q p ec75964_1196_1_63 ec75964_1196_1_21 (ec75964_1196_1_306 q p) (ec75964_1196_1_427 q p)) (ec75964_1196_1_386 q p ec75964_1196_1_141 ec75964_1196_1_203 (ec75964_1196_1_362 q p) (ec75964_1196_1_384 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec75964_1196_1_195 Bool.false (nat_lit 10000) (nat_lit 1) ec75964_1196_1_161))) (ec75964_1196_1_448 q p)

private theorem ec75964_1196_1_463 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_383 q p) (Nat.add ec75964_1196_1_173 ec75964_1196_1_262) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1196_1_392 q p ec75964_1196_1_173 ec75964_1196_1_262 Bool.true Bool.false (ec75964_1196_1_388 q p ec75964_1196_1_157 Bool.true (nat_lit 2485) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec75964_1196_1_383 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec75964_1196_1_41 (nat_lit 0) ec75964_1196_1_155 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec75964_1196_1_383 q p)) (ec75964_1196_1_386 q p (nat_lit 1) ec75964_1196_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 30640)) (ec75964_1196_1_435 q p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec75964_1196_1_450 q p)

private theorem ec75964_1196_1_464 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_368 q p f) (Nat.add ec75964_1196_1_320 ec75964_1196_1_347) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ ec75964_1196_1_380 q p f ec75964_1196_1_320 ec75964_1196_1_347 Bool.false Bool.false (ec75964_1196_1_378 q p f ec75964_1196_1_318 Bool.false (nat_lit 255) (ec75964_1196_1_376 q p f (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec75964_1196_1_40 ec75964_1196_1_19) ec75964_1196_1_20 ec75964_1196_1_295 ec75964_1196_1_202 (ec75964_1196_1_375 q p f ec75964_1196_1_40 ec75964_1196_1_19 ec75964_1196_1_221 ec75964_1196_1_223 (ec75964_1196_1_377 q p f ec75964_1196_1_22 ec75964_1196_1_211 (nat_lit 1) (ec75964_1196_1_371 q p f ec75964_1196_1_111 ec75964_1196_1_22 (ec75964_1196_1_350 q p f) (ec75964_1196_1_411 q p f))) (ec75964_1196_1_371 q p f ec75964_1196_1_118 ec75964_1196_1_19 (ec75964_1196_1_356 q p f) (ec75964_1196_1_402 q p f))) (ec75964_1196_1_372 q p f ec75964_1196_1_91 ec75964_1196_1_20 (ec75964_1196_1_321 q p f) (ec75964_1196_1_416 q p f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)))) (ec75964_1196_1_451 q p f)

private theorem ec75964_1196_1_465 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_368 q p f) ec75964_1196_1_364 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_368 q p f) (Nat.add ec75964_1196_1_365 ec75964_1196_1_364) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ ec75964_1196_1_380 q p f ec75964_1196_1_365 ec75964_1196_1_364 Bool.false Bool.true (ec75964_1196_1_464 q p f)

private theorem ec75964_1196_1_466 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_368 q p f) (Nat.add ec75964_1196_1_185 ec75964_1196_1_326) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ ec75964_1196_1_380 q p f ec75964_1196_1_185 ec75964_1196_1_326 Bool.false Bool.false (ec75964_1196_1_378 q p f ec75964_1196_1_167 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec75964_1196_1_368 q p f) ec75964_1196_1_55 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec75964_1196_1_160 (nat_lit 0) (ec75964_1196_1_371 q p f ec75964_1196_1_25 ec75964_1196_1_55 (ec75964_1196_1_243 q p) (ec75964_1196_1_426 q p f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec75964_1196_1_368 q p f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.true))) (ec75964_1196_1_457 q p f)

private theorem ec75964_1196_1_467 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_383 q p) (Nat.add ec75964_1196_1_299 ec75964_1196_1_352) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1196_1_392 q p ec75964_1196_1_299 ec75964_1196_1_352 Bool.false Bool.false (ec75964_1196_1_388 q p ec75964_1196_1_297 Bool.false (nat_lit 191) (ec75964_1196_1_389 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec75964_1196_1_19) ec75964_1196_1_18 ec75964_1196_1_242 ec75964_1196_1_207 (ec75964_1196_1_390 q p ec75964_1196_1_19 ec75964_1196_1_236 (nat_lit 4) (ec75964_1196_1_387 q p ec75964_1196_1_125 ec75964_1196_1_19 (ec75964_1196_1_361 q p) (ec75964_1196_1_405 q p))) (ec75964_1196_1_386 q p ec75964_1196_1_92 ec75964_1196_1_18 (ec75964_1196_1_322 q p) (ec75964_1196_1_420 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 625) (nat_lit 4) (nat_lit 5) (@Eq.refl Bool Bool.true)))) (ec75964_1196_1_456 q p)

private theorem ec75964_1196_1_468 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_383 q p) (Nat.add ec75964_1196_1_285 ec75964_1196_1_358) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1196_1_392 q p ec75964_1196_1_285 ec75964_1196_1_358 Bool.false Bool.false (ec75964_1196_1_388 q p ec75964_1196_1_277 Bool.false (nat_lit 767) (ec75964_1196_1_389 q p ec75964_1196_1_126 ec75964_1196_1_22 ec75964_1196_1_166 ec75964_1196_1_229 (ec75964_1196_1_433 q p) (ec75964_1196_1_386 q p ec75964_1196_1_122 ec75964_1196_1_22 (ec75964_1196_1_357 q p) (ec75964_1196_1_413 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true))) (ec75964_1196_1_462 q p)

private theorem ec75964_1196_1_469 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_383 q p) ec75964_1196_1_363 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_383 q p) (Nat.add ec75964_1196_1_367 ec75964_1196_1_363) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1196_1_392 q p ec75964_1196_1_367 ec75964_1196_1_363 Bool.false Bool.false (ec75964_1196_1_468 q p)

private theorem ec75964_1196_1_470 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_383 q p) (Nat.add ec75964_1196_1_293 ec75964_1196_1_301) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1196_1_392 q p ec75964_1196_1_293 ec75964_1196_1_301 Bool.false Bool.true (ec75964_1196_1_388 q p ec75964_1196_1_290 Bool.false (nat_lit 2) (ec75964_1196_1_393 q p ec75964_1196_1_138 ec75964_1196_1_42 ec75964_1196_1_182 ec75964_1196_1_240 (ec75964_1196_1_390 q p ec75964_1196_1_126 ec75964_1196_1_166 (nat_lit 594) (ec75964_1196_1_433 q p)) (ec75964_1196_1_391 q p ec75964_1196_1_19 ec75964_1196_1_233 (nat_lit 256) (ec75964_1196_1_386 q p ec75964_1196_1_125 ec75964_1196_1_19 (ec75964_1196_1_361 q p) (ec75964_1196_1_405 q p))) ec75964_1196_1_90)) (ec75964_1196_1_463 q p)

private theorem ec75964_1196_1_471 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_383 q p) ec75964_1196_1_360 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_383 q p) (Nat.add ec75964_1196_1_353 ec75964_1196_1_360) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1196_1_392 q p ec75964_1196_1_353 ec75964_1196_1_360 Bool.true Bool.false (ec75964_1196_1_470 q p)

private theorem ec75964_1196_1_472 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_383 q p) (Nat.add ec75964_1196_1_266 ec75964_1196_1_348) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1196_1_449 q p (ec75964_1196_1_461 q p)

private theorem ec75964_1196_1_473 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_383 q p) (Nat.add ec75964_1196_1_367 ec75964_1196_1_363) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1196_1_469 q p (ec75964_1196_1_467 q p)

private theorem ec75964_1196_1_474 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_383 q p) (Nat.add ec75964_1196_1_353 ec75964_1196_1_360) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1196_1_471 q p (ec75964_1196_1_472 q p)

private theorem ec75964_1196_1_475 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_383 q p) ec75964_1196_1_398 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_383 q p) (Nat.add ec75964_1196_1_394 ec75964_1196_1_398) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1196_1_392 q p ec75964_1196_1_394 ec75964_1196_1_398 Bool.true Bool.false (ec75964_1196_1_474 q p)

private theorem ec75964_1196_1_476 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_383 q p) (Nat.add ec75964_1196_1_394 ec75964_1196_1_398) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1196_1_475 q p (ec75964_1196_1_473 q p)

private theorem ec75964_1196_1_477 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (ec75964_1196_1_241 q p) (ec75964_1196_1_81 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1196_1_460 q p (ec75964_1196_1_476 q p)

private theorem ec75964_1196_1_478 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec75964_1196_1_65 q p) (ec75964_1196_1_149 q p) → False :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec75964_1196_1_65 q p) (ec75964_1196_1_149 q p)) (ec75964_1196_1_81 q p) (ec75964_1196_1_241 q p) (ec75964_1196_1_103 q p (ec75964_1196_1_137 q p) (ec75964_1196_1_409 q p)) (ec75964_1196_1_477 q p)

private theorem ec75964_1196_1_479 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (ec75964_1196_1_149 q p) (ec75964_1196_1_65 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec75964_1196_1_65 q p) (ec75964_1196_1_149 q p) (ec75964_1196_1_478 q p)

private theorem ec75964_1196_1_480 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_333 q p f) (Nat.add ec75964_1196_1_142 ec75964_1196_1_93) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec75964_1196_1_333 q p f) (ec75964_1196_1_149 q p) (ec75964_1196_1_65 q p) ec75964_1196_1_142 ec75964_1196_1_93 (ec75964_1196_1_341 q p f (ec75964_1196_1_137 q p) ec75964_1196_1_131 (nat_lit 2) (ec75964_1196_1_334 q p f ec75964_1196_1_71 (ec75964_1196_1_137 q p) (ec75964_1196_1_312 q p f) (ec75964_1196_1_331 q p f))) (ec75964_1196_1_410 q p f) (ec75964_1196_1_479 q p)

private theorem ec75964_1196_1_481 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_330 q p f) (Nat.add ec75964_1196_1_136 ec75964_1196_1_94) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ ec75964_1196_1_345 q p f (ec75964_1196_1_149 q p) (ec75964_1196_1_65 q p) ec75964_1196_1_136 ec75964_1196_1_94 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec75964_1196_1_330 q p f) (ec75964_1196_1_137 q p) ec75964_1196_1_128 (nat_lit 2) (ec75964_1196_1_338 q p f ec75964_1196_1_60 (ec75964_1196_1_137 q p) (ec75964_1196_1_311 q p f) (ec75964_1196_1_339 q p f))) (ec75964_1196_1_336 q p f (nat_lit 1) (ec75964_1196_1_65 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) (ec75964_1196_1_408 q p f)) (ec75964_1196_1_479 q p)

private theorem ec75964_1196_1_482 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_330 q p f) (Nat.add ec75964_1196_1_135 ec75964_1196_1_200) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ ec75964_1196_1_342 q p f ec75964_1196_1_135 ec75964_1196_1_200 Bool.true Bool.true (ec75964_1196_1_345 q p f OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec75964_1196_1_137 q p) (nat_lit 0) ec75964_1196_1_130 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec75964_1196_1_330 q p f)) (ec75964_1196_1_396 q p f) ((ec75964_1196_1_134 q p).2.1 ((ec75964_1196_1_97 q p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec75964_1196_1_195 (ec75964_1196_1_12 q p) ec75964_1196_1_412 (ec75964_1196_1_3 q p))))) (ec75964_1196_1_481 q p f)

private theorem ec75964_1196_1_483 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_333 q p f) (Nat.add ec75964_1196_1_194 ec75964_1196_1_201) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ ec75964_1196_1_340 q p f ec75964_1196_1_194 ec75964_1196_1_201 Bool.false Bool.true (ec75964_1196_1_346 q p f ec75964_1196_1_174 Bool.false (nat_lit 1) (ec75964_1196_1_344 q p f (ec75964_1196_1_65 q p) (ec75964_1196_1_132 q p) ec75964_1196_1_95 ec75964_1196_1_113 (ec75964_1196_1_334 q p f (nat_lit 1) (ec75964_1196_1_65 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40)) (ec75964_1196_1_407 q p f)) (ec75964_1196_1_329 q p f ec75964_1196_1_47 (ec75964_1196_1_132 q p) (ec75964_1196_1_278 q p f) (ec75964_1196_1_397 q p f)) (ec75964_1196_1_247 q p))) (ec75964_1196_1_480 q p f)

private theorem ec75964_1196_1_484 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_330 q p f) (Nat.add ec75964_1196_1_176 ec75964_1196_1_260) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ ec75964_1196_1_342 q p f ec75964_1196_1_176 ec75964_1196_1_260 Bool.false Bool.true (ec75964_1196_1_343 q p f (ec75964_1196_1_65 q p) (ec75964_1196_1_132 q p) ec75964_1196_1_96 ec75964_1196_1_121 (ec75964_1196_1_338 q p f (nat_lit 1) (ec75964_1196_1_65 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) (ec75964_1196_1_408 q p f)) (ec75964_1196_1_336 q p f ec75964_1196_1_46 (ec75964_1196_1_132 q p) (ec75964_1196_1_282 q p f) (ec75964_1196_1_395 q p f)) (ec75964_1196_1_247 q p)) (ec75964_1196_1_482 q p f)

private theorem ec75964_1196_1_501 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec75964_1196_1_31 (ec75964_1196_1_237 q p) ec75964_1196_1_31 (ec75964_1196_1_237 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1196_1_250 q p

private theorem ec75964_1196_1_506 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec75964_1196_1_31 (ec75964_1196_1_237 q p) ec75964_1196_1_13 (ec75964_1196_1_73 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1196_1_335 q p

private theorem ec75964_1196_1_508 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (ec75964_1196_1_129 q p) (ec75964_1196_1_137 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec75964_1196_1_129 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec75964_1196_1_137 q p))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1196_1_231 q p

private theorem ec75964_1196_1_512 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec75964_1196_1_31 (ec75964_1196_1_237 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec75964_1196_1_31 (ec75964_1196_1_237 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec75964_1196_1_31 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1196_1_249 q p

private theorem ec75964_1196_1_516 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec75964_1196_1_31 (ec75964_1196_1_237 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec75964_1196_1_31 (ec75964_1196_1_237 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec75964_1196_1_31 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1196_1_246 q p

private theorem ec75964_1196_1_519 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec75964_1196_1_74 (ec75964_1196_1_323 q p f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec75964_1196_1_74 (ec75964_1196_1_323 q p f)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec75964_1196_1_74 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ ec75964_1196_1_336 q p f

private theorem ec75964_1196_1_520 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec75964_1196_1_171 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) f → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec75964_1196_1_171 q p) f)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec75964_1196_1_171 q p) → @LT.lt Real Real.instLT f (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec75964_1196_1_171 q p) f) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec75964_1196_1_171 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) f → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec75964_1196_1_171 q p) f) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec75964_1196_1_171 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT f (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec75964_1196_1_171 q p) f)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec75964_1196_1_171 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) f → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec75964_1196_1_171 q p) f)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec75964_1196_1_171 q p) → @LE.le Real Real.instLE f (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec75964_1196_1_171 q p) f) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec75964_1196_1_171 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) f → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec75964_1196_1_171 q p) f) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec75964_1196_1_171 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE f (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec75964_1196_1_171 q p) f)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec75964_1196_1_171 q p) → @LE.le Real Real.instLE (ec75964_1196_1_171 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec75964_1196_1_171 q p) f) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) f → @LE.le Real Real.instLE f (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec75964_1196_1_171 q p) f) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec75964_1196_1_171 q p) f) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec75964_1196_1_171 q p) f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec75964_1196_1_171 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true f))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec75964_1196_1_171 q p) f) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec75964_1196_1_171 q p) f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec75964_1196_1_171 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true f))))))))))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ ec75964_1196_1_189 q p f

private theorem ec75964_1196_1_521 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec75964_1196_1_77 (ec75964_1196_1_325 q p f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40) ec75964_1196_1_77 (ec75964_1196_1_325 q p f)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec75964_1196_1_77 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ ec75964_1196_1_329 q p f

private theorem ec75964_1196_1_523 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec75964_1196_1_77 (ec75964_1196_1_325 q p f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40) ec75964_1196_1_77 (ec75964_1196_1_325 q p f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec75964_1196_1_77 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ ec75964_1196_1_334 q p f

private theorem ec75964_1196_1_525 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec75964_1196_1_74 (ec75964_1196_1_323 q p f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec75964_1196_1_74 (ec75964_1196_1_323 q p f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec75964_1196_1_74 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ ec75964_1196_1_338 q p f

private theorem ec75964_1196_1_526 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_333 q p f) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_333 q p f) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_333 q p f) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ ec75964_1196_1_340 q p f

private theorem ec75964_1196_1_527 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_368 q p f) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_368 q p f) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_368 q p f) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ ec75964_1196_1_380 q p f

private theorem ec75964_1196_1_528 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14992) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14992) ec75964_1196_1_139 (ec75964_1196_1_366 q p f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14992) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14992) ec75964_1196_1_139 (ec75964_1196_1_366 q p f)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec75964_1196_1_139 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ ec75964_1196_1_372 q p f

private theorem ec75964_1196_1_529 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_333 q p f) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_333 q p f) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ ec75964_1196_1_346 q p f

private theorem ec75964_1196_1_530 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec75964_1196_1_77 (ec75964_1196_1_325 q p f) ec75964_1196_1_30 (ec75964_1196_1_269 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ ec75964_1196_1_403 q p f

private theorem ec75964_1196_1_531 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_368 q p f) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_368 q p f) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ ec75964_1196_1_378 q p f

private theorem ec75964_1196_1_532 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec75964_1196_1_77 (ec75964_1196_1_325 q p f) ec75964_1196_1_47 (ec75964_1196_1_278 q p f) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ ec75964_1196_1_401 q p f

private theorem ec75964_1196_1_533 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1196_1_368 q p f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1196_1_368 q p f) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_368 q p f) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ ec75964_1196_1_373 q p f

private theorem ec75964_1196_1_534 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec75964_1196_1_74 (ec75964_1196_1_323 q p f) ec75964_1196_1_46 (ec75964_1196_1_282 q p f) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ ec75964_1196_1_400 q p f

private theorem ec75964_1196_1_535 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec75964_1196_1_74 (ec75964_1196_1_323 q p f) ec75964_1196_1_24 (ec75964_1196_1_270 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ ec75964_1196_1_404 q p f

private theorem ec75964_1196_1_538 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_330 q p f) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_330 q p f) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1196_1_330 q p f) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ ec75964_1196_1_342 q p f

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Support from the low-copy destination across the window. -/
lemma lowWindow_dest (hf : f ∈ (lowWindow p).trims 0) :
    1 ≤ 10 * p.k * f := by
  rw [Window.trims_zero] at hf
  have hlo : 1 / p.k - (p.B ^ 4)⁻¹ ≤ f := hf.1
  exact (@Classical.byContradiction (@LE.le Real Real.instLE ec75964_1196_1_41 (ec75964_1196_1_209 q p f)) fun (h : Not (@LE.le Real Real.instLE ec75964_1196_1_41 (ec75964_1196_1_209 q p f))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 14992) ec75964_1196_1_139 (ec75964_1196_1_366 q p f) (Nat.add ec75964_1196_1_382 ec75964_1196_1_399) (ec75964_1196_1_527 q p f ec75964_1196_1_382 ec75964_1196_1_399 Bool.true Bool.true (ec75964_1196_1_527 q p f ec75964_1196_1_324 ec75964_1196_1_351 Bool.true Bool.false (ec75964_1196_1_527 q p f ec75964_1196_1_314 ec75964_1196_1_170 Bool.false Bool.true (ec75964_1196_1_531 q p f ec75964_1196_1_310 Bool.false (nat_lit 255) (ec75964_1196_1_440 q p f (ec75964_1196_1_103 q p f (ec75964_1196_1_409 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 40) ec75964_1196_1_77 (ec75964_1196_1_325 q p f) (Nat.add ec75964_1196_1_304 ec75964_1196_1_272) (ec75964_1196_1_65 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) f) ec75964_1196_1_93 (Nat.mul (nat_lit 2) ec75964_1196_1_107) (ec75964_1196_1_410 q p f) (ec75964_1196_1_341 q p f f ec75964_1196_1_107 (nat_lit 2) (ec75964_1196_1_523 q p f ec75964_1196_1_30 f (ec75964_1196_1_503 q p) (ec75964_1196_1_532 q p f))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.true (ec75964_1196_1_526 q p f ec75964_1196_1_304 ec75964_1196_1_272 Bool.false Bool.true (ec75964_1196_1_526 q p f ec75964_1196_1_196 ec75964_1196_1_259 Bool.false Bool.false (ec75964_1196_1_529 q p f ec75964_1196_1_175 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec75964_1196_1_536 q p f) (ec75964_1196_1_514 q p) f ec75964_1196_1_102 ec75964_1196_1_109 (ec75964_1196_1_523 q p f ec75964_1196_1_1 (ec75964_1196_1_514 q p) (ec75964_1196_1_513 q p) (ec75964_1196_1_530 q p f)) (ec75964_1196_1_521 q p f ec75964_1196_1_30 f (ec75964_1196_1_503 q p) (ec75964_1196_1_532 q p f)) hlo)) (ec75964_1196_1_529 q p f ec75964_1196_1_251 Bool.false (nat_lit 1) (ec75964_1196_1_344 q p f (ec75964_1196_1_517 q p) (ec75964_1196_1_514 q p) ec75964_1196_1_215 ec75964_1196_1_104 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec75964_1196_1_536 q p f) (ec75964_1196_1_505 q p) (ec75964_1196_1_507 q p) ec75964_1196_1_120 ec75964_1196_1_124 (ec75964_1196_1_523 q p f ec75964_1196_1_47 (ec75964_1196_1_505 q p) (ec75964_1196_1_278 q p f) (ec75964_1196_1_397 q p f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec75964_1196_1_536 q p f) (ec75964_1196_1_515 q p) ec75964_1196_1_124 (ec75964_1196_1_521 q p f ec75964_1196_1_71 (ec75964_1196_1_515 q p) (ec75964_1196_1_312 q p f) (ec75964_1196_1_331 q p f)))) (ec75964_1196_1_521 q p f ec75964_1196_1_1 (ec75964_1196_1_514 q p) (ec75964_1196_1_513 q p) (ec75964_1196_1_530 q p f)) (ec75964_1196_1_508 q p)))) (ec75964_1196_1_483 q p f)))))) (ec75964_1196_1_531 q p f ec75964_1196_1_159 Bool.true (nat_lit 593) (ec75964_1196_1_533 q p f OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec75964_1196_1_41 (nat_lit 0) ec75964_1196_1_154 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec75964_1196_1_368 q p f)) (ec75964_1196_1_528 q p f ec75964_1196_1_5 ec75964_1196_1_41 (ec75964_1196_1_208 q p) (ec75964_1196_1_428 q p f)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec75964_1196_1_466 q p f)) (ec75964_1196_1_465 q p f (ec75964_1196_1_455 q p f (ec75964_1196_1_527 q p f ec75964_1196_1_281 ec75964_1196_1_309 Bool.true Bool.false (ec75964_1196_1_531 q p f ec75964_1196_1_273 Bool.true (nat_lit 255) (ec75964_1196_1_533 q p f (ec75964_1196_1_522 q p f) ec75964_1196_1_55 ec75964_1196_1_232 ec75964_1196_1_163 (ec75964_1196_1_371 q p f ec75964_1196_1_127 (ec75964_1196_1_522 q p f) (ec75964_1196_1_359 q p f) (ec75964_1196_1_370 q p f)) (ec75964_1196_1_528 q p f ec75964_1196_1_25 ec75964_1196_1_55 (ec75964_1196_1_243 q p) (ec75964_1196_1_426 q p f)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec75964_1196_1_524 q p f) ec75964_1196_1_41 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe ec75964_1196_1_41 (ec75964_1196_1_524 q p f) h) ((ec75964_1196_1_520 q p f).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 44) ec75964_1196_1_31 (ec75964_1196_1_237 q p) (Nat.add ec75964_1196_1_82 ec75964_1196_1_119) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec75964_1196_1_511 q p) (nat_lit 0) (ec75964_1196_1_39 ec75964_1196_1_13) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec75964_1196_1_518 q p)) (ec75964_1196_1_512 q p ec75964_1196_1_13 (ec75964_1196_1_511 q p) (ec75964_1196_1_502 q p) (ec75964_1196_1_501 q p)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec75964_1196_1_518 q p) ec75964_1196_1_82 ec75964_1196_1_119 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec75964_1196_1_518 q p) ec75964_1196_1_64 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec75964_1196_1_518 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec75964_1196_1_504 q p) (nat_lit 0) ec75964_1196_1_44 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec75964_1196_1_518 q p)) (ec75964_1196_1_516 q p (nat_lit 1) (ec75964_1196_1_504 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec75964_1196_1_506 q p)) (ec75964_1196_1_406 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec75964_1196_1_518 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec75964_1196_1_504 q p)) (ec75964_1196_1_511 q p) ec75964_1196_1_67 ec75964_1196_1_59 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec75964_1196_1_518 q p) (ec75964_1196_1_504 q p) ec75964_1196_1_43 (nat_lit 10) (ec75964_1196_1_512 q p (nat_lit 1) (ec75964_1196_1_504 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec75964_1196_1_506 q p))) (ec75964_1196_1_516 q p ec75964_1196_1_13 (ec75964_1196_1_511 q p) (ec75964_1196_1_502 q p) (ec75964_1196_1_501 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec75964_1196_1_511 q p) (ec75964_1196_1_504 q p) Bool.false (nat_lit 10) (nat_lit 0) (ec75964_1196_1_164 q p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 24) ec75964_1196_1_74 (ec75964_1196_1_323 q p f) (Nat.add ec75964_1196_1_298 ec75964_1196_1_302) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero f (nat_lit 0) (ec75964_1196_1_86 ec75964_1196_1_24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec75964_1196_1_537 q p f)) (ec75964_1196_1_525 q p f ec75964_1196_1_24 f (ec75964_1196_1_509 q p) (ec75964_1196_1_534 q p f)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec75964_1196_1_538 q p f ec75964_1196_1_298 ec75964_1196_1_302 Bool.false Bool.true (ec75964_1196_1_538 q p f ec75964_1196_1_179 ec75964_1196_1_252 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec75964_1196_1_537 q p f) (ec75964_1196_1_514 q p) f ec75964_1196_1_101 ec75964_1196_1_108 (ec75964_1196_1_525 q p f ec75964_1196_1_4 (ec75964_1196_1_514 q p) (ec75964_1196_1_510 q p) (ec75964_1196_1_535 q p f)) (ec75964_1196_1_519 q p f ec75964_1196_1_24 f (ec75964_1196_1_509 q p) (ec75964_1196_1_534 q p f)) hlo) (ec75964_1196_1_343 q p f (ec75964_1196_1_517 q p) (ec75964_1196_1_514 q p) ec75964_1196_1_212 ec75964_1196_1_100 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec75964_1196_1_537 q p f) (ec75964_1196_1_505 q p) (ec75964_1196_1_507 q p) ec75964_1196_1_114 ec75964_1196_1_130 (ec75964_1196_1_525 q p f ec75964_1196_1_46 (ec75964_1196_1_505 q p) (ec75964_1196_1_282 q p f) (ec75964_1196_1_395 q p f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec75964_1196_1_537 q p f) (ec75964_1196_1_515 q p) ec75964_1196_1_130 (ec75964_1196_1_396 q p f))) (ec75964_1196_1_519 q p f ec75964_1196_1_4 (ec75964_1196_1_514 q p) (ec75964_1196_1_510 q p) (ec75964_1196_1_535 q p f)) (ec75964_1196_1_508 q p))) (ec75964_1196_1_484 q p f))))))) (ec75964_1196_1_531 q p f ec75964_1196_1_308 Bool.false (nat_lit 255) (ec75964_1196_1_437 q p f ((ec75964_1196_1_520 q p f).2.2.2.2.2.2.2.2.2.2.1 ((ec75964_1196_1_520 q p f).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 44) ec75964_1196_1_31 (ec75964_1196_1_237 q p) (Nat.add ec75964_1196_1_82 ec75964_1196_1_119) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec75964_1196_1_511 q p) (nat_lit 0) (ec75964_1196_1_39 ec75964_1196_1_13) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec75964_1196_1_518 q p)) (ec75964_1196_1_512 q p ec75964_1196_1_13 (ec75964_1196_1_511 q p) (ec75964_1196_1_502 q p) (ec75964_1196_1_501 q p)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec75964_1196_1_518 q p) ec75964_1196_1_82 ec75964_1196_1_119 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec75964_1196_1_518 q p) ec75964_1196_1_64 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec75964_1196_1_518 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec75964_1196_1_504 q p) (nat_lit 0) ec75964_1196_1_44 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec75964_1196_1_518 q p)) (ec75964_1196_1_516 q p (nat_lit 1) (ec75964_1196_1_504 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec75964_1196_1_506 q p)) (ec75964_1196_1_406 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec75964_1196_1_518 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec75964_1196_1_504 q p)) (ec75964_1196_1_511 q p) ec75964_1196_1_67 ec75964_1196_1_59 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec75964_1196_1_518 q p) (ec75964_1196_1_504 q p) ec75964_1196_1_43 (nat_lit 10) (ec75964_1196_1_512 q p (nat_lit 1) (ec75964_1196_1_504 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec75964_1196_1_506 q p))) (ec75964_1196_1_516 q p ec75964_1196_1_13 (ec75964_1196_1_511 q p) (ec75964_1196_1_502 q p) (ec75964_1196_1_501 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec75964_1196_1_511 q p) (ec75964_1196_1_504 q p) Bool.false (nat_lit 10) (nat_lit 0) (ec75964_1196_1_164 q p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 24) ec75964_1196_1_74 (ec75964_1196_1_323 q p f) (Nat.add ec75964_1196_1_298 ec75964_1196_1_302) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero f (nat_lit 0) (ec75964_1196_1_86 ec75964_1196_1_24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec75964_1196_1_537 q p f)) (ec75964_1196_1_525 q p f ec75964_1196_1_24 f (ec75964_1196_1_509 q p) (ec75964_1196_1_534 q p f)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec75964_1196_1_538 q p f ec75964_1196_1_298 ec75964_1196_1_302 Bool.false Bool.true (ec75964_1196_1_538 q p f ec75964_1196_1_179 ec75964_1196_1_252 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec75964_1196_1_537 q p f) (ec75964_1196_1_514 q p) f ec75964_1196_1_101 ec75964_1196_1_108 (ec75964_1196_1_525 q p f ec75964_1196_1_4 (ec75964_1196_1_514 q p) (ec75964_1196_1_510 q p) (ec75964_1196_1_535 q p f)) (ec75964_1196_1_519 q p f ec75964_1196_1_24 f (ec75964_1196_1_509 q p) (ec75964_1196_1_534 q p f)) hlo) (ec75964_1196_1_343 q p f (ec75964_1196_1_517 q p) (ec75964_1196_1_514 q p) ec75964_1196_1_212 ec75964_1196_1_100 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec75964_1196_1_537 q p f) (ec75964_1196_1_505 q p) (ec75964_1196_1_507 q p) ec75964_1196_1_114 ec75964_1196_1_130 (ec75964_1196_1_525 q p f ec75964_1196_1_46 (ec75964_1196_1_505 q p) (ec75964_1196_1_282 q p f) (ec75964_1196_1_395 q p f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec75964_1196_1_537 q p f) (ec75964_1196_1_515 q p) ec75964_1196_1_130 (ec75964_1196_1_396 q p f))) (ec75964_1196_1_519 q p f ec75964_1196_1_4 (ec75964_1196_1_514 q p) (ec75964_1196_1_510 q p) (ec75964_1196_1_535 q p f)) (ec75964_1196_1_508 q p))) (ec75964_1196_1_484 q p f))))))))))) (@Eq.refl Bool Bool.true))

private theorem ec75964_1438_1_3 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B_ge q p

private theorem ec75964_1438_1_17 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), @Even Nat instAddNat n → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec75964_1438_1_7 q p) n)) (@LT.lt Real Real.instLT (ec75964_1438_1_7 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec75964_1438_1_7 q p) n)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec75964_1438_1_7 q p)

private theorem ec75964_1438_1_18 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec75964_1438_1_7 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec75964_1438_1_7 q p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec75964_1438_1_7 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec75964_1438_1_7 q p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec75964_1438_1_7 q p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec75964_1438_1_7 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec75964_1438_1_7 q p) → @LE.le Real Real.instLE (ec75964_1438_1_7 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec75964_1438_1_7 q p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec75964_1438_1_7 q p)

private theorem ec75964_1438_1_56 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec75964_1438_1_7 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec75964_1438_1_7 q p) ec75964_1438_1_21)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec75964_1438_1_7 q p) ec75964_1438_1_21)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec75964_1438_1_21 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec75964_1438_1_7 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec75964_1438_1_7 q p) → @LE.le Real Real.instLE (ec75964_1438_1_7 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec75964_1438_1_7 q p) ec75964_1438_1_21) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec75964_1438_1_18 q p ec75964_1438_1_21 (@Eq.refl Bool Bool.true)).2

private theorem ec75964_1438_1_75 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec75964_1438_1_69 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec75964_1438_1_69 q p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec75964_1438_1_69 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec75964_1438_1_69 q p))) (And (@LT.lt Real Real.instLT (ec75964_1438_1_69 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec75964_1438_1_69 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec75964_1438_1_69 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec75964_1438_1_69 q p))) (@LE.le Real Real.instLE (ec75964_1438_1_69 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec75964_1438_1_69 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec75964_1438_1_69 q p)

private theorem ec75964_1438_1_76 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec75964_1438_1_70 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec75964_1438_1_70 q p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec75964_1438_1_70 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec75964_1438_1_70 q p))) (And (@LT.lt Real Real.instLT (ec75964_1438_1_70 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec75964_1438_1_70 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec75964_1438_1_70 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec75964_1438_1_70 q p))) (@LE.le Real Real.instLE (ec75964_1438_1_70 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec75964_1438_1_70 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec75964_1438_1_70 q p)

private theorem ec75964_1438_1_78 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec75964_1438_1_70 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec75964_1438_1_70 q p))) (And (@LT.lt Real Real.instLT (ec75964_1438_1_70 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec75964_1438_1_70 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec75964_1438_1_70 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec75964_1438_1_70 q p))) (@LE.le Real Real.instLE (ec75964_1438_1_70 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec75964_1438_1_70 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec75964_1438_1_76 q p).2

private theorem ec75964_1438_1_87 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec75964_1438_1_64 ec75964_1438_1_21) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec75964_1438_1_21) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec75964_1438_1_21) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec75964_1438_1_64 ec75964_1438_1_21 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

private theorem ec75964_1438_1_91 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), And (@LE.le Real Real.instLE (ec75964_1438_1_16 h) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec75964_1438_1_80 q p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec75964_1438_1_16 h) (ec75964_1438_1_80 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec75964_1438_1_16 h) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec75964_1438_1_80 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec75964_1438_1_16 h) (ec75964_1438_1_80 q p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec75964_1438_1_16 h) → @LE.le Real Real.instLE (ec75964_1438_1_16 h) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec75964_1438_1_16 h) (ec75964_1438_1_80 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec75964_1438_1_80 q p) → @LE.le Real Real.instLE (ec75964_1438_1_80 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec75964_1438_1_16 h) (ec75964_1438_1_80 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec75964_1438_1_16 h) (ec75964_1438_1_80 q p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec75964_1438_1_16 h) (ec75964_1438_1_80 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec75964_1438_1_16 h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec75964_1438_1_80 q p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec75964_1438_1_16 h) (ec75964_1438_1_80 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec75964_1438_1_16 h) (ec75964_1438_1_80 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec75964_1438_1_16 h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec75964_1438_1_80 q p)))))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec75964_1438_1_16 h) (ec75964_1438_1_80 q p)).2.2.2.2.2.2

private theorem ec75964_1438_1_106 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec75964_1438_1_24 ec75964_1438_1_94 ec75964_1438_1_24 ec75964_1438_1_94 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec75964_1438_1_24 ec75964_1438_1_94

private theorem ec75964_1438_1_107 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec75964_1438_1_24 ec75964_1438_1_94 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec75964_1438_1_24 ec75964_1438_1_94) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec75964_1438_1_24 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec75964_1438_1_24 ec75964_1438_1_94

private theorem ec75964_1438_1_109 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec75964_1438_1_24 ec75964_1438_1_94 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec75964_1438_1_24 ec75964_1438_1_94) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec75964_1438_1_24 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec75964_1438_1_24 ec75964_1438_1_94

private theorem ec75964_1438_1_135 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec75964_1438_1_22 ec75964_1438_1_128 ec75964_1438_1_22 ec75964_1438_1_128 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40004) ec75964_1438_1_22 ec75964_1438_1_128

private theorem ec75964_1438_1_136 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec75964_1438_1_22 ec75964_1438_1_128 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec75964_1438_1_22 ec75964_1438_1_128) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec75964_1438_1_22 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40004) ec75964_1438_1_22 ec75964_1438_1_128

private theorem ec75964_1438_1_137 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec75964_1438_1_22 ec75964_1438_1_128 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec75964_1438_1_22 ec75964_1438_1_128) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec75964_1438_1_22 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40004) ec75964_1438_1_22 ec75964_1438_1_128

private theorem ec75964_1438_1_177 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec75964_1438_1_24 ec75964_1438_1_94 ec75964_1438_1_1 ec75964_1438_1_51 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec75964_1438_1_24 ec75964_1438_1_94 ec75964_1438_1_1 ec75964_1438_1_66 ec75964_1438_1_51 ec75964_1438_1_106

private theorem ec75964_1438_1_195 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec75964_1438_1_22 ec75964_1438_1_128 ec75964_1438_1_8 ec75964_1438_1_49 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40004) ec75964_1438_1_22 ec75964_1438_1_128 ec75964_1438_1_8 ec75964_1438_1_97 ec75964_1438_1_49 ec75964_1438_1_135

private theorem ec75964_1438_1_226 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32432) ec75964_1438_1_98 (ec75964_1438_1_225 q p h) ec75964_1438_1_98 (ec75964_1438_1_225 q p h) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 32432) ec75964_1438_1_98 (ec75964_1438_1_225 q p h)

private theorem ec75964_1438_1_228 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32432) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32432) ec75964_1438_1_98 (ec75964_1438_1_225 q p h) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32432) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32432) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32432) ec75964_1438_1_98 (ec75964_1438_1_225 q p h)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec75964_1438_1_98 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 32432) ec75964_1438_1_98 (ec75964_1438_1_225 q p h)

private theorem ec75964_1438_1_229 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32432) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32432) ec75964_1438_1_98 (ec75964_1438_1_225 q p h) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32432) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32432) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32432) ec75964_1438_1_98 (ec75964_1438_1_225 q p h)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec75964_1438_1_98 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 32432) ec75964_1438_1_98 (ec75964_1438_1_225 q p h)

private theorem ec75964_1438_1_230 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32432) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32432) ec75964_1438_1_98 (ec75964_1438_1_225 q p h) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32432) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32432) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32432) ec75964_1438_1_98 (ec75964_1438_1_225 q p h) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 32432) ec75964_1438_1_98 (ec75964_1438_1_225 q p h)

private theorem ec75964_1438_1_231 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1438_1_227 q p h) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1438_1_227 q p h) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec75964_1438_1_227 q p h)

private theorem ec75964_1438_1_232 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1438_1_227 q p h) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1438_1_227 q p h) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec75964_1438_1_227 q p h)

private theorem ec75964_1438_1_233 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1438_1_227 q p h) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1438_1_227 q p h) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec75964_1438_1_227 q p h)

private theorem ec75964_1438_1_234 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1438_1_227 q p h) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1438_1_227 q p h) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1438_1_227 q p h) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec75964_1438_1_227 q p h)

private theorem ec75964_1438_1_235 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec75964_1438_1_227 q p h)

private theorem ec75964_1438_1_236 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec75964_1438_1_227 q p h)

private theorem ec75964_1438_1_237 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1438_1_227 q p h) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1438_1_227 q p h) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec75964_1438_1_227 q p h)

private theorem ec75964_1438_1_238 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1438_1_227 q p h) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1438_1_227 q p h) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec75964_1438_1_227 q p h)

private theorem ec75964_1438_1_239 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1438_1_227 q p h) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1438_1_227 q p h) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec75964_1438_1_227 q p h)

private theorem ec75964_1438_1_242 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec75964_1438_1_28 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec75964_1438_1_66 (ec75964_1438_1_28 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec75964_1438_1_24 ec75964_1438_1_94 (Nat.add ec75964_1438_1_52 ec75964_1438_1_65) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec75964_1438_1_66 (nat_lit 0) (ec75964_1438_1_26 ec75964_1438_1_1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec75964_1438_1_108) (ec75964_1438_1_109 ec75964_1438_1_1 ec75964_1438_1_66 ec75964_1438_1_51 ec75964_1438_1_106) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec75964_1438_1_108 ec75964_1438_1_52 ec75964_1438_1_65 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec75964_1438_1_108 ec75964_1438_1_48 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec75964_1438_1_108 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec75964_1438_1_30 (nat_lit 0) ec75964_1438_1_34 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec75964_1438_1_108) (ec75964_1438_1_107 (nat_lit 1) ec75964_1438_1_30 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec75964_1438_1_177) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec75964_1438_1_108 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec75964_1438_1_30) ec75964_1438_1_66 ec75964_1438_1_43 ec75964_1438_1_46 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec75964_1438_1_108 ec75964_1438_1_30 ec75964_1438_1_37 (nat_lit 2) (ec75964_1438_1_109 (nat_lit 1) ec75964_1438_1_30 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec75964_1438_1_177)) (ec75964_1438_1_107 ec75964_1438_1_1 ec75964_1438_1_66 ec75964_1438_1_51 ec75964_1438_1_106) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec75964_1438_1_66 ec75964_1438_1_30 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (ec75964_1438_1_10 q p) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k_ge q p))

private theorem ec75964_1438_1_244 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec75964_1438_1_97 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40004) ec75964_1438_1_22 ec75964_1438_1_128 (Nat.add ec75964_1438_1_54 ec75964_1438_1_62) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec75964_1438_1_97 (nat_lit 0) (ec75964_1438_1_29 ec75964_1438_1_8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec75964_1438_1_138) (ec75964_1438_1_136 ec75964_1438_1_8 ec75964_1438_1_97 ec75964_1438_1_49 ec75964_1438_1_135) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec75964_1438_1_138 ec75964_1438_1_54 ec75964_1438_1_62 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec75964_1438_1_138 ec75964_1438_1_41 Bool.true (nat_lit 9999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec75964_1438_1_138 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec75964_1438_1_30 (nat_lit 0) ec75964_1438_1_33 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec75964_1438_1_138) (ec75964_1438_1_137 (nat_lit 1) ec75964_1438_1_30 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec75964_1438_1_195) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec75964_1438_1_138 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) ec75964_1438_1_30) ec75964_1438_1_97 ec75964_1438_1_42 ec75964_1438_1_47 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec75964_1438_1_138 ec75964_1438_1_30 ec75964_1438_1_36 (nat_lit 10000) (ec75964_1438_1_136 (nat_lit 1) ec75964_1438_1_30 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec75964_1438_1_195)) (ec75964_1438_1_137 ec75964_1438_1_8 ec75964_1438_1_97 ec75964_1438_1_49 ec75964_1438_1_135) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec75964_1438_1_97 ec75964_1438_1_30 Bool.false (nat_lit 10000) (nat_lit 0) ec75964_1438_1_87)))

private theorem ec75964_1438_1_245 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32432) ec75964_1438_1_98 (ec75964_1438_1_225 q p h) ec75964_1438_1_95 (ec75964_1438_1_223 q p h) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_230 q p h ec75964_1438_1_95 ec75964_1438_1_13 (ec75964_1438_1_223 q p h) (ec75964_1438_1_226 q p h)

private theorem ec75964_1438_1_246 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32432) ec75964_1438_1_98 (ec75964_1438_1_225 q p h) ec75964_1438_1_92 (ec75964_1438_1_221 q p h) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_230 q p h ec75964_1438_1_92 (ec75964_1438_1_79 q p) (ec75964_1438_1_221 q p h) (ec75964_1438_1_245 q p h)

private theorem ec75964_1438_1_247 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32432) ec75964_1438_1_98 (ec75964_1438_1_225 q p h) ec75964_1438_1_89 (ec75964_1438_1_220 q p h) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_230 q p h ec75964_1438_1_89 (ec75964_1438_1_67 q p) (ec75964_1438_1_220 q p h) (ec75964_1438_1_246 q p h)

private theorem ec75964_1438_1_248 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32432) ec75964_1438_1_98 (ec75964_1438_1_225 q p h) ec75964_1438_1_88 (ec75964_1438_1_219 q p h) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_230 q p h ec75964_1438_1_88 (ec75964_1438_1_39 q p) (ec75964_1438_1_219 q p h) (ec75964_1438_1_247 q p h)

private theorem ec75964_1438_1_249 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32432) ec75964_1438_1_98 (ec75964_1438_1_225 q p h) ec75964_1438_1_86 (ec75964_1438_1_215 q p h) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_230 q p h ec75964_1438_1_86 ec75964_1438_1_100 (ec75964_1438_1_215 q p h) (ec75964_1438_1_248 q p h)

private theorem ec75964_1438_1_250 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32432) ec75964_1438_1_98 (ec75964_1438_1_225 q p h) ec75964_1438_1_85 (ec75964_1438_1_214 q p h) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_230 q p h ec75964_1438_1_85 (ec75964_1438_1_74 q p) (ec75964_1438_1_214 q p h) (ec75964_1438_1_249 q p h)

private theorem ec75964_1438_1_251 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32432) ec75964_1438_1_98 (ec75964_1438_1_225 q p h) ec75964_1438_1_82 (ec75964_1438_1_212 q p h) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_230 q p h ec75964_1438_1_82 (ec75964_1438_1_20 q p) (ec75964_1438_1_212 q p h) (ec75964_1438_1_250 q p h)

private theorem ec75964_1438_1_252 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32432) ec75964_1438_1_98 (ec75964_1438_1_225 q p h)) (ec75964_1438_1_20 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec75964_1438_1_98 ec75964_1438_1_82) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_228 q p h ec75964_1438_1_82 (ec75964_1438_1_20 q p) (ec75964_1438_1_212 q p h) (ec75964_1438_1_250 q p h)

private theorem ec75964_1438_1_253 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32432) ec75964_1438_1_98 (ec75964_1438_1_225 q p h) ec75964_1438_1_72 (ec75964_1438_1_208 q p h) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_230 q p h ec75964_1438_1_72 (ec75964_1438_1_83 q p) (ec75964_1438_1_208 q p h) (ec75964_1438_1_251 q p h)

private theorem ec75964_1438_1_254 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1438_1_227 q p h) (ec75964_1438_1_74 q p) ec75964_1438_1_146 → @Eq Real (ec75964_1438_1_74 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec75964_1438_1_20 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_143 ec75964_1438_1_146) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_239 q p h (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec75964_1438_1_20 q p)) (ec75964_1438_1_74 q p) ec75964_1438_1_143 ec75964_1438_1_146 (ec75964_1438_1_237 q p h (ec75964_1438_1_20 q p) ec75964_1438_1_141 (nat_lit 8) (ec75964_1438_1_229 q p h ec75964_1438_1_82 (ec75964_1438_1_20 q p) (ec75964_1438_1_212 q p h) (ec75964_1438_1_250 q p h)))

private theorem ec75964_1438_1_255 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.mul (Nat.succ (nat_lit 191)) ec75964_1438_1_190) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_236 q p h ec75964_1438_1_190 Bool.false (nat_lit 191) (ec75964_1438_1_239 q p h ec75964_1438_1_13 ec75964_1438_1_100 ec75964_1438_1_156 ec75964_1438_1_148 (ec75964_1438_1_229 q p h ec75964_1438_1_95 ec75964_1438_1_13 (ec75964_1438_1_223 q p h) (ec75964_1438_1_226 q p h)) (ec75964_1438_1_228 q p h ec75964_1438_1_86 ec75964_1438_1_100 (ec75964_1438_1_215 q p h) (ec75964_1438_1_248 q p h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec75964_1438_1_97 Bool.false (nat_lit 10000) (nat_lit 1) ec75964_1438_1_87))

private theorem ec75964_1438_1_256 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1438_1_227 q p h) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec75964_1438_1_74 q p)) ec75964_1438_1_144 → @Eq Real (ec75964_1438_1_83 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec75964_1438_1_74 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_140 ec75964_1438_1_144) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_233 q p h (ec75964_1438_1_83 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec75964_1438_1_74 q p)) ec75964_1438_1_140 ec75964_1438_1_144 (ec75964_1438_1_229 q p h ec75964_1438_1_72 (ec75964_1438_1_83 q p) (ec75964_1438_1_208 q p h) (ec75964_1438_1_251 q p h))

private theorem ec75964_1438_1_257 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32432) ec75964_1438_1_98 (ec75964_1438_1_225 q p h)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec75964_1438_1_27 h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec75964_1438_1_98 ec75964_1438_1_63) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_229 q p h ec75964_1438_1_63 (ec75964_1438_1_27 h) (ec75964_1438_1_204 q p h) (ec75964_1438_1_253 q p h)

private theorem ec75964_1438_1_258 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32432) ec75964_1438_1_98 (ec75964_1438_1_225 q p h)) (ec75964_1438_1_27 h) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec75964_1438_1_98 ec75964_1438_1_63) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_228 q p h ec75964_1438_1_63 (ec75964_1438_1_27 h) (ec75964_1438_1_204 q p h) (ec75964_1438_1_253 q p h)

private theorem ec75964_1438_1_259 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32432) ec75964_1438_1_98 (ec75964_1438_1_225 q p h) ec75964_1438_1_63 (ec75964_1438_1_204 q p h) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_230 q p h ec75964_1438_1_63 (ec75964_1438_1_27 h) (ec75964_1438_1_204 q p h) (ec75964_1438_1_253 q p h)

private theorem ec75964_1438_1_260 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1438_1_227 q p h) (ec75964_1438_1_83 q p) ec75964_1438_1_139 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1438_1_227 q p h) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec75964_1438_1_27 h) (ec75964_1438_1_83 q p)) (Nat.add ec75964_1438_1_133 ec75964_1438_1_139) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_234 q p h (ec75964_1438_1_27 h) (ec75964_1438_1_83 q p) ec75964_1438_1_133 ec75964_1438_1_139 (ec75964_1438_1_258 q p h)

private theorem ec75964_1438_1_261 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1438_1_227 q p h) (ec75964_1438_1_67 q p) ec75964_1438_1_152 → @LE.le Real Real.instLE (ec75964_1438_1_27 h) (ec75964_1438_1_67 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_134 ec75964_1438_1_152) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_238 q p h (ec75964_1438_1_27 h) (ec75964_1438_1_67 q p) ec75964_1438_1_134 ec75964_1438_1_152 (ec75964_1438_1_257 q p h)

private theorem ec75964_1438_1_262 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32432) ec75964_1438_1_98 (ec75964_1438_1_225 q p h) ec75964_1438_1_60 (ec75964_1438_1_197 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_230 q p h ec75964_1438_1_60 (ec75964_1438_1_96 q p h) (ec75964_1438_1_197 q p) (ec75964_1438_1_259 q p h)

private theorem ec75964_1438_1_263 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32432) ec75964_1438_1_98 (ec75964_1438_1_225 q p h)) (ec75964_1438_1_96 q p h) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec75964_1438_1_98 ec75964_1438_1_60) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_228 q p h ec75964_1438_1_60 (ec75964_1438_1_96 q p h) (ec75964_1438_1_197 q p) (ec75964_1438_1_259 q p h)

private theorem ec75964_1438_1_264 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32432) ec75964_1438_1_98 (ec75964_1438_1_225 q p h)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec75964_1438_1_96 q p h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec75964_1438_1_98 ec75964_1438_1_60) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_229 q p h ec75964_1438_1_60 (ec75964_1438_1_96 q p h) (ec75964_1438_1_197 q p) (ec75964_1438_1_259 q p h)

private theorem ec75964_1438_1_265 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32432) ec75964_1438_1_98 (ec75964_1438_1_225 q p h)) (ec75964_1438_1_77 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec75964_1438_1_98 ec75964_1438_1_58) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_228 q p h ec75964_1438_1_58 (ec75964_1438_1_77 q p) (ec75964_1438_1_189 q p) (ec75964_1438_1_262 q p h)

private theorem ec75964_1438_1_266 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32432) ec75964_1438_1_98 (ec75964_1438_1_225 q p h)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec75964_1438_1_77 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec75964_1438_1_98 ec75964_1438_1_58) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_229 q p h ec75964_1438_1_58 (ec75964_1438_1_77 q p) (ec75964_1438_1_189 q p) (ec75964_1438_1_262 q p h)

private theorem ec75964_1438_1_267 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32432) ec75964_1438_1_98 (ec75964_1438_1_225 q p h) ec75964_1438_1_58 (ec75964_1438_1_189 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_230 q p h ec75964_1438_1_58 (ec75964_1438_1_77 q p) (ec75964_1438_1_189 q p) (ec75964_1438_1_262 q p h)

private theorem ec75964_1438_1_268 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1438_1_227 q p h) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec75964_1438_1_27 h) (ec75964_1438_1_83 q p)) ec75964_1438_1_176 → @Eq Real (ec75964_1438_1_96 q p h) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec75964_1438_1_27 h) (ec75964_1438_1_83 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_132 ec75964_1438_1_176) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_233 q p h (ec75964_1438_1_96 q p h) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec75964_1438_1_27 h) (ec75964_1438_1_83 q p)) ec75964_1438_1_132 ec75964_1438_1_176 (ec75964_1438_1_264 q p h)

private theorem ec75964_1438_1_269 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1438_1_227 q p h) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec75964_1438_1_77 q p))) ec75964_1438_1_130 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec75964_1438_1_227 q p h) (ec75964_1438_1_77 q p) ec75964_1438_1_130 (ec75964_1438_1_265 q p h)

private theorem ec75964_1438_1_270 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32432) ec75964_1438_1_98 (ec75964_1438_1_225 q p h)) (ec75964_1438_1_84 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec75964_1438_1_98 ec75964_1438_1_55) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_228 q p h ec75964_1438_1_55 (ec75964_1438_1_84 q p) ec75964_1438_1_164 (ec75964_1438_1_267 q p h)

private theorem ec75964_1438_1_271 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32432) ec75964_1438_1_98 (ec75964_1438_1_225 q p h)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec75964_1438_1_84 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec75964_1438_1_98 ec75964_1438_1_55) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_229 q p h ec75964_1438_1_55 (ec75964_1438_1_84 q p) ec75964_1438_1_164 (ec75964_1438_1_267 q p h)

private theorem ec75964_1438_1_272 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32432) ec75964_1438_1_98 (ec75964_1438_1_225 q p h) ec75964_1438_1_55 ec75964_1438_1_164 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_230 q p h ec75964_1438_1_55 (ec75964_1438_1_84 q p) ec75964_1438_1_164 (ec75964_1438_1_267 q p h)

private theorem ec75964_1438_1_273 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1438_1_227 q p h) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec75964_1438_1_20 q p)) ec75964_1438_1_145 → @Eq Real (ec75964_1438_1_77 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec75964_1438_1_20 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_129 ec75964_1438_1_145) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_233 q p h (ec75964_1438_1_77 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec75964_1438_1_20 q p)) ec75964_1438_1_129 ec75964_1438_1_145 (ec75964_1438_1_266 q p h)

private theorem ec75964_1438_1_274 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32432) ec75964_1438_1_98 (ec75964_1438_1_225 q p h)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec75964_1438_1_15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec75964_1438_1_98 ec75964_1438_1_50) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_229 q p h ec75964_1438_1_50 ec75964_1438_1_15 ec75964_1438_1_157 (ec75964_1438_1_272 q p h)

private theorem ec75964_1438_1_275 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32432) ec75964_1438_1_98 (ec75964_1438_1_225 q p h) ec75964_1438_1_50 ec75964_1438_1_157 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_230 q p h ec75964_1438_1_50 ec75964_1438_1_15 ec75964_1438_1_157 (ec75964_1438_1_272 q p h)

private theorem ec75964_1438_1_276 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32432) ec75964_1438_1_98 (ec75964_1438_1_225 q p h)) ec75964_1438_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec75964_1438_1_98 ec75964_1438_1_50) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_228 q p h ec75964_1438_1_50 ec75964_1438_1_15 ec75964_1438_1_157 (ec75964_1438_1_272 q p h)

private theorem ec75964_1438_1_277 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1438_1_227 q p h) (ec75964_1438_1_84 q p) ec75964_1438_1_126 → @Eq Real (ec75964_1438_1_84 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec75964_1438_1_77 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_130 ec75964_1438_1_126) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_239 q p h (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec75964_1438_1_77 q p)) (ec75964_1438_1_84 q p) ec75964_1438_1_130 ec75964_1438_1_126 (ec75964_1438_1_269 q p h)

private theorem ec75964_1438_1_278 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1438_1_227 q p h) (ec75964_1438_1_96 q p h) ec75964_1438_1_131 → @LT.lt Real Real.instLT (ec75964_1438_1_84 q p) (ec75964_1438_1_96 q p h) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_127 ec75964_1438_1_131) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_231 q p h (ec75964_1438_1_84 q p) (ec75964_1438_1_96 q p h) ec75964_1438_1_127 ec75964_1438_1_131 (ec75964_1438_1_271 q p h)

private theorem ec75964_1438_1_279 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1438_1_227 q p h) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec75964_1438_1_15) (Nat.mul (nat_lit 256) ec75964_1438_1_123) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_232 q p h ec75964_1438_1_15 ec75964_1438_1_123 (nat_lit 256) (ec75964_1438_1_276 q p h)

private theorem ec75964_1438_1_280 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1438_1_227 q p h) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec75964_1438_1_15)) (Nat.mul (nat_lit 4) ec75964_1438_1_122) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_237 q p h ec75964_1438_1_15 ec75964_1438_1_122 (nat_lit 4) (ec75964_1438_1_274 q p h)

private theorem ec75964_1438_1_281 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32432) ec75964_1438_1_98 (ec75964_1438_1_225 q p h) ec75964_1438_1_45 ec75964_1438_1_113 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_230 q p h ec75964_1438_1_45 ec75964_1438_1_71 ec75964_1438_1_113 (ec75964_1438_1_275 q p h)

private theorem ec75964_1438_1_282 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32432) ec75964_1438_1_98 (ec75964_1438_1_225 q p h)) ec75964_1438_1_71 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec75964_1438_1_98 ec75964_1438_1_45) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_228 q p h ec75964_1438_1_45 ec75964_1438_1_71 ec75964_1438_1_113 (ec75964_1438_1_275 q p h)

private theorem ec75964_1438_1_283 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32432) ec75964_1438_1_98 (ec75964_1438_1_225 q p h)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec75964_1438_1_71) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec75964_1438_1_98 ec75964_1438_1_45) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_229 q p h ec75964_1438_1_45 ec75964_1438_1_71 ec75964_1438_1_113 (ec75964_1438_1_275 q p h)

private theorem ec75964_1438_1_284 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), @LE.le Real Real.instLE (ec75964_1438_1_39 q p) (ec75964_1438_1_20 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_149 ec75964_1438_1_142) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_238 q p h (ec75964_1438_1_39 q p) (ec75964_1438_1_20 q p) ec75964_1438_1_149 ec75964_1438_1_142 (ec75964_1438_1_229 q p h ec75964_1438_1_88 (ec75964_1438_1_39 q p) (ec75964_1438_1_219 q p h) (ec75964_1438_1_247 q p h)) (ec75964_1438_1_252 q p h)

private theorem ec75964_1438_1_285 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32432) ec75964_1438_1_98 (ec75964_1438_1_225 q p h)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec75964_1438_1_12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec75964_1438_1_98 ec75964_1438_1_38) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_229 q p h ec75964_1438_1_38 ec75964_1438_1_12 ec75964_1438_1_90 (ec75964_1438_1_281 q p h)

private theorem ec75964_1438_1_286 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32432) ec75964_1438_1_98 (ec75964_1438_1_225 q p h) ec75964_1438_1_38 ec75964_1438_1_90 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_230 q p h ec75964_1438_1_38 ec75964_1438_1_12 ec75964_1438_1_90 (ec75964_1438_1_281 q p h)

private theorem ec75964_1438_1_287 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32432) ec75964_1438_1_98 (ec75964_1438_1_225 q p h)) ec75964_1438_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec75964_1438_1_98 ec75964_1438_1_38) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_228 q p h ec75964_1438_1_38 ec75964_1438_1_12 ec75964_1438_1_90 (ec75964_1438_1_281 q p h)

private theorem ec75964_1438_1_288 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1438_1_227 q p h) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec75964_1438_1_71)) (Nat.mul (nat_lit 594) ec75964_1438_1_119) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_237 q p h ec75964_1438_1_71 ec75964_1438_1_119 (nat_lit 594) (ec75964_1438_1_283 q p h)

private theorem ec75964_1438_1_289 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1438_1_227 q p h) ec75964_1438_1_12 ec75964_1438_1_114 → @Eq Real ec75964_1438_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec75964_1438_1_15) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_125 ec75964_1438_1_114) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_239 q p h (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec75964_1438_1_15) ec75964_1438_1_12 ec75964_1438_1_125 ec75964_1438_1_114 (ec75964_1438_1_280 q p h)

private theorem ec75964_1438_1_290 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1438_1_227 q p h) ec75964_1438_1_11 ec75964_1438_1_110 → @Eq Real ec75964_1438_1_11 ec75964_1438_1_71 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_119 ec75964_1438_1_110) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_239 q p h ec75964_1438_1_71 ec75964_1438_1_11 ec75964_1438_1_119 ec75964_1438_1_110 (ec75964_1438_1_283 q p h)

private theorem ec75964_1438_1_291 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), @LE.le Real Real.instLE (ec75964_1438_1_27 h) (ec75964_1438_1_67 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_134 ec75964_1438_1_152) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_261 q p h (ec75964_1438_1_228 q p h ec75964_1438_1_89 (ec75964_1438_1_67 q p) (ec75964_1438_1_220 q p h) (ec75964_1438_1_246 q p h))

private theorem ec75964_1438_1_292 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32432) ec75964_1438_1_98 (ec75964_1438_1_225 q p h) ec75964_1438_1_23 ec75964_1438_1_68 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_230 q p h ec75964_1438_1_23 ec75964_1438_1_11 ec75964_1438_1_68 (ec75964_1438_1_286 q p h)

private theorem ec75964_1438_1_293 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32432) ec75964_1438_1_98 (ec75964_1438_1_225 q p h)) ec75964_1438_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec75964_1438_1_98 ec75964_1438_1_23) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_228 q p h ec75964_1438_1_23 ec75964_1438_1_11 ec75964_1438_1_68 (ec75964_1438_1_286 q p h)

private theorem ec75964_1438_1_294 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32432) ec75964_1438_1_98 (ec75964_1438_1_225 q p h)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec75964_1438_1_11) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec75964_1438_1_98 ec75964_1438_1_23) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_229 q p h ec75964_1438_1_23 ec75964_1438_1_11 ec75964_1438_1_68 (ec75964_1438_1_286 q p h)

private theorem ec75964_1438_1_295 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1438_1_227 q p h) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec75964_1438_1_15) ec75964_1438_1_124 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec75964_1438_1_71) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec75964_1438_1_15) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_121 ec75964_1438_1_124) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_238 q p h (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec75964_1438_1_71) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec75964_1438_1_15) ec75964_1438_1_121 ec75964_1438_1_124 (ec75964_1438_1_288 q p h)

private theorem ec75964_1438_1_296 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), @LE.le Real Real.instLE ec75964_1438_1_100 (ec75964_1438_1_20 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_147 ec75964_1438_1_142) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_238 q p h ec75964_1438_1_100 (ec75964_1438_1_20 q p) ec75964_1438_1_147 ec75964_1438_1_142 (ec75964_1438_1_229 q p h ec75964_1438_1_86 ec75964_1438_1_100 (ec75964_1438_1_215 q p h) (ec75964_1438_1_248 q p h)) (ec75964_1438_1_252 q p h)

private theorem ec75964_1438_1_297 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_149 ec75964_1438_1_142) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_284 q p h (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec75964_1438_1_28 q p) (ec75964_1438_1_7 q p) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k_le q p) (ec75964_1438_1_242 q p))

private theorem ec75964_1438_1_298 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32432) ec75964_1438_1_98 (ec75964_1438_1_225 q p h)) ec75964_1438_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec75964_1438_1_98 ec75964_1438_1_2) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_228 q p h ec75964_1438_1_2 ec75964_1438_1_30 ec75964_1438_1_44 (ec75964_1438_1_292 q p h)

private theorem ec75964_1438_1_299 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32432) ec75964_1438_1_98 (ec75964_1438_1_225 q p h) ec75964_1438_1_2 ec75964_1438_1_44 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_230 q p h ec75964_1438_1_2 ec75964_1438_1_30 ec75964_1438_1_44 (ec75964_1438_1_292 q p h)

private theorem ec75964_1438_1_300 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32432) ec75964_1438_1_98 (ec75964_1438_1_225 q p h)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec75964_1438_1_30) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec75964_1438_1_98 ec75964_1438_1_2) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_229 q p h ec75964_1438_1_2 ec75964_1438_1_30 ec75964_1438_1_44 (ec75964_1438_1_292 q p h)

private theorem ec75964_1438_1_301 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1438_1_227 q p h) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec75964_1438_1_11) (Nat.mul (nat_lit 2) ec75964_1438_1_110) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_232 q p h ec75964_1438_1_11 ec75964_1438_1_110 (nat_lit 2) (ec75964_1438_1_293 q p h)

private theorem ec75964_1438_1_302 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1438_1_227 q p h) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec75964_1438_1_11)) (Nat.mul (nat_lit 4) ec75964_1438_1_112) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_237 q p h ec75964_1438_1_11 ec75964_1438_1_112 (nat_lit 4) (ec75964_1438_1_294 q p h)

private theorem ec75964_1438_1_303 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.mul (Nat.succ (nat_lit 63)) ec75964_1438_1_184) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_236 q p h ec75964_1438_1_184 Bool.false (nat_lit 63) (ec75964_1438_1_297 q p h)

private theorem ec75964_1438_1_304 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32432) ec75964_1438_1_98 (ec75964_1438_1_225 q p h)) ec75964_1438_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec75964_1438_1_98 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_228 q p h (nat_lit 1) ec75964_1438_1_14 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32432)) (ec75964_1438_1_299 q p h)

private theorem ec75964_1438_1_305 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32432) ec75964_1438_1_98 (ec75964_1438_1_225 q p h)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec75964_1438_1_14) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec75964_1438_1_98 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_229 q p h (nat_lit 1) ec75964_1438_1_14 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32432)) (ec75964_1438_1_299 q p h)

private theorem ec75964_1438_1_306 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1438_1_227 q p h) ec75964_1438_1_71 ec75964_1438_1_120 → @Eq Real ec75964_1438_1_71 ec75964_1438_1_30 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_105 ec75964_1438_1_120) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_239 q p h ec75964_1438_1_30 ec75964_1438_1_71 ec75964_1438_1_105 ec75964_1438_1_120 (ec75964_1438_1_300 q p h)

private theorem ec75964_1438_1_307 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1438_1_227 q p h) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec75964_1438_1_12) ec75964_1438_1_116 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1438_1_227 q p h) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec75964_1438_1_32 ec75964_1438_1_12)) (Nat.add ec75964_1438_1_115 ec75964_1438_1_116) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec75964_1438_1_227 q p h) ec75964_1438_1_32 ec75964_1438_1_12 ec75964_1438_1_115 ec75964_1438_1_116 (ec75964_1438_1_302 q p h)

private theorem ec75964_1438_1_308 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_147 ec75964_1438_1_142) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_296 q p h (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec75964_1438_1_97 (ec75964_1438_1_7 q p) (ec75964_1438_1_3 q p) ec75964_1438_1_244)

private theorem ec75964_1438_1_309 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) ec75964_1438_1_118 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_188 ec75964_1438_1_118) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_235 q p h ec75964_1438_1_188 ec75964_1438_1_118 Bool.false Bool.true (ec75964_1438_1_303 q p h)

private theorem ec75964_1438_1_310 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), @Eq Real (ec75964_1438_1_74 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec75964_1438_1_20 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_143 ec75964_1438_1_146) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_254 q p h (ec75964_1438_1_228 q p h ec75964_1438_1_85 (ec75964_1438_1_74 q p) (ec75964_1438_1_214 q p h) (ec75964_1438_1_249 q p h))

private theorem ec75964_1438_1_311 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_143 ec75964_1438_1_146) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_310 q p h (ec75964_1438_1_18 q p ec75964_1438_1_19 (@Eq.refl Bool Bool.true)).2.2.1

private theorem ec75964_1438_1_312 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec75964_1438_1_30 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add (nat_lit 0) ec75964_1438_1_104) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_231 q p h OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec75964_1438_1_30 (nat_lit 0) ec75964_1438_1_104 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec75964_1438_1_227 q p h)) (ec75964_1438_1_298 q p h)

private theorem ec75964_1438_1_313 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add (nat_lit 0) ec75964_1438_1_104) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_312 q p h OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec75964_1438_1_314 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1438_1_227 q p h) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec75964_1438_1_11) ec75964_1438_1_117 → @Eq Real ec75964_1438_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec75964_1438_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_102 ec75964_1438_1_117) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_233 q p h ec75964_1438_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec75964_1438_1_11) ec75964_1438_1_102 ec75964_1438_1_117 (ec75964_1438_1_305 q p h)

private theorem ec75964_1438_1_315 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), @Eq Real (ec75964_1438_1_83 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec75964_1438_1_74 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_140 ec75964_1438_1_144) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_256 q p h (ec75964_1438_1_229 q p h ec75964_1438_1_85 (ec75964_1438_1_74 q p) (ec75964_1438_1_214 q p h) (ec75964_1438_1_249 q p h))

private theorem ec75964_1438_1_316 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_140 ec75964_1438_1_144) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_315 q p h (ec75964_1438_1_75 q p).1

private theorem ec75964_1438_1_317 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.mul (Nat.succ (nat_lit 191)) ec75964_1438_1_183) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_236 q p h ec75964_1438_1_183 Bool.false (nat_lit 191) (ec75964_1438_1_308 q p h)

private theorem ec75964_1438_1_318 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.mul (Nat.succ (nat_lit 63)) ec75964_1438_1_182) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_236 q p h ec75964_1438_1_182 Bool.false (nat_lit 63) (ec75964_1438_1_311 q p h)

private theorem ec75964_1438_1_319 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.mul (Nat.succ (nat_lit 2421)) ec75964_1438_1_111) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_236 q p h ec75964_1438_1_111 Bool.true (nat_lit 2421) (ec75964_1438_1_313 q p h)

private theorem ec75964_1438_1_320 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.mul (Nat.succ (nat_lit 63)) ec75964_1438_1_179) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_236 q p h ec75964_1438_1_179 Bool.false (nat_lit 63) (ec75964_1438_1_316 q p h)

private theorem ec75964_1438_1_321 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) ec75964_1438_1_202 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_186 ec75964_1438_1_202) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_235 q p h ec75964_1438_1_186 ec75964_1438_1_202 Bool.false Bool.false (ec75964_1438_1_317 q p h)

private theorem ec75964_1438_1_322 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) ec75964_1438_1_192 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_187 ec75964_1438_1_192) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_235 q p h ec75964_1438_1_187 ec75964_1438_1_192 Bool.false Bool.false (ec75964_1438_1_318 q p h)

private theorem ec75964_1438_1_323 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) ec75964_1438_1_210 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_180 ec75964_1438_1_210) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_235 q p h ec75964_1438_1_180 ec75964_1438_1_210 Bool.false Bool.false (ec75964_1438_1_320 q p h)

private theorem ec75964_1438_1_324 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1438_1_227 q p h) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec75964_1438_1_27 h) (ec75964_1438_1_83 q p)) (Nat.add ec75964_1438_1_133 ec75964_1438_1_139) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_260 q p h (ec75964_1438_1_228 q p h ec75964_1438_1_72 (ec75964_1438_1_83 q p) (ec75964_1438_1_208 q p h) (ec75964_1438_1_251 q p h))

private theorem ec75964_1438_1_325 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), @Eq Real (ec75964_1438_1_77 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec75964_1438_1_20 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_129 ec75964_1438_1_145) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_273 q p h (ec75964_1438_1_232 q p h (ec75964_1438_1_20 q p) ec75964_1438_1_142 (nat_lit 4) (ec75964_1438_1_252 q p h))

private theorem ec75964_1438_1_326 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_129 ec75964_1438_1_145) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_325 q p h (ec75964_1438_1_56 q p).2.1

private theorem ec75964_1438_1_327 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.mul (Nat.succ (nat_lit 63)) ec75964_1438_1_175) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_236 q p h ec75964_1438_1_175 Bool.false (nat_lit 63) (ec75964_1438_1_326 q p h)

private theorem ec75964_1438_1_328 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1438_1_227 q p h) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec75964_1438_1_39 q p) ec75964_1438_1_14) (Nat.add ec75964_1438_1_150 ec75964_1438_1_103) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_234 q p h (ec75964_1438_1_39 q p) ec75964_1438_1_14 ec75964_1438_1_150 ec75964_1438_1_103 (ec75964_1438_1_228 q p h ec75964_1438_1_88 (ec75964_1438_1_39 q p) (ec75964_1438_1_219 q p h) (ec75964_1438_1_247 q p h)) (ec75964_1438_1_304 q p h)

private theorem ec75964_1438_1_329 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), @LT.lt Real Real.instLT (ec75964_1438_1_84 q p) (ec75964_1438_1_96 q p h) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_127 ec75964_1438_1_131) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_278 q p h (ec75964_1438_1_263 q p h)

private theorem ec75964_1438_1_330 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), @Eq Real (ec75964_1438_1_84 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec75964_1438_1_77 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_130 ec75964_1438_1_126) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_277 q p h (ec75964_1438_1_270 q p h)

private theorem ec75964_1438_1_331 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_130 ec75964_1438_1_126) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_330 q p h (ec75964_1438_1_76 q p).1

private theorem ec75964_1438_1_332 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.mul (Nat.succ (nat_lit 63)) ec75964_1438_1_170) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_236 q p h ec75964_1438_1_170 Bool.false (nat_lit 63) (ec75964_1438_1_331 q p h)

private theorem ec75964_1438_1_333 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), @Eq Real (ec75964_1438_1_79 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec75964_1438_1_39 q p) ec75964_1438_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_154 ec75964_1438_1_172) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_233 q p h (ec75964_1438_1_79 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec75964_1438_1_39 q p) ec75964_1438_1_14) ec75964_1438_1_154 ec75964_1438_1_172 (ec75964_1438_1_229 q p h ec75964_1438_1_92 (ec75964_1438_1_79 q p) (ec75964_1438_1_221 q p h) (ec75964_1438_1_245 q p h)) (ec75964_1438_1_328 q p h)

private theorem ec75964_1438_1_334 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) ec75964_1438_1_178 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_173 ec75964_1438_1_178) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_235 q p h ec75964_1438_1_173 ec75964_1438_1_178 Bool.false Bool.false (ec75964_1438_1_332 q p h)

private theorem ec75964_1438_1_335 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_154 ec75964_1438_1_172) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_333 q p h ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec75964_1438_1_73 q p) (ec75964_1438_1_28 q p) Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec75964_1438_1_40 (ec75964_1438_1_28 q p) Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec75964_1438_1_21)) (@Eq.refl Bool Bool.true)).1 (ec75964_1438_1_242 q p))

private theorem ec75964_1438_1_336 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.mul (Nat.succ (nat_lit 63)) ec75964_1438_1_201) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_236 q p h ec75964_1438_1_201 Bool.false (nat_lit 63) (ec75964_1438_1_335 q p h)

private theorem ec75964_1438_1_337 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_187 ec75964_1438_1_192) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_322 q p h (ec75964_1438_1_255 q p h)

private theorem ec75964_1438_1_338 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), @Eq Real ec75964_1438_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec75964_1438_1_15) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_125 ec75964_1438_1_114) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_289 q p h (ec75964_1438_1_287 q p h)

private theorem ec75964_1438_1_339 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_125 ec75964_1438_1_114) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_338 q p h (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 625) (nat_lit 4) (nat_lit 5) (@Eq.refl Bool Bool.true))

private theorem ec75964_1438_1_340 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec75964_1438_1_71) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec75964_1438_1_15) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_121 ec75964_1438_1_124) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_295 q p h (ec75964_1438_1_279 q p h)

private theorem ec75964_1438_1_341 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_121 ec75964_1438_1_124) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_340 q p h (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)).1

private theorem ec75964_1438_1_342 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), @Eq Real ec75964_1438_1_11 ec75964_1438_1_71 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_119 ec75964_1438_1_110) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_290 q p h (ec75964_1438_1_293 q p h)

private theorem ec75964_1438_1_343 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_119 ec75964_1438_1_110) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_342 q p h (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

private theorem ec75964_1438_1_344 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.mul (Nat.succ (nat_lit 191)) ec75964_1438_1_166) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_236 q p h ec75964_1438_1_166 Bool.false (nat_lit 191) (ec75964_1438_1_339 q p h)

private theorem ec75964_1438_1_345 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.mul (Nat.succ (nat_lit 2)) ec75964_1438_1_168) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_236 q p h ec75964_1438_1_168 Bool.false (nat_lit 2) (ec75964_1438_1_341 q p h)

private theorem ec75964_1438_1_346 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), @Eq Real ec75964_1438_1_71 ec75964_1438_1_30 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_105 ec75964_1438_1_120) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_306 q p h (ec75964_1438_1_282 q p h)

private theorem ec75964_1438_1_347 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_105 ec75964_1438_1_120) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_346 q p h (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec75964_1438_1_71 ec75964_1438_1_30 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo)

private theorem ec75964_1438_1_348 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.mul (Nat.succ (nat_lit 639)) ec75964_1438_1_161) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_236 q p h ec75964_1438_1_161 Bool.false (nat_lit 639) (ec75964_1438_1_343 q p h)

private theorem ec75964_1438_1_349 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) ec75964_1438_1_169 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_167 ec75964_1438_1_169) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_235 q p h ec75964_1438_1_167 ec75964_1438_1_169 Bool.false Bool.false (ec75964_1438_1_344 q p h)

private theorem ec75964_1438_1_350 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1438_1_227 q p h) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec75964_1438_1_32 ec75964_1438_1_12)) (Nat.add ec75964_1438_1_115 ec75964_1438_1_116) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_307 q p h (ec75964_1438_1_285 q p h)

private theorem ec75964_1438_1_351 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.mul (Nat.succ (nat_lit 2421)) ec75964_1438_1_160) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_236 q p h ec75964_1438_1_160 Bool.false (nat_lit 2421) (ec75964_1438_1_347 q p h)

private theorem ec75964_1438_1_352 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) ec75964_1438_1_203 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_165 ec75964_1438_1_203) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_235 q p h ec75964_1438_1_165 ec75964_1438_1_203 Bool.false Bool.false (ec75964_1438_1_348 q p h)

private theorem ec75964_1438_1_353 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), @Eq Real (ec75964_1438_1_96 q p h) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec75964_1438_1_27 h) (ec75964_1438_1_83 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_132 ec75964_1438_1_176) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_268 q p h (ec75964_1438_1_324 q p h)

private theorem ec75964_1438_1_354 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_1438_1_227 q p h) ec75964_1438_1_13 ec75964_1438_1_155 → @Eq Real ec75964_1438_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec75964_1438_1_32 ec75964_1438_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_162 ec75964_1438_1_155) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_239 q p h (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec75964_1438_1_32 ec75964_1438_1_12) ec75964_1438_1_13 ec75964_1438_1_162 ec75964_1438_1_155 (ec75964_1438_1_350 q p h)

private theorem ec75964_1438_1_355 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) ec75964_1438_1_193 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_163 ec75964_1438_1_193) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_235 q p h ec75964_1438_1_163 ec75964_1438_1_193 Bool.false Bool.false (ec75964_1438_1_351 q p h)

private theorem ec75964_1438_1_356 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), @Eq Real ec75964_1438_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec75964_1438_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_102 ec75964_1438_1_117) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_314 q p h (ec75964_1438_1_301 q p h)

private theorem ec75964_1438_1_357 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_102 ec75964_1438_1_117) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_356 q p h (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 4) (nat_lit 2) (nat_lit 2) (@Eq.refl Bool Bool.true))

private theorem ec75964_1438_1_358 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), @Eq Real ec75964_1438_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec75964_1438_1_32 ec75964_1438_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_162 ec75964_1438_1_155) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_354 q p h (ec75964_1438_1_228 q p h ec75964_1438_1_95 ec75964_1438_1_13 (ec75964_1438_1_223 q p h) (ec75964_1438_1_226 q p h))

private theorem ec75964_1438_1_359 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.mul (Nat.succ (nat_lit 63)) ec75964_1438_1_158) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_236 q p h ec75964_1438_1_158 Bool.false (nat_lit 63) (ec75964_1438_1_357 q p h)

private theorem ec75964_1438_1_360 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_162 ec75964_1438_1_155) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_358 q p h (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true))

private theorem ec75964_1438_1_361 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.mul (Nat.succ (nat_lit 191)) ec75964_1438_1_194) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_236 q p h ec75964_1438_1_194 Bool.false (nat_lit 191) (ec75964_1438_1_360 q p h)

private theorem ec75964_1438_1_362 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_188 ec75964_1438_1_118) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_309 q p h (ec75964_1438_1_319 q p h)

private theorem ec75964_1438_1_363 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) ec75964_1438_1_159 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_196 ec75964_1438_1_159) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_235 q p h ec75964_1438_1_196 ec75964_1438_1_159 Bool.false Bool.false (ec75964_1438_1_361 q p h)

private theorem ec75964_1438_1_364 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) ec75964_1438_1_206 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_200 ec75964_1438_1_206) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_235 q p h ec75964_1438_1_200 ec75964_1438_1_206 Bool.true Bool.false (ec75964_1438_1_362 q p h)

private theorem ec75964_1438_1_365 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_163 ec75964_1438_1_193) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_355 q p h (ec75964_1438_1_236 q p h ec75964_1438_1_191 Bool.false (nat_lit 63) (ec75964_1438_1_233 q p h (ec75964_1438_1_67 q p) (ec75964_1438_1_79 q p) ec75964_1438_1_151 ec75964_1438_1_153 (ec75964_1438_1_229 q p h ec75964_1438_1_89 (ec75964_1438_1_67 q p) (ec75964_1438_1_220 q p h) (ec75964_1438_1_246 q p h)) (ec75964_1438_1_228 q p h ec75964_1438_1_92 (ec75964_1438_1_79 q p) (ec75964_1438_1_221 q p h) (ec75964_1438_1_245 q p h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec75964_1438_1_61 q p) (ec75964_1438_1_73 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul ec75964_1438_1_21 (ec75964_1438_1_10 q p)))))

private theorem ec75964_1438_1_366 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_186 ec75964_1438_1_202) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_321 q p h (ec75964_1438_1_336 q p h)

private theorem ec75964_1438_1_367 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_180 ec75964_1438_1_210) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_323 q p h (ec75964_1438_1_337 q p h)

private theorem ec75964_1438_1_368 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) ec75964_1438_1_218 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_213 ec75964_1438_1_218) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_235 q p h ec75964_1438_1_213 ec75964_1438_1_218 Bool.false Bool.true (ec75964_1438_1_366 q p h)

private theorem ec75964_1438_1_369 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_173 ec75964_1438_1_178) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_334 q p h (ec75964_1438_1_327 q p h)

private theorem ec75964_1438_1_370 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) ec75964_1438_1_216 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_205 ec75964_1438_1_216) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_235 q p h ec75964_1438_1_205 ec75964_1438_1_216 Bool.false Bool.false (ec75964_1438_1_369 q p h)

private theorem ec75964_1438_1_371 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_167 ec75964_1438_1_169) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_349 q p h (ec75964_1438_1_345 q p h)

private theorem ec75964_1438_1_372 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_196 ec75964_1438_1_159) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_363 q p h (ec75964_1438_1_359 q p h)

private theorem ec75964_1438_1_373 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) ec75964_1438_1_211 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_209 ec75964_1438_1_211) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_235 q p h ec75964_1438_1_209 ec75964_1438_1_211 Bool.false Bool.false (ec75964_1438_1_372 q p h)

private theorem ec75964_1438_1_374 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_200 ec75964_1438_1_206) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_364 q p h (ec75964_1438_1_365 q p h)

private theorem ec75964_1438_1_375 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) ec75964_1438_1_224 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_217 ec75964_1438_1_224) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_235 q p h ec75964_1438_1_217 ec75964_1438_1_224 Bool.true Bool.false (ec75964_1438_1_374 q p h)

private theorem ec75964_1438_1_376 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_165 ec75964_1438_1_203) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_352 q p h (ec75964_1438_1_371 q p h)

private theorem ec75964_1438_1_377 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_205 ec75964_1438_1_216) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_370 q p h (ec75964_1438_1_367 q p h)

private theorem ec75964_1438_1_378 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_209 ec75964_1438_1_211) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_373 q p h (ec75964_1438_1_376 q p h)

private theorem ec75964_1438_1_379 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) ec75964_1438_1_240 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_222 ec75964_1438_1_240) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_235 q p h ec75964_1438_1_222 ec75964_1438_1_240 Bool.false Bool.true (ec75964_1438_1_378 q p h)

private theorem ec75964_1438_1_380 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_217 ec75964_1438_1_224) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_375 q p h (ec75964_1438_1_377 q p h)

private theorem ec75964_1438_1_381 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) ec75964_1438_1_243 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add ec75964_1438_1_241 ec75964_1438_1_243) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_235 q p h ec75964_1438_1_241 ec75964_1438_1_243 Bool.true Bool.true (ec75964_1438_1_380 q p h)

private theorem ec75964_1438_1_382 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), @Even Nat instAddNat n → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec75964_1438_1_7 q p) n)) (@LT.lt Real Real.instLT (ec75964_1438_1_7 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec75964_1438_1_7 q p) n)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1438_1_17 q p

private theorem ec75964_1438_1_384 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec75964_1438_1_70 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec75964_1438_1_70 q p))) (And (@LT.lt Real Real.instLT (ec75964_1438_1_70 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec75964_1438_1_70 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec75964_1438_1_70 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec75964_1438_1_70 q p))) (@LE.le Real Real.instLE (ec75964_1438_1_70 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec75964_1438_1_70 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1438_1_78 q p

private theorem ec75964_1438_1_385 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), And (@LE.le Real Real.instLE (ec75964_1438_1_16 h) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec75964_1438_1_80 q p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec75964_1438_1_16 h) (ec75964_1438_1_80 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec75964_1438_1_16 h) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec75964_1438_1_80 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec75964_1438_1_16 h) (ec75964_1438_1_80 q p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec75964_1438_1_16 h) → @LE.le Real Real.instLE (ec75964_1438_1_16 h) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec75964_1438_1_16 h) (ec75964_1438_1_80 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec75964_1438_1_80 q p) → @LE.le Real Real.instLE (ec75964_1438_1_80 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec75964_1438_1_16 h) (ec75964_1438_1_80 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec75964_1438_1_16 h) (ec75964_1438_1_80 q p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec75964_1438_1_16 h) (ec75964_1438_1_80 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec75964_1438_1_16 h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec75964_1438_1_80 q p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec75964_1438_1_16 h) (ec75964_1438_1_80 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec75964_1438_1_16 h) (ec75964_1438_1_80 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec75964_1438_1_16 h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec75964_1438_1_80 q p)))))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_91 q p h

private theorem ec75964_1438_1_386 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_235 q p h

private theorem ec75964_1438_1_388 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_1438_1_227 q p h) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_236 q p h

private theorem ec75964_1438_1_389 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), Not (@LE.le Real Real.instLE (ec75964_1438_1_93 q p h) (ec75964_1438_1_81 q p)) → @LT.lt Real Real.instLT (ec75964_1438_1_383 q p) (ec75964_1438_1_387 q p h) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) (h_1 : Not (@LE.le Real Real.instLE (ec75964_1438_1_93 q p h) (ec75964_1438_1_81 q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec75964_1438_1_387 q p h) (ec75964_1438_1_383 q p) h_1

private theorem ec75964_1438_1_390 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), Not (@LE.le Real Real.instLE (ec75964_1438_1_93 q p h) (ec75964_1438_1_81 q p)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec75964_1438_1_387 q p h) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) (h_1 : Not (@LE.le Real Real.instLE (ec75964_1438_1_93 q p h) (ec75964_1438_1_81 q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec75964_1438_1_383 q p) (ec75964_1438_1_387 q p h) ((ec75964_1438_1_384 q p).2.2.1 (ec75964_1438_1_382 q p ec75964_1438_1_21 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 2))).1) (ec75964_1438_1_389 q p h h_1)

private theorem ec75964_1438_1_391 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat), @LE.le Nat instLENat h (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p)) → Not (@LE.le Real Real.instLE (ec75964_1438_1_93 q p h) (ec75964_1438_1_81 q p)) → False :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) (hh : @LE.le Nat instLENat h (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p))) (h_1 : Not (@LE.le Real Real.instLE (ec75964_1438_1_93 q p h) (ec75964_1438_1_81 q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 32432) ec75964_1438_1_98 (ec75964_1438_1_225 q p h) (Nat.add ec75964_1438_1_241 ec75964_1438_1_243) (ec75964_1438_1_381 q p h (ec75964_1438_1_379 q p h (ec75964_1438_1_368 q p h (ec75964_1438_1_386 q p h ec75964_1438_1_199 ec75964_1438_1_207 Bool.false Bool.true (ec75964_1438_1_388 q p h ec75964_1438_1_198 Bool.false (nat_lit 63) (ec75964_1438_1_353 q p h ((ec75964_1438_1_385 q p h).2.2.2.2.1 (ec75964_1438_1_390 q p h h_1)))) (ec75964_1438_1_386 q p h ec75964_1438_1_185 ec75964_1438_1_174 Bool.false Bool.true (ec75964_1438_1_388 q p h ec75964_1438_1_181 Bool.false (nat_lit 63) (ec75964_1438_1_291 q p h (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec75964_1438_1_16 h) (ec75964_1438_1_61 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe h (ec75964_1438_1_59 q p) hh) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec75964_1438_1_16 h) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec75964_1438_1_16 h) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec75964_1438_1_387 q p h) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec75964_1438_1_16 h) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec75964_1438_1_80 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec75964_1438_1_387 q p h) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec75964_1438_1_385 q p h).1 ((ec75964_1438_1_75 q p).2.2.2.1 (ec75964_1438_1_382 q p ec75964_1438_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 4))).1)) (ec75964_1438_1_390 q p h h_1)))))) (ec75964_1438_1_388 q p h ec75964_1438_1_171 Bool.true (nat_lit 63) (ec75964_1438_1_329 q p h (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec75964_1438_1_383 q p) (ec75964_1438_1_387 q p h) (ec75964_1438_1_389 q p h h_1) ((ec75964_1438_1_384 q p).1 ((ec75964_1438_1_56 q p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec75964_1438_1_97 (ec75964_1438_1_7 q p) ec75964_1438_1_244 (ec75964_1438_1_3 q p)))))))))))) (@Eq.refl Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- The trimmed output window still contains the target. -/
lemma lowWindow_out {h : ℕ} (hh : h ≤ 4 * p.k) :
    1 / (p.k : ℝ) ∈ (lowWindow p).trims h := by
  have ht : h * (p.B ^ 8)⁻¹ ≤ (p.B ^ 4)⁻¹ := by exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec75964_1438_1_93 q p h) (ec75964_1438_1_81 q p)) (ec75964_1438_1_391 q p h hh))
  simp only [Window.trims, lowWindow, Set.mem_Icc]
  constructor <;> linarith

private theorem ec75964_2427_1_19 :
    ∀ (b : Nat), @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) b → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Nat.cast Real Real.instNatCast b) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))

private theorem ec75964_2427_1_32 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) l → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec75964_2427_1_21 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) l (ec75964_2427_1_21 q p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) l → @LT.lt Real Real.instLT (ec75964_2427_1_21 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) l (ec75964_2427_1_21 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT l (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec75964_2427_1_21 q p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) l (ec75964_2427_1_21 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT l (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec75964_2427_1_21 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) l (ec75964_2427_1_21 q p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) l → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec75964_2427_1_21 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) l (ec75964_2427_1_21 q p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) l → @LE.le Real Real.instLE (ec75964_2427_1_21 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) l (ec75964_2427_1_21 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE l (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec75964_2427_1_21 q p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) l (ec75964_2427_1_21 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE l (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec75964_2427_1_21 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) l (ec75964_2427_1_21 q p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) l → @LE.le Real Real.instLE l (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) l (ec75964_2427_1_21 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec75964_2427_1_21 q p) → @LE.le Real Real.instLE (ec75964_2427_1_21 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) l (ec75964_2427_1_21 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) l (ec75964_2427_1_21 q p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) l (ec75964_2427_1_21 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true l) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec75964_2427_1_21 q p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) l (ec75964_2427_1_21 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) l (ec75964_2427_1_21 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true l) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec75964_2427_1_21 q p)))))))))))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true l (ec75964_2427_1_21 q p)

private theorem ec75964_2427_1_42 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : Real), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@abs Real Real.lattice Real.instAddGroup (ec75964_2427_1_40 q p l))) (And (@LE.le Real Real.instLE (ec75964_2427_1_40 q p l) (@abs Real Real.lattice Real.instAddGroup (ec75964_2427_1_40 q p l))) (And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec75964_2427_1_40 q p l)) (@abs Real Real.lattice Real.instAddGroup (ec75964_2427_1_40 q p l))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec75964_2427_1_40 q p l) → @Eq Real (@abs Real Real.lattice Real.instAddGroup (ec75964_2427_1_40 q p l)) (ec75964_2427_1_40 q p l)) (And (@LE.le Real Real.instLE (ec75964_2427_1_40 q p l) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@abs Real Real.lattice Real.instAddGroup (ec75964_2427_1_40 q p l)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec75964_2427_1_40 q p l))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@abs Real Real.lattice Real.instAddGroup (ec75964_2427_1_40 q p l))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec75964_2427_1_40 q p l))))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.abs_rules Bool.true (ec75964_2427_1_40 q p l)

private theorem ec75964_2427_1_45 :
    ∀ (q : Nat) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec75964_2427_1_24 q sa s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec75964_2427_1_24 q sa s) ec75964_2427_1_16)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec75964_2427_1_24 q sa s) ec75964_2427_1_16)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec75964_2427_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec75964_2427_1_24 q sa s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec75964_2427_1_24 q sa s) → @LE.le Real Real.instLE (ec75964_2427_1_24 q sa s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec75964_2427_1_24 q sa s) ec75964_2427_1_16) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec75964_2427_1_24 q sa s) ec75964_2427_1_16 (@Eq.refl Bool Bool.true)).2

private theorem ec75964_2427_1_59 :
    ∀ (q : Nat) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec75964_2427_1_55 q sa s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec75964_2427_1_55 q sa s)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec75964_2427_1_55 q sa s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec75964_2427_1_55 q sa s))) (And (@LT.lt Real Real.instLT (ec75964_2427_1_55 q sa s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec75964_2427_1_55 q sa s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec75964_2427_1_55 q sa s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec75964_2427_1_55 q sa s))) (@LE.le Real Real.instLE (ec75964_2427_1_55 q sa s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec75964_2427_1_55 q sa s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (q : Nat) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec75964_2427_1_55 q sa s)

private theorem ec75964_2427_1_68 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l δ : Real), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec75964_2427_1_58 q p l) → @LE.le Real Real.instLE δ (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec75964_2427_1_58 q p l) δ) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec75964_2427_1_58 q p l) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) δ → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec75964_2427_1_58 q p l) δ) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec75964_2427_1_58 q p l) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE δ (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec75964_2427_1_58 q p l) δ)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec75964_2427_1_58 q p l) → @LE.le Real Real.instLE (ec75964_2427_1_58 q p l) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec75964_2427_1_58 q p l) δ) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) δ → @LE.le Real Real.instLE δ (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec75964_2427_1_58 q p l) δ) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec75964_2427_1_58 q p l) δ) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec75964_2427_1_58 q p l) δ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec75964_2427_1_58 q p l)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true δ))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec75964_2427_1_58 q p l) δ) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec75964_2427_1_58 q p l) δ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec75964_2427_1_58 q p l)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true δ)))))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l δ : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec75964_2427_1_58 q p l) δ).2.2.2.2.2

private theorem ec75964_2427_1_88 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec75964_2427_1_15 ec75964_2427_1_75 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec75964_2427_1_15 ec75964_2427_1_75) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec75964_2427_1_15 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec75964_2427_1_15 ec75964_2427_1_75

private theorem ec75964_2427_1_91 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec75964_2427_1_15 ec75964_2427_1_75 ec75964_2427_1_15 ec75964_2427_1_75 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec75964_2427_1_15 ec75964_2427_1_75

private theorem ec75964_2427_1_92 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec75964_2427_1_15 ec75964_2427_1_75 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec75964_2427_1_15 ec75964_2427_1_75) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec75964_2427_1_15 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec75964_2427_1_15 ec75964_2427_1_75

private theorem ec75964_2427_1_134 :
    ∀ (q : Nat) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec75964_2427_1_84 q sa s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec75964_2427_1_62 q sa s))) :=
  fun (q : Nat) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec75964_2427_1_84 q sa s) (ec75964_2427_1_62 q sa s) Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec75964_2427_1_17 (ec75964_2427_1_62 q sa s) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one)

private theorem ec75964_2427_1_136 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec75964_2427_1_15 ec75964_2427_1_75 ec75964_2427_1_3 ec75964_2427_1_35 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec75964_2427_1_15 ec75964_2427_1_75 ec75964_2427_1_3 ec75964_2427_1_48 ec75964_2427_1_35 ec75964_2427_1_91

private theorem ec75964_2427_1_165 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2460) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2460) ec75964_2427_1_67 (ec75964_2427_1_164 q p sa s l δ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2460) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2460) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2460) ec75964_2427_1_67 (ec75964_2427_1_164 q p sa s l δ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec75964_2427_1_67 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2460) ec75964_2427_1_67 (ec75964_2427_1_164 q p sa s l δ)

private theorem ec75964_2427_1_166 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2460) ec75964_2427_1_67 (ec75964_2427_1_164 q p sa s l δ) ec75964_2427_1_67 (ec75964_2427_1_164 q p sa s l δ) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2460) ec75964_2427_1_67 (ec75964_2427_1_164 q p sa s l δ)

private theorem ec75964_2427_1_167 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2460) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2460) ec75964_2427_1_67 (ec75964_2427_1_164 q p sa s l δ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2460) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2460) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2460) ec75964_2427_1_67 (ec75964_2427_1_164 q p sa s l δ) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2460) ec75964_2427_1_67 (ec75964_2427_1_164 q p sa s l δ)

private theorem ec75964_2427_1_168 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2460) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2460) ec75964_2427_1_67 (ec75964_2427_1_164 q p sa s l δ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2460) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2460) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2460) ec75964_2427_1_67 (ec75964_2427_1_164 q p sa s l δ)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec75964_2427_1_67 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2460) ec75964_2427_1_67 (ec75964_2427_1_164 q p sa s l δ)

private theorem ec75964_2427_1_170 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ x y : Real) (k l_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_2427_1_169 q p sa s l δ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_2427_1_169 q p sa s l δ) y l_1 → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) (Nat.add k l_1) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec75964_2427_1_169 q p sa s l δ)

private theorem ec75964_2427_1_171 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ x y : Real) (k l_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_2427_1_169 q p sa s l δ) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_2427_1_169 q p sa s l δ) y l_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_2427_1_169 q p sa s l δ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l_1) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec75964_2427_1_169 q p sa s l δ)

private theorem ec75964_2427_1_172 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) (k l_1 : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) l_1 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) (Nat.add k l_1) (Bool.or s_1 t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec75964_2427_1_169 q p sa s l δ)

private theorem ec75964_2427_1_173 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ x y : Real) (k l_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_2427_1_169 q p sa s l δ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_2427_1_169 q p sa s l δ) y l_1 → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) (Nat.add k l_1) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec75964_2427_1_169 q p sa s l δ)

private theorem ec75964_2427_1_174 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ x y : Real) (k l_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_2427_1_169 q p sa s l δ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_2427_1_169 q p sa s l δ) y l_1 → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) (Nat.add k l_1) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec75964_2427_1_169 q p sa s l δ)

private theorem ec75964_2427_1_175 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_2427_1_169 q p sa s l δ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_2427_1_169 q p sa s l δ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec75964_2427_1_169 q p sa s l δ)

private theorem ec75964_2427_1_176 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ x y : Real) (k l_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_2427_1_169 q p sa s l δ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_2427_1_169 q p sa s l δ) y l_1 → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) (Nat.add k l_1) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec75964_2427_1_169 q p sa s l δ)

private theorem ec75964_2427_1_177 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec75964_2427_1_169 q p sa s l δ)

private theorem ec75964_2427_1_180 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec75964_2427_1_48 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec75964_2427_1_15 ec75964_2427_1_75 (Nat.add ec75964_2427_1_38 ec75964_2427_1_46) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec75964_2427_1_48 (nat_lit 0) (ec75964_2427_1_18 ec75964_2427_1_3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec75964_2427_1_89) (ec75964_2427_1_88 ec75964_2427_1_3 ec75964_2427_1_48 ec75964_2427_1_35 ec75964_2427_1_91) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec75964_2427_1_89 ec75964_2427_1_38 ec75964_2427_1_46 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec75964_2427_1_89 ec75964_2427_1_29 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec75964_2427_1_89 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec75964_2427_1_17 (nat_lit 0) ec75964_2427_1_23 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec75964_2427_1_89) (ec75964_2427_1_92 (nat_lit 1) ec75964_2427_1_17 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec75964_2427_1_136) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec75964_2427_1_89 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec75964_2427_1_17) ec75964_2427_1_48 ec75964_2427_1_31 ec75964_2427_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec75964_2427_1_89 ec75964_2427_1_17 ec75964_2427_1_25 (nat_lit 2) (ec75964_2427_1_88 (nat_lit 1) ec75964_2427_1_17 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec75964_2427_1_136)) (ec75964_2427_1_92 ec75964_2427_1_3 ec75964_2427_1_48 ec75964_2427_1_35 ec75964_2427_1_91) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec75964_2427_1_48 ec75964_2427_1_17 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))

private theorem ec75964_2427_1_181 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec75964_2427_1_21 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec75964_2427_1_48 (ec75964_2427_1_21 q p) ec75964_2427_1_180 (ec75964_2427_1_19 (ec75964_2427_1_5 q p) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k_ge q p))

private theorem ec75964_2427_1_182 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2460) ec75964_2427_1_67 (ec75964_2427_1_164 q p sa s l δ) ec75964_2427_1_65 (ec75964_2427_1_162 q p sa s l δ) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_167 q p sa s l δ ec75964_2427_1_65 (ec75964_2427_1_27 q p) (ec75964_2427_1_162 q p sa s l δ) (ec75964_2427_1_166 q p sa s l δ)

private theorem ec75964_2427_1_183 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2460) ec75964_2427_1_67 (ec75964_2427_1_164 q p sa s l δ) ec75964_2427_1_61 (ec75964_2427_1_161 q p sa s l δ) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_167 q p sa s l δ ec75964_2427_1_61 (ec75964_2427_1_4 l) (ec75964_2427_1_161 q p sa s l δ) (ec75964_2427_1_182 q p sa s l δ)

private theorem ec75964_2427_1_184 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2460) ec75964_2427_1_67 (ec75964_2427_1_164 q p sa s l δ) ec75964_2427_1_56 (ec75964_2427_1_160 q p sa s l δ) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_167 q p sa s l δ ec75964_2427_1_56 (ec75964_2427_1_43 q p l) (ec75964_2427_1_160 q p sa s l δ) (ec75964_2427_1_183 q p sa s l δ)

private theorem ec75964_2427_1_185 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2460) ec75964_2427_1_67 (ec75964_2427_1_164 q p sa s l δ) ec75964_2427_1_54 (ec75964_2427_1_157 q p sa s l δ) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_167 q p sa s l δ ec75964_2427_1_54 (ec75964_2427_1_64 q sa s) (ec75964_2427_1_157 q p sa s l δ) (ec75964_2427_1_184 q p sa s l δ)

private theorem ec75964_2427_1_186 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2460) ec75964_2427_1_67 (ec75964_2427_1_164 q p sa s l δ) ec75964_2427_1_50 (ec75964_2427_1_156 q p sa s l δ) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_167 q p sa s l δ ec75964_2427_1_50 (ec75964_2427_1_14 q p) (ec75964_2427_1_156 q p sa s l δ) (ec75964_2427_1_185 q p sa s l δ)

private theorem ec75964_2427_1_187 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2460) ec75964_2427_1_67 (ec75964_2427_1_164 q p sa s l δ)) (ec75964_2427_1_14 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec75964_2427_1_67 ec75964_2427_1_50) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_168 q p sa s l δ ec75964_2427_1_50 (ec75964_2427_1_14 q p) (ec75964_2427_1_156 q p sa s l δ) (ec75964_2427_1_185 q p sa s l δ)

private theorem ec75964_2427_1_188 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2460) ec75964_2427_1_67 (ec75964_2427_1_164 q p sa s l δ) ec75964_2427_1_47 (ec75964_2427_1_155 q p sa s l δ) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_167 q p sa s l δ ec75964_2427_1_47 (ec75964_2427_1_7 δ) (ec75964_2427_1_155 q p sa s l δ) (ec75964_2427_1_186 q p sa s l δ)

private theorem ec75964_2427_1_189 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2460) ec75964_2427_1_67 (ec75964_2427_1_164 q p sa s l δ) ec75964_2427_1_44 (ec75964_2427_1_152 q p sa s l δ) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_167 q p sa s l δ ec75964_2427_1_44 (ec75964_2427_1_63 q p l) (ec75964_2427_1_152 q p sa s l δ) (ec75964_2427_1_188 q p sa s l δ)

private theorem ec75964_2427_1_190 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2460) ec75964_2427_1_67 (ec75964_2427_1_164 q p sa s l δ) ec75964_2427_1_41 (ec75964_2427_1_149 q p sa s) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_167 q p sa s l δ ec75964_2427_1_41 (ec75964_2427_1_90 q p l δ) (ec75964_2427_1_149 q p sa s) (ec75964_2427_1_189 q p sa s l δ)

private theorem ec75964_2427_1_191 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2460) ec75964_2427_1_67 (ec75964_2427_1_164 q p sa s l δ) ec75964_2427_1_39 (ec75964_2427_1_144 q p sa s) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_167 q p sa s l δ ec75964_2427_1_39 (ec75964_2427_1_52 q p) (ec75964_2427_1_144 q p sa s) (ec75964_2427_1_190 q p sa s l δ)

private theorem ec75964_2427_1_192 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2460) ec75964_2427_1_67 (ec75964_2427_1_164 q p sa s l δ) ec75964_2427_1_36 (ec75964_2427_1_139 q sa s) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_167 q p sa s l δ ec75964_2427_1_36 (ec75964_2427_1_57 q p) (ec75964_2427_1_139 q sa s) (ec75964_2427_1_191 q p sa s l δ)

private theorem ec75964_2427_1_193 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) ec75964_2427_1_80 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) (Nat.add ec75964_2427_1_135 ec75964_2427_1_80) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_172 q p sa s l δ ec75964_2427_1_135 ec75964_2427_1_80 Bool.false Bool.true (ec75964_2427_1_174 q p sa s l δ (ec75964_2427_1_27 q p) (ec75964_2427_1_14 q p) ec75964_2427_1_115 ec75964_2427_1_106 (ec75964_2427_1_165 q p sa s l δ ec75964_2427_1_65 (ec75964_2427_1_27 q p) (ec75964_2427_1_162 q p sa s l δ) (ec75964_2427_1_166 q p sa s l δ)) (ec75964_2427_1_187 q p sa s l δ) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec75964_2427_1_21 q p) (ec75964_2427_1_2 q p) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k_le q p) (ec75964_2427_1_181 q p)))

private theorem ec75964_2427_1_194 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_2427_1_169 q p sa s l δ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec75964_2427_1_52 q p)) ec75964_2427_1_98 → @Eq Real (ec75964_2427_1_57 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec75964_2427_1_52 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) (Nat.add ec75964_2427_1_96 ec75964_2427_1_98) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_173 q p sa s l δ (ec75964_2427_1_57 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec75964_2427_1_52 q p)) ec75964_2427_1_96 ec75964_2427_1_98 (ec75964_2427_1_165 q p sa s l δ ec75964_2427_1_36 (ec75964_2427_1_57 q p) (ec75964_2427_1_139 q sa s) (ec75964_2427_1_191 q p sa s l δ))

private theorem ec75964_2427_1_195 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2460) ec75964_2427_1_67 (ec75964_2427_1_164 q p sa s l δ) ec75964_2427_1_28 (ec75964_2427_1_137 q sa s) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_167 q p sa s l δ ec75964_2427_1_28 (ec75964_2427_1_33 q sa s) (ec75964_2427_1_137 q sa s) (ec75964_2427_1_192 q p sa s l δ)

private theorem ec75964_2427_1_196 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2460) ec75964_2427_1_67 (ec75964_2427_1_164 q p sa s l δ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec75964_2427_1_33 q sa s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec75964_2427_1_67 ec75964_2427_1_28) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_165 q p sa s l δ ec75964_2427_1_28 (ec75964_2427_1_33 q sa s) (ec75964_2427_1_137 q sa s) (ec75964_2427_1_192 q p sa s l δ)

private theorem ec75964_2427_1_197 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2460) ec75964_2427_1_67 (ec75964_2427_1_164 q p sa s l δ)) (ec75964_2427_1_33 q sa s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec75964_2427_1_67 ec75964_2427_1_28) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_168 q p sa s l δ ec75964_2427_1_28 (ec75964_2427_1_33 q sa s) (ec75964_2427_1_137 q sa s) (ec75964_2427_1_192 q p sa s l δ)

private theorem ec75964_2427_1_198 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) l → ∀ (δ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) (Nat.add ec75964_2427_1_111 ec75964_2427_1_138) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l : Real) (hlpos : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) l) (δ : Real) ↦ ec75964_2427_1_173 q p sa s l δ (ec75964_2427_1_43 q p l) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec75964_2427_1_4 l) (ec75964_2427_1_27 q p)) ec75964_2427_1_111 ec75964_2427_1_138 (ec75964_2427_1_165 q p sa s l δ ec75964_2427_1_56 (ec75964_2427_1_43 q p l) (ec75964_2427_1_160 q p sa s l δ) (ec75964_2427_1_183 q p sa s l δ)) (ec75964_2427_1_171 q p sa s l δ (ec75964_2427_1_4 l) (ec75964_2427_1_27 q p) ec75964_2427_1_113 ec75964_2427_1_114 (ec75964_2427_1_168 q p sa s l δ ec75964_2427_1_61 (ec75964_2427_1_4 l) (ec75964_2427_1_161 q p sa s l δ) (ec75964_2427_1_182 q p sa s l δ)) (ec75964_2427_1_168 q p sa s l δ ec75964_2427_1_65 (ec75964_2427_1_27 q p) (ec75964_2427_1_162 q p sa s l δ) (ec75964_2427_1_166 q p sa s l δ))) ((ec75964_2427_1_32 q p l).2.2.2.2.2.2.2.2.2.2.1 ((ec75964_2427_1_32 q p l).1 hlpos (ec75964_2427_1_181 q p)))

private theorem ec75964_2427_1_199 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_2427_1_169 q p sa s l δ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec75964_2427_1_33 q sa s))) (Nat.mul (nat_lit 100) ec75964_2427_1_87) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_175 q p sa s l δ (ec75964_2427_1_33 q sa s) ec75964_2427_1_87 (nat_lit 100) (ec75964_2427_1_196 q p sa s l δ)

private theorem ec75964_2427_1_200 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2460) ec75964_2427_1_67 (ec75964_2427_1_164 q p sa s l δ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec75964_2427_1_60 q sa s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec75964_2427_1_67 ec75964_2427_1_26) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_165 q p sa s l δ ec75964_2427_1_26 (ec75964_2427_1_60 q sa s) (ec75964_2427_1_123 q sa s) (ec75964_2427_1_195 q p sa s l δ)

private theorem ec75964_2427_1_201 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2460) ec75964_2427_1_67 (ec75964_2427_1_164 q p sa s l δ) ec75964_2427_1_26 (ec75964_2427_1_123 q sa s) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_167 q p sa s l δ ec75964_2427_1_26 (ec75964_2427_1_60 q sa s) (ec75964_2427_1_123 q sa s) (ec75964_2427_1_195 q p sa s l δ)

private theorem ec75964_2427_1_202 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2460) ec75964_2427_1_67 (ec75964_2427_1_164 q p sa s l δ)) (ec75964_2427_1_60 q sa s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec75964_2427_1_67 ec75964_2427_1_26) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_168 q p sa s l δ ec75964_2427_1_26 (ec75964_2427_1_60 q sa s) (ec75964_2427_1_123 q sa s) (ec75964_2427_1_195 q p sa s l δ)

private theorem ec75964_2427_1_203 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) l → ∀ (δ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) ec75964_2427_1_121 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) (Nat.add ec75964_2427_1_145 ec75964_2427_1_121) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l : Real) (hlpos : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) l) (δ : Real) ↦ ec75964_2427_1_172 q p sa s l δ ec75964_2427_1_145 ec75964_2427_1_121 Bool.false Bool.true (ec75964_2427_1_198 q p sa s l hlpos δ)

private theorem ec75964_2427_1_204 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_2427_1_169 q p sa s l δ) (ec75964_2427_1_60 q sa s) ec75964_2427_1_83 → @Eq Real (ec75964_2427_1_60 q sa s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec75964_2427_1_33 q sa s)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) (Nat.add ec75964_2427_1_95 ec75964_2427_1_83) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_170 q p sa s l δ (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec75964_2427_1_33 q sa s)) (ec75964_2427_1_60 q sa s) ec75964_2427_1_95 ec75964_2427_1_83 (ec75964_2427_1_199 q p sa s l δ)

private theorem ec75964_2427_1_205 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_2427_1_169 q p sa s l δ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec75964_2427_1_60 q sa s))) ec75964_2427_1_83 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec75964_2427_1_169 q p sa s l δ) (ec75964_2427_1_60 q sa s) ec75964_2427_1_83 (ec75964_2427_1_202 q p sa s l δ)

private theorem ec75964_2427_1_206 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2460) ec75964_2427_1_67 (ec75964_2427_1_164 q p sa s l δ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec75964_2427_1_93 q sa s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec75964_2427_1_67 ec75964_2427_1_12) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_165 q p sa s l δ ec75964_2427_1_12 (ec75964_2427_1_93 q sa s) ec75964_2427_1_77 (ec75964_2427_1_201 q p sa s l δ)

private theorem ec75964_2427_1_207 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2460) ec75964_2427_1_67 (ec75964_2427_1_164 q p sa s l δ)) (ec75964_2427_1_93 q sa s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec75964_2427_1_67 ec75964_2427_1_12) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_168 q p sa s l δ ec75964_2427_1_12 (ec75964_2427_1_93 q sa s) ec75964_2427_1_77 (ec75964_2427_1_201 q p sa s l δ)

private theorem ec75964_2427_1_208 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2460) ec75964_2427_1_67 (ec75964_2427_1_164 q p sa s l δ) ec75964_2427_1_12 ec75964_2427_1_77 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_167 q p sa s l δ ec75964_2427_1_12 (ec75964_2427_1_93 q sa s) ec75964_2427_1_77 (ec75964_2427_1_201 q p sa s l δ)

private theorem ec75964_2427_1_209 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_2427_1_169 q p sa s l δ) (ec75964_2427_1_14 q p) ec75964_2427_1_106 → @LE.le Real Real.instLE (ec75964_2427_1_60 q sa s) (ec75964_2427_1_14 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) (Nat.add ec75964_2427_1_81 ec75964_2427_1_106) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_174 q p sa s l δ (ec75964_2427_1_60 q sa s) (ec75964_2427_1_14 q p) ec75964_2427_1_81 ec75964_2427_1_106 (ec75964_2427_1_200 q p sa s l δ)

private theorem ec75964_2427_1_210 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), @Eq Real (ec75964_2427_1_63 q p l) (ec75964_2427_1_43 q p l) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) (Nat.add ec75964_2427_1_101 ec75964_2427_1_110) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_173 q p sa s l δ (ec75964_2427_1_63 q p l) (ec75964_2427_1_43 q p l) ec75964_2427_1_101 ec75964_2427_1_110 (ec75964_2427_1_165 q p sa s l δ ec75964_2427_1_44 (ec75964_2427_1_63 q p l) (ec75964_2427_1_152 q p sa s l δ) (ec75964_2427_1_188 q p sa s l δ)) (ec75964_2427_1_168 q p sa s l δ ec75964_2427_1_56 (ec75964_2427_1_43 q p l) (ec75964_2427_1_160 q p sa s l δ) (ec75964_2427_1_183 q p sa s l δ))

private theorem ec75964_2427_1_211 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) (Nat.add ec75964_2427_1_101 ec75964_2427_1_110) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_210 q p sa s l δ (ec75964_2427_1_42 q p l).2.2.2.2.2

private theorem ec75964_2427_1_212 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2460) ec75964_2427_1_67 (ec75964_2427_1_164 q p sa s l δ)) ec75964_2427_1_51 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec75964_2427_1_67 ec75964_2427_1_8) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_168 q p sa s l δ ec75964_2427_1_8 ec75964_2427_1_51 ec75964_2427_1_34 (ec75964_2427_1_208 q p sa s l δ)

private theorem ec75964_2427_1_213 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2460) ec75964_2427_1_67 (ec75964_2427_1_164 q p sa s l δ) ec75964_2427_1_8 ec75964_2427_1_34 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_167 q p sa s l δ ec75964_2427_1_8 ec75964_2427_1_51 ec75964_2427_1_34 (ec75964_2427_1_208 q p sa s l δ)

private theorem ec75964_2427_1_214 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2460) ec75964_2427_1_67 (ec75964_2427_1_164 q p sa s l δ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec75964_2427_1_51) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec75964_2427_1_67 ec75964_2427_1_8) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_165 q p sa s l δ ec75964_2427_1_8 ec75964_2427_1_51 ec75964_2427_1_34 (ec75964_2427_1_208 q p sa s l δ)

private theorem ec75964_2427_1_215 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_2427_1_169 q p sa s l δ) (ec75964_2427_1_64 q sa s) ec75964_2427_1_108 → @Eq Real (ec75964_2427_1_64 q sa s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec75964_2427_1_60 q sa s)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) (Nat.add ec75964_2427_1_83 ec75964_2427_1_108) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_170 q p sa s l δ (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec75964_2427_1_60 q sa s)) (ec75964_2427_1_64 q sa s) ec75964_2427_1_83 ec75964_2427_1_108 (ec75964_2427_1_205 q p sa s l δ)

private theorem ec75964_2427_1_216 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_2427_1_169 q p sa s l δ) (ec75964_2427_1_90 q p l δ) ec75964_2427_1_99 → @LT.lt Real Real.instLT (ec75964_2427_1_93 q sa s) (ec75964_2427_1_90 q p l δ) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) (Nat.add ec75964_2427_1_79 ec75964_2427_1_99) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_176 q p sa s l δ (ec75964_2427_1_93 q sa s) (ec75964_2427_1_90 q p l δ) ec75964_2427_1_79 ec75964_2427_1_99 (ec75964_2427_1_206 q p sa s l δ)

private theorem ec75964_2427_1_217 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) ec75964_2427_1_130 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) (Nat.add ec75964_2427_1_133 ec75964_2427_1_130) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_172 q p sa s l δ ec75964_2427_1_133 ec75964_2427_1_130 Bool.false Bool.false (ec75964_2427_1_211 q p sa s l δ)

private theorem ec75964_2427_1_218 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2460) ec75964_2427_1_67 (ec75964_2427_1_164 q p sa s l δ)) ec75964_2427_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec75964_2427_1_67 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_168 q p sa s l δ (nat_lit 1) ec75964_2427_1_17 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2460)) (ec75964_2427_1_213 q p sa s l δ)

private theorem ec75964_2427_1_219 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2460) ec75964_2427_1_67 (ec75964_2427_1_164 q p sa s l δ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec75964_2427_1_17) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec75964_2427_1_67 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_165 q p sa s l δ (nat_lit 1) ec75964_2427_1_17 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2460)) (ec75964_2427_1_213 q p sa s l δ)

private theorem ec75964_2427_1_220 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_2427_1_169 q p sa s l δ) (ec75964_2427_1_33 q sa s) ec75964_2427_1_86 → @LE.le Real Real.instLE ec75964_2427_1_51 (ec75964_2427_1_33 q sa s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) (Nat.add ec75964_2427_1_76 ec75964_2427_1_86) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_174 q p sa s l δ ec75964_2427_1_51 (ec75964_2427_1_33 q sa s) ec75964_2427_1_76 ec75964_2427_1_86 (ec75964_2427_1_214 q p sa s l δ)

private theorem ec75964_2427_1_221 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_2427_1_169 q p sa s l δ) ec75964_2427_1_51 ec75964_2427_1_74 → @Eq Real ec75964_2427_1_51 ec75964_2427_1_17 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) (Nat.add ec75964_2427_1_72 ec75964_2427_1_74) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_170 q p sa s l δ ec75964_2427_1_17 ec75964_2427_1_51 ec75964_2427_1_72 ec75964_2427_1_74 (ec75964_2427_1_219 q p sa s l δ)

private theorem ec75964_2427_1_222 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), @LE.le Real Real.instLE (ec75964_2427_1_4 l) (ec75964_2427_1_33 q sa s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) (Nat.add ec75964_2427_1_112 ec75964_2427_1_86) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_174 q p sa s l δ (ec75964_2427_1_4 l) (ec75964_2427_1_33 q sa s) ec75964_2427_1_112 ec75964_2427_1_86 (ec75964_2427_1_165 q p sa s l δ ec75964_2427_1_61 (ec75964_2427_1_4 l) (ec75964_2427_1_161 q p sa s l δ) (ec75964_2427_1_182 q p sa s l δ)) (ec75964_2427_1_197 q p sa s l δ)

private theorem ec75964_2427_1_224 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec75964_2427_1_17 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) (Nat.add (nat_lit 0) ec75964_2427_1_71) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_176 q p sa s l δ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec75964_2427_1_17 (nat_lit 0) ec75964_2427_1_71 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec75964_2427_1_169 q p sa s l δ)) (ec75964_2427_1_218 q p sa s l δ)

private theorem ec75964_2427_1_225 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) (Nat.add (nat_lit 0) ec75964_2427_1_71) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_224 q p sa s l δ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec75964_2427_1_226 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec75964_2427_1_169 q p sa s l δ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec75964_2427_1_63 q p l) (ec75964_2427_1_7 δ)) (Nat.add ec75964_2427_1_102 ec75964_2427_1_103) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_171 q p sa s l δ (ec75964_2427_1_63 q p l) (ec75964_2427_1_7 δ) ec75964_2427_1_102 ec75964_2427_1_103 (ec75964_2427_1_168 q p sa s l δ ec75964_2427_1_44 (ec75964_2427_1_63 q p l) (ec75964_2427_1_152 q p sa s l δ) (ec75964_2427_1_188 q p sa s l δ)) (ec75964_2427_1_168 q p sa s l δ ec75964_2427_1_47 (ec75964_2427_1_7 δ) (ec75964_2427_1_155 q p sa s l δ) (ec75964_2427_1_186 q p sa s l δ))

private theorem ec75964_2427_1_227 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) (Nat.mul (Nat.succ (nat_lit 198)) ec75964_2427_1_73) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_177 q p sa s l δ ec75964_2427_1_73 Bool.true (nat_lit 198) (ec75964_2427_1_225 q p sa s l δ)

private theorem ec75964_2427_1_228 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), @Eq Real (ec75964_2427_1_52 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec75964_2427_1_14 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) (Nat.add ec75964_2427_1_107 ec75964_2427_1_97) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_170 q p sa s l δ (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec75964_2427_1_14 q p)) (ec75964_2427_1_52 q p) ec75964_2427_1_107 ec75964_2427_1_97 (ec75964_2427_1_175 q p sa s l δ (ec75964_2427_1_14 q p) ec75964_2427_1_105 (nat_lit 4) (ec75964_2427_1_165 q p sa s l δ ec75964_2427_1_50 (ec75964_2427_1_14 q p) (ec75964_2427_1_156 q p sa s l δ) (ec75964_2427_1_185 q p sa s l δ))) (ec75964_2427_1_168 q p sa s l δ ec75964_2427_1_39 (ec75964_2427_1_52 q p) (ec75964_2427_1_144 q p sa s) (ec75964_2427_1_190 q p sa s l δ))

private theorem ec75964_2427_1_229 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) (Nat.add ec75964_2427_1_107 ec75964_2427_1_97) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_228 q p sa s l δ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec75964_2427_1_2 q p) ec75964_2427_1_13 (@Eq.refl Bool Bool.true)).2.2.1

private theorem ec75964_2427_1_230 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) ec75964_2427_1_127 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) (Nat.add ec75964_2427_1_131 ec75964_2427_1_127) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_172 q p sa s l δ ec75964_2427_1_131 ec75964_2427_1_127 Bool.false Bool.false (ec75964_2427_1_229 q p sa s l δ)

private theorem ec75964_2427_1_231 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), @LE.le Real Real.instLE (ec75964_2427_1_7 δ) (ec75964_2427_1_57 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) (Nat.add ec75964_2427_1_104 ec75964_2427_1_94) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_174 q p sa s l δ (ec75964_2427_1_7 δ) (ec75964_2427_1_57 q p) ec75964_2427_1_104 ec75964_2427_1_94 (ec75964_2427_1_165 q p sa s l δ ec75964_2427_1_47 (ec75964_2427_1_7 δ) (ec75964_2427_1_155 q p sa s l δ) (ec75964_2427_1_186 q p sa s l δ)) (ec75964_2427_1_168 q p sa s l δ ec75964_2427_1_36 (ec75964_2427_1_57 q p) (ec75964_2427_1_139 q sa s) (ec75964_2427_1_191 q p sa s l δ))

private theorem ec75964_2427_1_232 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), @Eq Real (ec75964_2427_1_64 q sa s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec75964_2427_1_60 q sa s)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) (Nat.add ec75964_2427_1_83 ec75964_2427_1_108) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_215 q p sa s l δ (ec75964_2427_1_168 q p sa s l δ ec75964_2427_1_54 (ec75964_2427_1_64 q sa s) (ec75964_2427_1_157 q p sa s l δ) (ec75964_2427_1_184 q p sa s l δ))

private theorem ec75964_2427_1_233 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) (Nat.add ec75964_2427_1_83 ec75964_2427_1_108) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_232 q p sa s l δ (ec75964_2427_1_59 q sa s).1

private theorem ec75964_2427_1_234 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), @Eq Real (ec75964_2427_1_93 q sa s) (ec75964_2427_1_64 q sa s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) (Nat.add ec75964_2427_1_109 ec75964_2427_1_78) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_170 q p sa s l δ (ec75964_2427_1_64 q sa s) (ec75964_2427_1_93 q sa s) ec75964_2427_1_109 ec75964_2427_1_78 (ec75964_2427_1_165 q p sa s l δ ec75964_2427_1_54 (ec75964_2427_1_64 q sa s) (ec75964_2427_1_157 q p sa s l δ) (ec75964_2427_1_184 q p sa s l δ)) (ec75964_2427_1_207 q p sa s l δ)

private theorem ec75964_2427_1_235 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) (Nat.add ec75964_2427_1_109 ec75964_2427_1_78) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_234 q p sa s l δ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec75964_2427_1_84 q sa s) (ec75964_2427_1_62 q sa s) (ec75964_2427_1_134 q sa s))

private theorem ec75964_2427_1_236 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), @LE.le Real Real.instLE (ec75964_2427_1_60 q sa s) (ec75964_2427_1_14 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) (Nat.add ec75964_2427_1_81 ec75964_2427_1_106) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_209 q p sa s l δ (ec75964_2427_1_187 q p sa s l δ)

private theorem ec75964_2427_1_239 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), @Eq Real (ec75964_2427_1_57 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec75964_2427_1_52 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) (Nat.add ec75964_2427_1_96 ec75964_2427_1_98) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_194 q p sa s l δ (ec75964_2427_1_165 q p sa s l δ ec75964_2427_1_39 (ec75964_2427_1_52 q p) (ec75964_2427_1_144 q p sa s) (ec75964_2427_1_190 q p sa s l δ))

private theorem ec75964_2427_1_240 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) (Nat.add ec75964_2427_1_96 ec75964_2427_1_98) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_239 q p sa s l δ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec75964_2427_1_49 q p)).1

private theorem ec75964_2427_1_241 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) ec75964_2427_1_125 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) (Nat.add ec75964_2427_1_124 ec75964_2427_1_125) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_172 q p sa s l δ ec75964_2427_1_124 ec75964_2427_1_125 Bool.false Bool.false (ec75964_2427_1_240 q p sa s l δ)

private theorem ec75964_2427_1_242 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), @LT.lt Real Real.instLT (ec75964_2427_1_93 q sa s) (ec75964_2427_1_90 q p l δ) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) (Nat.add ec75964_2427_1_79 ec75964_2427_1_99) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_216 q p sa s l δ (ec75964_2427_1_168 q p sa s l δ ec75964_2427_1_41 (ec75964_2427_1_90 q p l δ) (ec75964_2427_1_149 q p sa s) (ec75964_2427_1_189 q p sa s l δ))

private theorem ec75964_2427_1_243 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), @Eq Real (ec75964_2427_1_60 q sa s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec75964_2427_1_33 q sa s)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) (Nat.add ec75964_2427_1_95 ec75964_2427_1_83) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_204 q p sa s l δ (ec75964_2427_1_202 q p sa s l δ)

private theorem ec75964_2427_1_244 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) (Nat.add ec75964_2427_1_95 ec75964_2427_1_83) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_243 q p sa s l δ (ec75964_2427_1_45 q sa s).2.1

private theorem ec75964_2427_1_245 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), @LE.le Real Real.instLE ec75964_2427_1_51 (ec75964_2427_1_33 q sa s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) (Nat.add ec75964_2427_1_76 ec75964_2427_1_86) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_220 q p sa s l δ (ec75964_2427_1_197 q p sa s l δ)

private theorem ec75964_2427_1_246 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) (Nat.mul (Nat.succ (nat_lit 1)) ec75964_2427_1_120) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_177 q p sa s l δ ec75964_2427_1_120 Bool.false (nat_lit 1) (ec75964_2427_1_244 q p sa s l δ)

private theorem ec75964_2427_1_247 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), @Eq Real (ec75964_2427_1_90 q p l δ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec75964_2427_1_63 q p l) (ec75964_2427_1_7 δ)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) (Nat.add ec75964_2427_1_100 ec75964_2427_1_132) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_173 q p sa s l δ (ec75964_2427_1_90 q p l δ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec75964_2427_1_63 q p l) (ec75964_2427_1_7 δ)) ec75964_2427_1_100 ec75964_2427_1_132 (ec75964_2427_1_165 q p sa s l δ ec75964_2427_1_41 (ec75964_2427_1_90 q p l δ) (ec75964_2427_1_149 q p sa s) (ec75964_2427_1_189 q p sa s l δ)) (ec75964_2427_1_226 q p sa s l δ)

private theorem ec75964_2427_1_248 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) (Nat.add ec75964_2427_1_135 ec75964_2427_1_80) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_193 q p sa s l δ (ec75964_2427_1_227 q p sa s l δ)

private theorem ec75964_2427_1_249 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) (Nat.add ec75964_2427_1_76 ec75964_2427_1_86) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_245 q p sa s l δ (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec75964_2427_1_48 (ec75964_2427_1_24 q sa s) (ec75964_2427_1_19 (ec75964_2427_1_10 q sa s) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale.m_ge q sa s)) ec75964_2427_1_180)

private theorem ec75964_2427_1_250 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) (Nat.mul (Nat.succ (nat_lit 198)) ec75964_2427_1_118) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_177 q p sa s l δ ec75964_2427_1_118 Bool.false (nat_lit 198) (ec75964_2427_1_249 q p sa s l δ)

private theorem ec75964_2427_1_251 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) ec75964_2427_1_142 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) (Nat.add ec75964_2427_1_141 ec75964_2427_1_142) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_172 q p sa s l δ ec75964_2427_1_141 ec75964_2427_1_142 Bool.true Bool.false (ec75964_2427_1_248 q p sa s l δ)

private theorem ec75964_2427_1_252 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), @Eq Real ec75964_2427_1_51 ec75964_2427_1_17 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) (Nat.add ec75964_2427_1_72 ec75964_2427_1_74) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_221 q p sa s l δ (ec75964_2427_1_212 q p sa s l δ)

private theorem ec75964_2427_1_253 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) (Nat.add ec75964_2427_1_72 ec75964_2427_1_74) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_252 q p sa s l δ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec75964_2427_1_51 ec75964_2427_1_17 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo)

private theorem ec75964_2427_1_254 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) ec75964_2427_1_129 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) (Nat.add ec75964_2427_1_119 ec75964_2427_1_129) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_172 q p sa s l δ ec75964_2427_1_119 ec75964_2427_1_129 Bool.false Bool.false (ec75964_2427_1_250 q p sa s l δ)

private theorem ec75964_2427_1_256 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) (Nat.mul (Nat.succ (nat_lit 198)) ec75964_2427_1_116) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_177 q p sa s l δ ec75964_2427_1_116 Bool.false (nat_lit 198) (ec75964_2427_1_253 q p sa s l δ)

private theorem ec75964_2427_1_257 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) ec75964_2427_1_122 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) (Nat.add ec75964_2427_1_117 ec75964_2427_1_122) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_172 q p sa s l δ ec75964_2427_1_117 ec75964_2427_1_122 Bool.false Bool.false (ec75964_2427_1_256 q p sa s l δ)

private theorem ec75964_2427_1_259 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) (Nat.add ec75964_2427_1_131 ec75964_2427_1_127) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_230 q p sa s l δ (ec75964_2427_1_233 q p sa s l δ)

private theorem ec75964_2427_1_260 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) (Nat.add ec75964_2427_1_124 ec75964_2427_1_125) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_241 q p sa s l δ (ec75964_2427_1_235 q p sa s l δ)

private theorem ec75964_2427_1_261 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) ec75964_2427_1_147 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) (Nat.add ec75964_2427_1_146 ec75964_2427_1_147) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_172 q p sa s l δ ec75964_2427_1_146 ec75964_2427_1_147 Bool.false Bool.false (ec75964_2427_1_260 q p sa s l δ)

private theorem ec75964_2427_1_263 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) (Nat.add ec75964_2427_1_117 ec75964_2427_1_122) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_257 q p sa s l δ (ec75964_2427_1_246 q p sa s l δ)

private theorem ec75964_2427_1_265 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) (Nat.add ec75964_2427_1_146 ec75964_2427_1_147) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_261 q p sa s l δ (ec75964_2427_1_259 q p sa s l δ)

private theorem ec75964_2427_1_267 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) (Nat.add ec75964_2427_1_141 ec75964_2427_1_142) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_251 q p sa s l δ (ec75964_2427_1_263 q p sa s l δ)

private theorem ec75964_2427_1_268 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) ec75964_2427_1_158 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) (Nat.add ec75964_2427_1_154 ec75964_2427_1_158) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_172 q p sa s l δ ec75964_2427_1_154 ec75964_2427_1_158 Bool.true Bool.false (ec75964_2427_1_267 q p sa s l δ)

private theorem ec75964_2427_1_269 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) (Nat.add ec75964_2427_1_154 ec75964_2427_1_158) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_268 q p sa s l δ (ec75964_2427_1_265 q p sa s l δ)

private theorem ec75964_2427_1_270 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) ec75964_2427_1_179 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) (Nat.add ec75964_2427_1_178 ec75964_2427_1_179) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_172 q p sa s l δ ec75964_2427_1_178 ec75964_2427_1_179 Bool.true Bool.true (ec75964_2427_1_269 q p sa s l δ)

private theorem ec75964_2427_1_275 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l δ : Real), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec75964_2427_1_58 q p l) → @LE.le Real Real.instLE δ (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec75964_2427_1_58 q p l) δ) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec75964_2427_1_58 q p l) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) δ → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec75964_2427_1_58 q p l) δ) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec75964_2427_1_58 q p l) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE δ (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec75964_2427_1_58 q p l) δ)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec75964_2427_1_58 q p l) → @LE.le Real Real.instLE (ec75964_2427_1_58 q p l) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec75964_2427_1_58 q p l) δ) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) δ → @LE.le Real Real.instLE δ (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec75964_2427_1_58 q p l) δ) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec75964_2427_1_58 q p l) δ) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec75964_2427_1_58 q p l) δ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec75964_2427_1_58 q p l)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true δ))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec75964_2427_1_58 q p l) δ) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec75964_2427_1_58 q p l) δ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec75964_2427_1_58 q p l)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true δ)))))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l δ : Real) ↦ ec75964_2427_1_68 q p l δ

private theorem ec75964_2427_1_276 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) (k l_1 : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) l_1 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_2427_1_169 q p sa s l δ) (Nat.add k l_1) (Bool.or s_1 t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ ec75964_2427_1_172 q p sa s l δ

private theorem ec75964_2427_1_277 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real), Not (@LE.le Real Real.instLE (ec75964_2427_1_85 q p l δ) (ec75964_2427_1_82 q sa s)) → @LT.lt Real Real.instLT (ec75964_2427_1_82 q sa s) (ec75964_2427_1_274 q p l δ) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) (h : Not (@LE.le Real Real.instLE (ec75964_2427_1_85 q p l δ) (ec75964_2427_1_82 q sa s))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec75964_2427_1_274 q p l δ) (ec75964_2427_1_82 q sa s) h

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- On the low window, every test scale uses the fundamental band `L`
dilated by `k⁻¹`. -/
lemma lowWindow_low {sa : ScaleParams} (s : Scale q sa)
    (hB : (s.m : ℝ) ^ 100 ≤ p.B)
    {l : ℝ} (hl : l ∈ s.core.carrier)
    (hf : f ∈ (lowWindow p).trims 0) :
    l * f * p.k ∈ s.L.carrier := by
  rw [Window.trims_zero] at hf
  have herr : |f - 1 / p.k| ≤ (p.B ^ 4)⁻¹ := by
    obtain ⟨ha, hb⟩ := hf
    simp only [lowWindow] at ha hb
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  apply interior_subset
  apply s.regL.buffer l hl
  have e : l * f * p.k - l = l * p.k * (f - 1 / p.k) := by
    have : 0 < (p.k : ℝ) := by exact_mod_cast p.k_pos
    field_simp
  rw [e, abs_mul]
  have hlpos := s.core.pos_of_mem hl
  have hlm : l ≤ s.m :=
    (s.regL.subset (s.regL.core_subset hl)).2.trans (by exact_mod_cast s.b_le_m)
  generalize |f - 1 / p.k| = δ at *
  exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec75964_2427_1_85 q p l δ) (ec75964_2427_1_82 q sa s)) fun (h : Not (@LE.le Real Real.instLE (ec75964_2427_1_85 q p l δ) (ec75964_2427_1_82 q sa s))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 2460) ec75964_2427_1_67 (ec75964_2427_1_164 q p sa s l δ) (Nat.add ec75964_2427_1_178 ec75964_2427_1_179) (ec75964_2427_1_270 q p sa s l δ (ec75964_2427_1_276 q p sa s l δ ec75964_2427_1_159 ec75964_2427_1_163 Bool.false Bool.true (ec75964_2427_1_276 q p sa s l δ ec75964_2427_1_148 ec75964_2427_1_143 Bool.false Bool.false (ec75964_2427_1_217 q p sa s l δ (ec75964_2427_1_222 q p sa s l δ (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true l (ec75964_2427_1_273 q sa s) hlm hlpos))) (ec75964_2427_1_254 q p sa s l δ (ec75964_2427_1_177 q p sa s l δ ec75964_2427_1_126 Bool.false (nat_lit 2) (ec75964_2427_1_236 q p sa s l δ (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec75964_2427_1_55 q sa s) (ec75964_2427_1_2 q p) hB ((ec75964_2427_1_45 q sa s).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero l (ec75964_2427_1_273 q sa s) hlpos hlm))))))) (ec75964_2427_1_276 q p sa s l δ ec75964_2427_1_151 ec75964_2427_1_150 Bool.true Bool.false (ec75964_2427_1_203 q p sa s l hlpos δ (ec75964_2427_1_242 q p sa s l δ (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec75964_2427_1_271 q sa s) (ec75964_2427_1_274 q p l δ) (ec75964_2427_1_277 q p sa s l δ h) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec75964_2427_1_272 q sa s) (ec75964_2427_1_271 q sa s) ((ec75964_2427_1_59 q sa s).2.1 ((ec75964_2427_1_45 q sa s).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero l (ec75964_2427_1_273 q sa s) hlpos hlm))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec75964_2427_1_271 q sa s) (ec75964_2427_1_272 q sa s) (ec75964_2427_1_134 q sa s)))))) (ec75964_2427_1_276 q p sa s l δ ec75964_2427_1_140 ec75964_2427_1_128 Bool.false Bool.false (ec75964_2427_1_247 q p sa s l δ ((ec75964_2427_1_275 q p l δ).2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec75964_2427_1_271 q sa s) (ec75964_2427_1_274 q p l δ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec75964_2427_1_271 q sa s) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec75964_2427_1_272 q sa s) (ec75964_2427_1_271 q sa s) ((ec75964_2427_1_59 q sa s).2.1 ((ec75964_2427_1_45 q sa s).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero l (ec75964_2427_1_273 q sa s) hlpos hlm))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec75964_2427_1_271 q sa s) (ec75964_2427_1_272 q sa s) (ec75964_2427_1_134 q sa s)))) (ec75964_2427_1_277 q p sa s l δ h)))) (ec75964_2427_1_231 q p sa s l δ (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true δ (ec75964_2427_1_53 q p) herr (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe δ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le δ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec75964_2427_1_274 q p l δ) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec75964_2427_1_275 q p l δ).1 (ec75964_2427_1_42 q p l).1) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec75964_2427_1_271 q sa s) (ec75964_2427_1_274 q p l δ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec75964_2427_1_271 q sa s) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec75964_2427_1_272 q sa s) (ec75964_2427_1_271 q sa s) ((ec75964_2427_1_59 q sa s).2.1 ((ec75964_2427_1_45 q sa s).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero l (ec75964_2427_1_273 q sa s) hlpos hlm))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec75964_2427_1_271 q sa s) (ec75964_2427_1_272 q sa s) (ec75964_2427_1_134 q sa s)))) (ec75964_2427_1_277 q p sa s l δ h)))))))))) (@Eq.refl Bool Bool.true))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Propagate_Low
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Digit.instDecidableLow _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Digit.instFinite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Digit.instFintype _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.equiv_mk _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.red_β _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.res_repOne _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.res_α _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_neg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_pair _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_smul _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Band.carrier_single _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.center_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_id _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_empty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copy_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copy_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.expand_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.has_atom _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.has_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.join_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.join_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.map_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.map_id _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_finset_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.separates_atom _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.separates_map_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_layout _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_map _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Low digit propagation

We instantiate the propagation induction twice, verifying

* tag propagation for full signals;
* knowledge propagation for residuals modulo a fixed precision.

At product gates, the complementary walls interplay with momentum
decomposition in the two variants much as for probe depth.
Here decomposition comes from

* the virtual spectral algebra product rule (in particular
  both factors must be in the last spectrum at their momenta);
* infimal convolution for knowledge.

See `Tagged` for how we can use finite geometry also on
the compactification.
-/

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open OAI.NumberTheory.Transcendence.Tensor NumberField Propagate Set Filter

variable {K : Type} [Field K] [NumberField K] {E : Type} {V : View Plane E}
  {q : ℕ} {p : Params q}

private lemma coord_axis (P : Momentum) : P.coord axis = P.s := by
  have : axis = EuclideanSpace.single 0 1 := by
    ext i
    fin_cases i <;> simp
  exact congrArg P.coord this

/-- Both low-digit propagation conclusions. -/
theorem lowPropagation_q846_oai : LowPropagation where
  tag {K _ _ Q _ s p E V n setup o} ho hk hB lows hx hv hS k _ A t ht γ i P hP := by
    let T := tagging (lowWindow p) ht.available
    have hY (l : Fin n) : T.Good 1 (setup.Y l) ((lowWindow p).band 1 0) := by
      change Tagged A 1 (t.eval (full setup.Y l)) _
      rw [← hx, ((lowWindow p).tracks_band Nat.zero_lt_one 0).tagged_iff]
      rintro P' ⟨f, hs, hf⟩
      rw [Nat.cast_one, div_one] at hf
      apply ht.low l hs
      · exact hS l _ (lowWindow_low p s hB t.mem hf)
      · rw [Low.dest, P'.coord_smul, coord_axis, hs, hv, ← EReal.coe_mul]
        exact EReal.coe_lt_coe_iff.mpr (lt_of_lt_of_le (by norm_num) (lowWindow_dest p hf))
    -- Propagate to output.
    have h := T.propagate ho.derived le_rfl hY i
    change Tagged A p.k (t.eval (full o i)) _ at h
    rw [((lowWindow p).tracks_band p.k_pos _).tagged_iff] at h
    -- Scale the output.
    change A.Pass _ (t.eval (γ • full o i)) P
    rw [t.eval_smul]
    have hp := h P ⟨1, by simpa, lowWindow_out p (by omega)⟩
    rw [hk] at hp
    exact hp.smul _

  peel {K _ _ Q p E V n setup o} ho lows hv hf γ j hγ N i := by
    let T := peeling Q N (lowWindow p) (V.le_withLows lows)
    have hY (l : Fin n) : T.Good 1 (setup.Y l) ((lowWindow p).band 1 0) := by
      -- Input residual is recoverable at the low-copy destination.
      obtain ⟨f, hf⟩ := hf l
      have hd : (V.withLows lows).center.Holds (lows l).dest
          (fun e => resid Q N 1 (setup.Y l e)) := by
        refine (((V.has_withLows lows l).holds.map (Q.red N ∘ f)).mono le_sup_left).congr ?_
        intro e
        rw [Function.comp_apply, hf, resid, pow_one]
        rfl
      refine (View.Knows.of_holds_single hd).weaken fun P =>
        indicator_apply_le' (fun hb => le_max_of_le_left ?_) (fun _ => le_max_right ..)
      rw [Low.dest, real_inner_smul_left, axis_inner, hv]
      exact lowWindow_dest p (by simpa [Window.band] using hb)
    -- Propagate to output.
    have h := T.propagate ho.derived le_rfl hY i
    change (V.withLows lows).Knows Q.q _ _ at h
    -- Homogeneity turns depth one at horizontal one into depth
    -- at least the positive part of the horizontal momentum.
    refine ((h.const_mul (Q.red N γ)).congr ?_).weaken_homogeneous ?_
    · intro e
      rw [← hγ, resid, ← map_mul, mul_sub, ← mul_assoc]
      rfl
    · intro P
      rcases le_or_gt (P 0) 0 with hp | hp
      · exact .inl (max_le hp le_rfl)
      refine .inr ⟨(P 0)⁻¹, inv_pos.mpr hp, ?_⟩
      have hb : (P 0)⁻¹ • P ∈ (lowWindow p).band p.k (3 * p.k) := by
        change (P 0)⁻¹ * P 0 / p.k ∈ (lowWindow p).trims _
        rw [inv_mul_cancel₀ hp.ne']
        exact lowWindow_out p (by omega)
      rw [indicator_of_mem hb, max_eq_left hp.le, inv_mul_cancel₀ hp.ne']
      exact le_rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.lowPropagation_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.lowPropagation_q846_oai
