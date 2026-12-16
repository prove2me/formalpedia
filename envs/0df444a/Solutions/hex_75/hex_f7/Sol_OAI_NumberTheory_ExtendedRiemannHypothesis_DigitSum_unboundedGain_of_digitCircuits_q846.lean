-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.unboundedGain_of_digitCircuits_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T16:23:01.436387+00:00
-- url     : https://prove2.me/submissions/5bde5021-6201-4795-b7ea-f44767790bc5

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Defs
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
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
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
import Mathlib.MeasureTheory.Integral.Gamma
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
import Mathlib.Probability.Distributions.Gaussian.Real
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
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.WithTop
import Definitions.hex_9b.hex_67.Def_OAIQ846ER030
import Definitions.hex_c5.hex_e8.Def_OAIQ846ER032
import Definitions.hex_a9.hex_e4.Def_OAIQ846ER033
import Definitions.hex_1b.hex_1e.Def_OAIQ846ER035
import Theorems.hex_84.hex_b3.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_DigitSum_eventually_margin_q846
import Theorems.hex_57.hex_07.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_DigitSum_high_polylog_q846
import Theorems.hex_8e.hex_f1.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_DigitSum_low_polylog_q846
import Theorems.hex_01.hex_20.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_mul_q846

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
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Angular_Defs
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Two measures on the momentum plane

`angular` (μ) is supported on the unit circle; `radial` (Λ) uses in addition
the distance `r > 0` from the origin with measure `dr/r²`.
Both definitions use the Euclidean `Plane` itself as carrier, to ease writing
integrals and comparing piecewise linear profiles there.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open MeasureTheory OAI.NumberTheory.Transcendence.Tensor

lemma angular_def :
    angular = (2 : ENNReal)⁻¹ • (volume : Measure Plane).toSphere.map Subtype.val := by
  unfold angular
  rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Angular_Basic
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic properties of angular measure

`angular` is the measure on the unit circle assigning to an arc
the volume of its sector in the unit disk. We provide

* `ae_norm_angular`, `Continuous.integrable_angular`;
* `angular_univ`, `angular_real_univ`;
* `angular_pos` (positivity on opens meeting the circle);
* `measurePreserving_angular` (symmetry);
* `angular_real_strip_le` (a linear bound near each direction).
-/

section

open MeasureTheory OAI.NumberTheory.Transcendence.Tensor
open scoped Pointwise RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

lemma ae_norm_angular : ∀ᵐ x ∂angular, ‖x‖ = 1 := by
  rw [angular_def]
  apply Measure.ae_smul_measure
  rw [ae_map_iff measurable_subtype_coe.aemeasurable
    (measurableSet_eq_fun (by fun_prop) measurable_const)]
  exact .of_forall fun x => mem_sphere_zero_iff_norm.mp x.property

lemma _root_.Continuous.integrable_angular {E : Type*} [NormedAddCommGroup E]
    {f : Plane → E} (hf : Continuous f) : Integrable f angular := by
  have h : ∀ᵐ x ∂angular, x ∈ Metric.sphere (0 : Plane) 1 :=
    ae_norm_angular.mono fun _ hx => mem_sphere_zero_iff_norm.mpr hx
  rw [← Measure.restrict_eq_self_of_ae_mem h]
  exact hf.continuousOn.integrableOn_compact (isCompact_sphere _ _)

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Angular_Polar
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Polar integration on Plane

This is a convenience wrapper around the spherical-coordinate change of
variables from Mathlib's `HaarToSphere`, in our carrier and normalization.
-/

section

open MeasureTheory OAI.NumberTheory.Transcendence.Tensor
open scoped ENNReal

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

lemma lintegral_polar {f : Plane → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x = ∫⁻ θ, ∫⁻ r in Set.Ioi (0 : ℝ),
      2 * ENNReal.ofReal r * f (r • θ) ∂volume ∂angular := by
  let e := homeomorphUnitSphereProd Plane
  let F := fun z => f (e.symm z).val
  have he := (volume : Measure Plane).measurePreserving_homeomorphUnitSphereProd
  rw [show Module.finrank ℝ Plane - 1 = 1 by simp [Plane]] at he
  have hF : Measurable F := by unfold F; fun_prop
  have H := he.lintegral_comp hF
  simp only [F, e, Homeomorph.symm_apply_apply] at H
  rw [lintegral_subtype_comap (measurableSet_singleton _).compl f, restrict_compl_singleton]
    at H
  rw [H, lintegral_prod _ hF.aemeasurable, angular_def, lintegral_smul_measure,
    lintegral_map (by fun_prop) measurable_subtype_coe, smul_eq_mul,
    ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_congr fun θ => ?_
  change ∫⁻ r : Set.Ioi (0 : ℝ), f (r.val • θ.val) ∂Measure.volumeIoiPow 1 = _
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  simp only [Pi.mul_apply, pow_one]
  rw [lintegral_subtype_comap measurableSet_Ioi (fun r => ENNReal.ofReal r * f (r • θ.val)),
    ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_congr fun r => ?_
  rw [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

/-- Volume with a radial density, expressed in terms of the corresponding
density `h` in polar coordinates. -/
lemma polar_density {g h : ℝ → ℝ} (hg : Measurable g) (hh : Measurable h)
    (hrel : ∀ r : ℝ, 0 < r → 2 * r * g r = h r) :
    (volume : Measure Plane).withDensity (fun x => ENNReal.ofReal (g ‖x‖)) =
      (angular.prod ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity
        (fun r => ENNReal.ofReal (h r)))).map (fun x => x.2 • x.1) := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf,
    lintegral_polar (by fun_prop), lintegral_map hf (by fun_prop),
    lintegral_prod _ (by fun_prop)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_norm_angular] with θ hθ
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
  simp only [Pi.mul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hθ, mul_one]
  rw [← hrel _ hr, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_ofNat, ← mul_assoc]

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Angular_Gaussian
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

open MeasureTheory ProbabilityTheory OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace
open Real

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

private lemma gaussian_density :
    stdGaussian Plane =
      volume.withDensity (fun x => ENNReal.ofReal (exp (-(1 / 2) * ‖x‖ ^ 2) / (2 * π))) := by
  let ν : Measure Plane :=
    volume.withDensity (fun x => ENNReal.ofReal (exp (-(1 / 2) * ‖x‖ ^ 2) / (2 * π)))
  have key (t : Plane) : charFun ν t = Complex.exp (- (‖t‖ : ℂ) ^ 2 / 2) := by
    rw [charFun_apply, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (.of_forall (fun x => ENNReal.ofReal_lt_top))]
    calc
      _ = ∫ x : Plane, Complex.exp (-(1 / 2) * (‖x‖ : ℂ) ^ 2 + Complex.I * ⟪t, x⟫) / (2 * π) := by
        refine integral_congr_ae (.of_forall fun x => ?_)
        dsimp only
        rw [ENNReal.toReal_ofReal (by positivity), Complex.real_smul, real_inner_comm t,
          Complex.exp_add, mul_comm Complex.I]
        push_cast
        ring
      _ = _ := by
        rw [integral_div, GaussianFourier.integral_cexp_neg_mul_sq_norm_add (by norm_num)]
        norm_num [Plane]
        field_simp
  have : IsFiniteMeasure ν := by
    constructor
    by_contra! h
    have : ν Set.univ = ⊤ := top_unique h
    simpa [charFun_apply, Measure.real, this] using key 0
  exact Measure.ext_of_charFun (ν := ν) (funext fun t => by rw [key, charFun_stdGaussian])

private lemma gamma_integral :
    (∫ x : ℝ in Set.Ioi 0, x ^ 2 * exp (-(1 / 2) * x ^ 2)) = √(2 * π) / 2 := by
  have h := integral_rpow_mul_exp_neg_mul_rpow
    (p := 2) (q := 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  rw [neg_div, show ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num,
    rpow_neg (by norm_num), rpow_add (by norm_num), rpow_one,
    ← sqrt_eq_rpow, sqrt_div (by norm_num), sqrt_one, Gamma_add_one (by norm_num),
    Gamma_one_half_eq] at h
  norm_num only [rpow_ofNat] at h
  rw [h, sqrt_mul (by norm_num)]
  field_simp

lemma gaussian_mul_integral_eq_angular {f : Plane → ℝ} (hf : Measurable f)
    (hom : ∀ t : ℝ, 0 < t → ∀ x, f (t • x) = t * f x) :
    √(2 * π) * ∫ x, f x ∂stdGaussian Plane = ∫ x, f x ∂angular := by
  let h (r : ℝ) := r * exp (-(1 / 2) * r ^ 2) / π
  let ν := (volume.restrict (Set.Ioi 0)).withDensity (fun r => ENNReal.ofReal (h r))
  have hν : ∀ᵐ r ∂ν, 0 < r :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
  rw [gaussian_density, polar_density (g := fun r => exp (-(1 / 2) * r ^ 2) / (2 * π))
    (h := h) (by fun_prop) (by unfold h; fun_prop)
    (by intro r _; unfold h; ring),
    integral_map (by fun_prop) hf.aestronglyMeasurable]
  have aep : ∀ᵐ x ∂angular.prod ν, f (x.2 • x.1) = f x.1 * x.2 :=
    (Measure.quasiMeasurePreserving_snd.ae hν).mono fun x hx => (hom _ hx _).trans (mul_comm ..)
  have hrad : ∫ r, r ∂ν = √(2 * π) / 2 / π := by
    rw [integral_withDensity_eq_integral_toReal_smul (by unfold h; fun_prop)
      (.of_forall fun _ => ENNReal.ofReal_lt_top), ← gamma_integral, ← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
    dsimp [h]
    rw [ENNReal.toReal_ofReal (by positivity)]
    ring
  rw [integral_congr_ae aep, integral_prod_mul f (fun x => x), hrad]
  field_simp
  rw [sq_sqrt (by positivity)]

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Angular_Width
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Width formula and normalization
-/

section

open MeasureTheory OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

/-- Spherical formula for the Gaussian width. -/
lemma width_eq_angular {s : Finset Plane} (hs : s.Nonempty) :
    Flat.width s = ∫ x, s.sup' hs (fun v => ⟪v, x⟫) ∂angular := by
  rw [Flat.Cap.width_eq]
  simp only [Flat.Cap.support, dite_eq_left hs]
  refine gaussian_mul_integral_eq_angular
    (Continuous.finset_sup'_apply hs (fun _ _ => continuous_const.inner continuous_id)).measurable
    fun t ht x => ?_
  simp only [real_inner_smul_right]
  exact (Finset.apply_sup'_eq_sup'_comp hs (t * ·) (fun a b => mul_max_of_nonneg _ _ ht.le)
    (f := fun v => ⟪v, x⟫)).symm

lemma integral_posPart_inner_angular (v : Plane) :
    ∫ x, max ⟪v, x⟫ 0 ∂angular = ‖v‖ := by
  classical
  have h := width_eq_angular (s := {v, 0}) (Finset.insert_nonempty _ _)
  rw [Flat.Cap.width_pair] at h
  simpa [Finset.sup'_insert (Finset.singleton_nonempty _)] using h.symm

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_Geometry_Axis
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false


section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

lemma plane_norm_sq (x : Plane) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  simpa [real_inner_self_eq_norm_sq, ← sq] using plane_inner x x

@[simp] lemma norm_axis : ‖axis‖ = 1 := by
  have h : ‖axis‖ ^ 2 = 1 := by rw [plane_norm_sq]; simp
  nlinarith [norm_nonneg axis]

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Comparison_ApertureMass
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounds on the aperture mass

Rather than computing the numerical value, we use positivity of angular
measure on the interior, which contains a point on the unit circle.
-/

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open MeasureTheory

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

private lemma horizontal_mass : ∫ x : Plane, max (x 0) 0 ∂angular = 1 := by
  simpa only [axis_inner, norm_axis] using integral_posPart_inner_angular axis

lemma ApertureProfile.integral_le_one {F : Plane → ℝ}
    (h : ApertureProfile F) (hF : Integrable F angular) :
    ∫ P, F P ∂angular ≤ 1 := by
  rw [← horizontal_mass]
  exact integral_mono hF (Continuous.integrable_angular (by fun_prop)) h.le

end OAI.NumberTheory.ExtendedRiemannHypothesis
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Label_Holds
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

lemma holds_zero (V : View Plane E) (x : E → X) : V.center.Holds 0 x :=
  .actual fun _ _ h => congrArg x (h.2 rfl)

lemma convex_holds (V : View Plane E) (x : E → X) :
    Convex ℝ {s | V.Holds s x} :=
  fun _ hs _ ht _ _ => Holds.segment hs ht

namespace HoldsOn
variable {S : Set Plane}

lemma convexHull (hx : V.HoldsOn S x) : V.HoldsOn (convexHull ℝ S) x :=
  fun _ hs => convexHull_min (fun {_} h => hx _ h) (V.convex_holds x) hs

lemma pull_center {f : E' → E} {W : View Plane E'}
    (hx : V.center.HoldsOn S x) (h : V.comap f ≤ W.center) :
    W.center.HoldsOn S (fun e => x (f e)) :=
  fun _ hs => (hx _ hs).pull_center h

lemma insert_zero (hx : V.center.HoldsOn S x) :
    V.center.HoldsOn (insert 0 S) x := by
  rintro s (rfl | hs)
  · exact V.holds_zero _
  · exact hx s hs

end HoldsOn

end View
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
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

lemma m_pos : 0 < s.m := s.b_pos.trans_le s.b_le_m

lemma tendsto_b : Tendsto b (large q P) atTop := tendsto_comap

lemma tendsto_m : Tendsto m (large q P) atTop :=
  tendsto_atTop_mono b_le_m tendsto_b

lemma tendsto_b_real : Tendsto (fun s ↦ (s.b : ℝ)) (large q P) atTop :=
  tendsto_natCast_atTop_atTop.comp tendsto_b

end Scale

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Comparison_DigitIndex
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Digit index and precision

Scales use the integer parameter `b` in place of `m^ξ`, so no rounding
is needed for `N`. Precision and test depth as in a:digitprecision.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes

variable {q : ℕ} {sa : ScaleParams}

lemma Primes.Scale.m_le_N (s : Scale q sa) : s.m ≤ s.N :=
  Nat.le_mul_of_pos_right _ (pow_pos s.b_pos _)

lemma Primes.Scale.N_le (s : Scale q sa) : (s.N : ℝ) ≤ (s.m : ℝ) ^ 3 := by
  rw [Scale.N, Nat.cast_mul, Nat.cast_pow, pow_succ' _ 2]
  gcongr
  exact s.b_le_m

namespace Digit

variable {s : Scale q sa}

variable (d : Digit s)

lemma r_low (h : d.low) : d.r = (s.m : ℝ) ^ 5 :=
  ite_eq_left h

lemma R_low (h : d.low) : d.R = (s.m : ℝ) ^ 100 := by
  rw [R, d.r_low h, ← pow_mul]

lemma r_high (h : ¬ d.low) : d.r = s.N - (d.j : ℝ) + Real.log s.m :=
  ite_eq_right h

lemma r_lower : 1 + Real.log s.m ≤ d.r := by
  by_cases h : d.low
  · rw [d.r_low h]
    have hm : (1 : ℝ) ≤ s.m := by exact_mod_cast s.m_pos
    calc
      _ ≤ (s.m : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hm)]
      _ ≤ _ := le_self_pow₀ hm (by decide)
  · rw [d.r_high h]
    exact add_le_add_left
      (le_sub_iff_add_le.mpr (by rw [add_comm]; exact_mod_cast d.lt))
      _

lemma one_le_r : 1 ≤ d.r := by
  have hm : (1 : ℝ) ≤ s.m := by exact_mod_cast s.m_pos
  exact (le_add_of_nonneg_right (Real.log_nonneg hm)).trans d.r_lower

lemma r_pos : 0 < d.r := zero_lt_one.trans_le d.one_le_r

lemma τ_pos : 0 < d.τ := inv_pos.mpr (pow_pos d.r_pos _)

lemma τ_le_one : d.τ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ d.one_le_r)

lemma τ_sq : d.τ ^ 2 = d.R⁻¹ := by
  rw [τ, inv_pow, ← pow_mul, R]

end Digit
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_PL_Pair
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sites with intercepts

`Pair` is also an affine functional on the momentum plane:
`p P = ⟪p.site, P⟫ + p.b`.
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

namespace Pair

variable (p q : Pair) (r : ℝ) (P : Plane)

variable {ι : Type*}

lemma lipschitz : LipschitzWith ‖p.site‖₊ p := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [apply_def, add_sub_add_right_eq_sub, ← inner_sub_right,
    dist_eq_norm]
  exact abs_real_inner_le_norm ..

end Pair
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_PL_Basic
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_toPL _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.loweredDual_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideFacet_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideFacet_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_neg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_pair _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_smul _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_dual _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pricing.adjust_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.norm_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Piecewise affine functions

`PL` functions on the momentum plane are by definition built from affine pairs by finite
lattice operations. Here we develop the basic pointwise vector lattice API on `PL`.
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

namespace IsPL

variable {f g : Plane → ℝ}

lemma exists_lipschitz (hf : IsPL f) : ∃ K, LipschitzWith K f := by
  induction hf with
  | pair p => exact ⟨_, p.lipschitz⟩
  | sup _ _ h k => exact ⟨_, h.choose_spec.max k.choose_spec⟩
  | inf _ _ h k => exact ⟨_, h.choose_spec.min k.choose_spec⟩

end IsPL

namespace PL
variable (f g : PL) (c : ℝ) (P : Plane)

lemma exists_lipschitz : ∃ K, LipschitzWith K f := f.isPL.exists_lipschitz

lemma continuous : Continuous f := f.exists_lipschitz.choose_spec.continuous

instance instContinuousMapClassPlaneReal : ContinuousMapClass PL Plane ℝ where
  map_continuous := continuous

end PL

namespace Pair
variable (p q : Pair) (r : ℝ)

lemma homog (h : p.b = 0) : p.pl.Homog := by
  intro a _ P
  simp [apply_def, h, real_inner_smul_right]

end Pair

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_Geometry_Base
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.instContinuousMapClassPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

lemma hull_eq_sup (s : Finset Plane) : hull s = s.sup seg :=
  eq_of_forall_ge_iff fun _ => by simp [hull_le]

@[simp] lemma hull_insert (x : Plane) (s : Finset Plane) : hull (insert x s) = seg x ⊔ hull s := by
  rw [hull_eq_sup, Finset.sup_insert, hull_eq_sup]

@[simp] lemma hull_empty : hull ∅ = 0 := by simp [hull_eq_sup]

@[simp] lemma seg_zero : seg 0 = 0 := le_antisymm (by simp) (Cell.zero_le _)

/-! ### Minkowski sum and dilation -/

end Cell

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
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

/-- To compute support one can maximize on any generating set, not just vertices. -/
lemma support_of_convexHull (s : Finset Plane) (hs : s.Nonempty)
    (h : convexHull ℝ (s : Set Plane) = K) (P : Plane) :
    K.support P = s.sup' hs (fun x => ⟪x, P⟫) := by
  apply le_antisymm
  · rw [support_le]
    change (K : Set Plane) ⊆ {x | ⟪x, P⟫ ≤ _}
    rw [← h]
    exact convexHull_min (fun _ hx => Finset.le_sup' (fun x => ⟪x, P⟫) hx) (convex_half ..)
  · rw [Finset.sup'_le_iff]
    exact fun x hx => K.inner_le_support (show x ∈ (K : Set Plane) from
      h ▸ subset_convexHull _ _ hx) P

end Cell
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Comparison_LowSignal
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

namespace LowOK
variable [Fintype ι] {lows : ι → Low Q E} {V : View Plane E} {M B : ℝ} {n : ℕ}

lemma mono (h : LowOK V n lows M B) {M' B' : ℝ} (hM : M ≤ M') (hB : B ≤ B') :
    LowOK V n lows M' B' where
  holds := h.holds
  budget := h.budget.trans (by gcongr)
  card := h.card.trans (by gcongr)
  v_le i := (h.v_le i).trans hB
  inv_s_le i := (h.inv_s_le i).trans hB
  card_S_le i := (h.card_S_le i).trans hB

/-- Extend the estimates after pulling back low signals to any extended label context. -/
lemma pull (h : LowOK V n lows M B) {E' : Type} {f : E' → E} {W : View Plane E'}
    (hw : V.comap f ≤ W.center) :
    LowOK W n (fun i => (lows i).comap f) M B where
  holds i := (h.holds i).pull_center hw
  budget := h.budget
  card := h.card
  v_le := h.v_le
  inv_s_le := h.inv_s_le
  card_S_le := h.card_S_le

end LowOK

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Comparison_TagTest
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Digit.instDecidableLow _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Digit.instFinite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Digit.instFintype _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.instCompactSpace _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.instT2Space _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Primes

variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}

variable {Q : DigitPrime K} {s : Scale Q.q sa}
variable {k : Type} [Field k] {A : SpectralAlgebra k s.m} {E ι : Type}

namespace TagTest

variable {F : Type}

variable {t : TagTest Q s A E} {f : E → F} {V : View Plane E} {W : View Plane F}
variable {lows : ι → Low Q E}

/-- Initial conditions inherited if each low signal of the base system occurs
in the extension (and the views are compatible). -/
lemma Good.project_of_mem (h : t.Good V lows)
    (hf : W.comap f ≤ V.center) {ι' : Type} {base : ι' → Low Q F}
    (hlows : ∀ i, ∃ j, lows j = (base i).comap f) :
    (t.project f).Good W base where
  available := h.available.project hf
  low i := by
    obtain ⟨j, hj⟩ := hlows i
    intro P r hr hmem hgap
    have claim := h.low j hr
    rw [hj] at claim
    exact claim hmem hgap

lemma Good.project {base : ι → Low Q F} (h : t.Good V (fun i => (base i).comap f))
    (hf : W.comap f ≤ V.center) : (t.project f).Good W base :=
  h.project_of_mem hf (fun i => ⟨i, rfl⟩)

end TagTest
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_PL_Cvx
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Convex decomposition and recession

Every PL function is a difference of convex PL functions (finite maxima of affine
pairs), hence also a finite minimum of convex PL functions. A positively homogeneous
`f` admits such decompositions with all functions positively homogeneous; to see this we
define recession (`f` at infinity) by replacing each pair by its linear part.
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

namespace PL
variable {ι : Type*} {f g : PL} {a : ℝ}

/-! ### Recession -/

open Filter Topology

lemma recession_inf' {s : Finset ι} (hs : s.Nonempty) (f : ι → PL) :
    (s.inf' hs f).recession = s.inf' hs (fun i => (f i).recession) :=
  map_finset_inf' recessionLat hs f

lemma homog_recession (f : PL) : f.recession.Homog := by
  induction f using PL.induction with
  | pair p => rw [recession_pair]; exact Pair.homog _ rfl
  | sup _ _ h k => rw [recession_sup]; exact h.sup k
  | inf _ _ h k => rw [recession_inf]; exact h.inf k

lemma Cvx.recession (hf : f.Cvx) : f.recession.Cvx := by
  induction hf using Cvx.induction with
  | pair p => rw [recession_pair]; exact Pair.cvx _
  | sup _ _ _ _ h k => rw [recession_sup]; exact h.sup k

lemma Homog.exists_inf'_cvx (hf : f.Homog) :
    ∃ (s : Finset PL) (hs : s.Nonempty), (∀ g ∈ s, Cvx g ∧ Homog g) ∧ f = s.inf' hs id := by
  classical
  obtain ⟨s,hs,h,rfl⟩ := f.exists_inf'_cvx
  refine ⟨s.image recession, hs.image _, ?_, ?_⟩
  · intro _ hg
    obtain ⟨g,hg',rfl⟩ := Finset.mem_image.mp hg
    exact ⟨(h _ hg').recession, g.homog_recession⟩
  · rw [← hf.recession_eq, recession_inf', Finset.inf'_image]
    rfl

end PL
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Read_Profile
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_empty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_insert _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_toPL _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.seg_le _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.seg_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.mass_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.norm_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite-read profiles

A profile is a nonnegative homogeneous PL function on the plane of momenta;
it specifies the directional depth requested in a read.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

namespace Profile

variable (f g : Profile) (p : Plane)

lemma continuous : Continuous f := f.toPL.continuous

instance instContinuousMapClassPlaneReal : ContinuousMapClass Profile Plane ℝ where
  map_continuous := continuous

lemma apply_smul {a : ℝ} (ha : 0 ≤ a) (p : Plane) :
    f (a • p) = a * f p := f.homog _ ha _

lemma scale_apply {a : ℝ} (ha : 0 ≤ a) (p : Plane) :
    f.scale a p = a * f p := by
  change max a 0 * f p = _
  rw [max_eq_left ha]

@[simp] lemma scale_one : f.scale 1 = f := by
  ext; rw [scale_apply _ zero_le_one, one_mul]

@[simp] lemma scale_zero : f.scale 0 = 0 := by
  ext; rw [scale_apply _ le_rfl, zero_mul, zero_apply]

end Profile

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Read_Mask
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.cell_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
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

namespace Profile

@[simp] theorem span_empty : span ∅ = 0 := by simp [span]

@[simp] theorem span_vertices (K : Cell) : span K.vertices = K.profile := by simp [span]

theorem span_le_span {s t : Finset Plane} :
    span s ≤ span t ↔ Cell.hull s ≤ Cell.hull t := Cell.profile_le_profile ..

theorem span_mono : Monotone span :=
  fun _ _ h => span_le_span.mpr <| Cell.hull_le.mpr fun _ hx => Cell.mem_hull (h hx)

variable {ι : Type} [Finite ι] [Nonempty ι] (s : ι → Finset Plane)

theorem le_mask {g : Profile} : g ≤ mask s ↔ ∀ i, g ≤ span (s i) := by
  let := Fintype.ofFinite ι
  simp [mask, Finset.le_inf'_iff]

end Profile

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_Geometry_Width
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instContinuousMapClassPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_le_profile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_toPL _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.cell_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_neg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_smul _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.span_empty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.span_vertices _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Width of cells

Express the Gaussian width as the angular integral of support.
It is thus intrinsic, independent of the finite generating set,
and inherits support's positivity, additivity, and homogeneity.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
namespace Cell

open OAI.NumberTheory.Transcendence.Tensor MeasureTheory Filter
open scoped Real Classical RealInnerProductSpace

variable (K L : Cell)

/-- Angular formula with angular measure normalized as half arc length. -/
lemma width_eq_angular : K.width = ∫ P, K.support P ∂angular := by
  rw [width, OAI.NumberTheory.ExtendedRiemannHypothesis.width_eq_angular K.vertices_nonempty]
  simp_rw [support_eq]

/-- Gaussian width is independent of finite generating set. -/
lemma width_of_convexHull (s : Finset Plane) (h : convexHull ℝ (s : Set Plane) = K) :
    K.width = Flat.width s := by
  have hs : s.Nonempty := by
    rw [← Finset.coe_nonempty, ← convexHull_nonempty_iff (𝕜 := ℝ), h]
    exact K.nonempty
  rw [width_eq_angular, OAI.NumberTheory.ExtendedRiemannHypothesis.width_eq_angular hs]
  simp_rw [support_of_convexHull _ s hs h]

lemma width_hull (s : Finset Plane) : (hull s).width = Flat.width (insert 0 s) :=
  width_of_convexHull _ _ (by rw [coe_hull, Finset.coe_insert])

@[simp] lemma width_zero : width 0 = 0 := by simp [width_eq_angular]

@[simp] lemma width_seg (x : Plane) : (seg x).width = ‖x‖ := by
  simp only [width_eq_angular, support_seg]
  exact integral_posPart_inner_angular x

end Cell
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Primes_Digit_Width
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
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

lemma zero : WidthLE (0 : R) h := by
  intro σ; simpa using (Real.exp_pos h).le

lemma add (hx : WidthLE x h) (hy : WidthLE y k) :
    WidthLE (x + y) (max h k + Real.log 2) :=
  (hx.mono (le_max_left h k)).add_same (hy.mono (le_max_right h k))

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

lemma sum (hf : ∀ i ∈ s, WidthLE (f i) h) :
    WidthLE (∑ i ∈ s, f i) (h + Real.log s.card) := by
  apply sum_of_card hf
  rcases (Nat.cast_nonneg (α := ℝ) s.card).eq_or_lt with he | hp
  · exact he ▸ (Real.exp_pos _).le
  exact (Real.exp_log hp).ge

end Semiring

section Ring

variable {R : Type*} [Ring R] {x y : R} {h k : ℝ}

lemma neg (hx : WidthLE x h) : WidthLE (-x) h := by
  intro σ
  rw [map_neg, norm_neg]
  exact hx σ

lemma sub (hx : WidthLE x h) (hy : WidthLE y k) :
    WidthLE (x - y) (max h k + Real.log 2) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

lemma sub_same (hx : WidthLE x h) (hy : WidthLE y h) :
    WidthLE (x - y) (h + Real.log 2) := by
  rw [sub_eq_add_neg]; exact hx.add_same hy.neg

end Ring

end WidthLE

open NumberField

variable {K : Type*} [Field K] [NumberField K] {x : 𝓞 K} {h : ℝ}

omit [NumberField K] in
lemma WidthLE.embedding (hx : WidthLE x h) (σ : K →+* ℂ) :
    ‖σ x‖ ≤ Real.exp h :=
  hx (σ.comp (algebraMap _ _))

omit [NumberField K] in
lemma WidthLE.place (hx : WidthLE x h) (v : InfinitePlace K) :
    v x ≤ Real.exp h := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact hx.embedding _

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Primes_Digit_Basic
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.equiv_mk _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.red_β _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.res_repOne _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.res_α _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.S_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.budget_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.cell_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.charge_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.h_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.res_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.s_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.v_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.x_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.TagTest.project_l _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.TagTest.project_toCoreTest _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.charge_comap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Generator and representative estimates for the digit prime

If `i*t ≤ j`, `P.quotPow j i t` is the integral quotient
`β_j / β_i ^ t`. This covers, for example, quotients by powers of `α`.
We give its log-width bound with error term `(t+1)*P.C`.
For the case `t = 1`, see `P.quot j i`.

We also include `P.div j x` (exact division by `β_j` for divisible inputs).
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime

open NumberField

variable {K : Type} [Field K] [NumberField K] (P : DigitPrime K)

lemma β_lower (j : ℕ) (σ : 𝓞 K →+* ℂ) :
    Real.exp (j * P.c - P.C) ≤ ‖σ (P.β j)‖ :=
  P.β_lower' j σ

lemma β_dvd_β {i j : ℕ} (h : i ≤ j) : P.β i ∣ P.β j := by
  rw [← Ideal.span_singleton_le_span_singleton, P.span_β, P.span_β]
  exact Ideal.pow_le_pow_right h

/-! ### Exact division by generator powers -/

lemma mul_divPow {i t} {x} (h : P.β i ^ t ∣ x) :
    P.β i ^ t * P.divPow i t x = x := by
  rw [divPow, dite_eq_left h]
  exact (Classical.choose_spec h).symm

/-- A width bound after division by a generator power.
If division wasn't exact, the result holds trivially since the function returned zero. -/
lemma width_divPow (i t) {x} {h} (hx : WidthLE x h) :
    WidthLE (P.divPow i t x) (h - t * (i * P.c - P.C)) := by
  by_cases hd : P.β i ^ t ∣ x
  · intro σ
    rw [Real.exp_sub, le_div_iff₀' (Real.exp_pos _), Real.exp_nat_mul]
    refine (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Real.exp_pos _).le (P.β_lower i σ) _) (norm_nonneg _)).trans ?_
    rw [← norm_pow, ← map_pow, ← norm_mul, ← map_mul, P.mul_divPow hd]
    exact hx σ
  · rw [divPow, dite_eq_right hd]
    exact WidthLE.zero

lemma mul_div {j} {x} (h : P.β j ∣ x) :
    P.β j * P.div j x = x := by
  simpa [div] using P.mul_divPow (i := j) (t := 1) (x := x) (by simpa)

lemma width_div (j) {x} {h} (hx : WidthLE x h) :
    WidthLE (P.div j x) (h - j * P.c + P.C) := by
  exact (P.width_divPow j 1 hx).mono (by push_cast; exact le_of_eq (by ring))

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime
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

namespace Scale

theorem div (x y : ℝ) (s : Bool) (n d : Nat) (t : Bool) (p q : Nat)
    (h : Scale x 1 s n d) (g : Scale y 1 t p q) : Scale (x / y) 1 (s != t) (n * q) (d * p) := by
  rw [div_eq_mul_inv]; exact mul_q846 _ _ _ _ _ _ _ _ h (inv _ _ _ _ g)

end Scale

theorem log_two_false :
    69 ⋆ₗ 1 < 100 ⋆ₗ L false 2 ∧ 100 ⋆ₗ L false 2 < 70 ⋆ₗ 1 := by
  simp [RealTerm.scale, L_eq, den]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem rpow_rules (b : Bool) (x y : ℝ) :
    (0 ≤ x → 0 ≤ x ^ y) ∧ (0 < x → 0 < x ^ y) ∧
    (0 ≤ x → L b (x ^ y) = y * L b x) ∧
    (0 ≤ y → y ≤ 0 → x ^ y = 1) ∧
    (0 ≤ x → x ≤ 0 → y < 0 → x ^ y = 0) ∧
    (0 ≤ x → x ≤ 0 → 0 < y → x ^ y = 0) := by
  refine ⟨fun h => Real.rpow_nonneg h _, fun h => Real.rpow_pos_of_pos h _, ?_,
    fun h k => by simp [le_antisymm k h],
    fun h k l => by rw [le_antisymm k h, Real.zero_rpow l.ne],
    fun h k l => by rw [le_antisymm k h, Real.zero_rpow l.ne']⟩
  intro h
  rcases h.eq_or_lt with h|h
  · by_cases e : y = 0
    · simp [e, L_eq]
    · simp [← h, Real.zero_rpow e, L_eq]
  · rw [L_eq, L_eq, Real.log_rpow h, mul_div_assoc]

theorem sqrt_rule (x : ℝ) :
    Real.sqrt x = (max 0 x) ^ (1 / (2 : ℝ)) := by
  rw [← Real.sqrt_eq_rpow]
  rcases le_total 0 x with h|h
  · rw [max_eq_right h]
  · rw [max_eq_left h, Real.sqrt_eq_zero_of_nonpos h, Real.sqrt_zero]

section Natural
variable (m n : ℕ)

theorem nat_floor (x : ℝ) :
    (⌊x⌋₊ : ℝ) ≤ max x 0 ∧ x < (⌊x⌋₊ : ℝ) +ₗ 1 := by
  refine ⟨?_, Nat.lt_floor_add_one x⟩
  rcases le_total x 0 with h|h
  · simp [Nat.floor_of_nonpos h]
  · rw [max_eq_left h]; exact Nat.floor_le h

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

theorem wideHead (x : ℝ) (h : Wide b t n x) : t < x := by
  cases n <;> unfold Wide at h
  · exact h
  · exact h.1

theorem wideTail (x : ℝ) (h : Wide b t (n + 1) x) : Wide b t n (Rules.L b x) := by
  rw [Wide] at h
  exact h.2

theorem costSpecs (t : ℝ) (n : ℕ) (x : ℝ) (h : costOf n x ≤ t) :
    RealTerm.scale n x ≤ t ∧ RealTerm.scale n (RealTerm.neg x) ≤ t := by
  refine ⟨(le_abs_self _).trans h, ?_⟩
  rw [RealTerm.scale, RealTerm.neg, mul_neg]
  exact (neg_le_abs _).trans h

theorem envelopeLeft (t x y : ℝ) (h : envelope x y ≤ t) : x ≤ t :=
  (le_max_left x y).trans h
theorem envelopeRight (t x y : ℝ) (h : envelope x y ≤ t) : y ≤ t :=
  (le_max_right x y).trans h

end OAI.NumberTheory.Transcendence.Arith.Scl.Asym
end
end

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl

noncomputable section
section
namespace RealTerm

theorem reflex (a : ℝ) : a ≤ a := le_refl _

end RealTerm
end
end

end OAI.NumberTheory.Transcendence.Arith.Scl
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

theorem gapR (d x y a b : ℝ) (e : d * x = a) (f : d * y = b) :
    b = a + d * (y - x) := by rw [mul_sub, e, f]; ring

theorem grew (x y : ℝ) (h : x < y) : 0 < y - x := sub_pos.mpr h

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

theorem eqComp (x y z : ℝ) (e : x = y) (f : y = z) : x = z := e.trans f

end OAI.NumberTheory.Transcendence.Arith.Scl
end

section
-- module Solutions.OAIQ846ER.Transcendence_Shared_GenericPoint
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Working at a generic point

Shared tactic to organize asymptotic arguments in the project. Think
of it as `filter_upwards` with deferred choice of the filter sets,
or a little bit like working in a nonstandard extension (but **everything here
is just a finite intersection of filter sets**).

Use `generic_point i => ...` to prove a goal `∀ᶠ i in L, P i`. It introduces
`i`; continue proving `P i`. Later in the block, to use an eventual fact
`h : ∀ᶠ i in L, Q i` from the outer context:

* `have hi := event_here i h` gives `hi : Q i`.
* Alternatively use tactic `it_suffices_eventually i` on goal `Q i`; continue
  proving `∀ᶠ i in L, Q i` in the **outer** context.

Example (also import Mathlib.Order.Filter.AtTopBot.Basic):

```
open Filter

example : ∀ᶠ i : ℕ in atTop, ∀ᶠ j : ℕ in atTop, 1 ≤ j := by
  generic_point i =>
    generic_point j =>
      have hi := event_here i (eventually_ge_atTop 1)
      apply hi.trans
      it_suffices_eventually j
      exact eventually_ge_atTop i
```

## Usage details

* `generic_point i` focuses. Finish inside its block. Can nest.
* `event_here i (...)`: term in parentheses **elaborated back in the
  outer context**, where you started `generic_point i`. So beware
  shadowed names. Syntax like `event_here i h` for an identifier.
  Doesn't propagate expected type to the argument in general; make
  sure the event term can be elaborated.
* Use with a goal syntactically `∀ᶠ` and no unsolved metavariables;
  similarly for eventual facts. (Use `show` / `change` as necessary.)
* Calls must be in the active `generic_point` scope, with a local context
  extending the one it introduced. E.g., **avoid cases/revert/subst/clearing
  on the pre-block variables** (can break dependency/access). Prefer
  destructuring them before starting. Usually fine to do cases on variables
  introduced later. Don't rely on elaborate combinations with tactics
  that transform the local context.
* **Bind the result before passing to other tactics.** E.g.:
  `have hi := event_here i h; simp only [hi]`, **not** `simp only [event_here i h]`.
  As with anything assigning existing metavariables, don't use inside
  arguments to tactics which may postpone, use temporary metavariable state,
  discard assignments, etc. E.g. the second form with `simp` can cause kernel
  errors (`simp` elaborates lemmas in temporary state and can discard
  assignments needed to typecheck them). Likewise don't use
  `it_suffices_eventually` (or automation using this API) inside such arguments.
* Slot count: by default 64 calls for the given generic point; can set
  with e.g. `generic_point 128 i => ...`.
* If other trouble interacting with tactics, try moving calls earlier.
  Ultimately you can always use `filter_upwards` explicitly.

## Implementation

Improvement on proving many local estimates as lemmas just to thread
them through `filter_upwards` at the beginning. This tactic works by
preallocating a pool of holes (metavariables for events, i.e., sets
bundled with proofs of filter membership) and doing a `filter_upwards` with
their intersection. Inside the block, we have a local proof (marked
implementation detail) of membership of `i` in that event. To
`event_here` one of our events we assign a free slot and project.
The metavariable mechanism checks scope, plus of course kernel
checking of final proofs.

Storage: balanced binary tree of slots; left child of root is a reserved
slot used for querying the outer scope. Internal tactics inspect this tree to
find the scope and to locate free slots. See `getGenericPoints`,
`Generic.inOuterCtx`, `Generic.takeEvent`.
-/

namespace OAI.NumberTheory.Transcendence.Shared.GenericPoint

section

open Filter

universe u

namespace Internal

section

variable {α : Type u} {l : Filter α}

/-- The entry point rule. -/
theorem enter {p : α → Prop} (events : Event l)
    (proof : ∀ i, At events i → p i) : l.Eventually p :=
  events.proof.mono fun i hi => proof i ⟨hi⟩

/-- Like `id`. Keeps the event input syntactically in the returned proof term
(e.g. for metavariable collection). -/
theorem here {p : α → Prop} (_ : l.Eventually p) (i : α) (h : p i) : p i :=
  h

end

end Internal


end

end OAI.NumberTheory.Transcendence.Shared.GenericPoint
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_DigitSum_Estimates
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scalar estimates for accumulating digits

We use the manuscript's precision level at *each* index independently.
We don't need the additional reduction to just three circuits.
The tail is controlled directly: any polynomial in `log(k+log m)`
at depth `k = N - j ≥ 1` from the end
is absorbed by `c k + (log m)^(1/4)`, even leaving room for inexpensive
summation. We allow a bounded cumulative expenditure, charging both price
errors and log-width errors against the same `1/k^2` schedule.

`D` denotes the uniform digit size/error constant in `HasDigitCircuits`
(not a site). `Fits` says the width bounds can cover both initialization
and each step.

Asymptotic estimates here use the `scl` tactic from OAI.NumberTheory.Transcendence.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum

open Primes Real Filter

lemma slack_nonneg (m : ℕ) : 0 ≤ slack m :=
  sqrt_nonneg _

lemma credit_nonneg {N j : ℕ} (h : j ≤ N) : 0 ≤ credit N j :=
  div_nonneg (by norm_num) (add_nonneg (sub_nonneg.mpr (by exact_mod_cast h)) (by norm_num))

lemma credit_end (N : ℕ) : credit N N = 2 := by simp [credit]

private lemma credit_step {N j : ℕ} (h : j < N) :
    credit N j + 1 / ((N : ℝ) - j) ^ 2 ≤ credit N (j + 1) := by
  have h' : (j : ℝ) + 1 ≤ N := by exact_mod_cast h
  unfold credit
  push_cast
  rw [← sub_sub, sub_add_cancel]
  have hpos : 0 < (N : ℝ) - j := by linarith
  field_simp
  linarith

/-- Adding a vector/signal of log width `z` costs at most the credit increment. -/
private lemma add_exp_le {N j : ℕ} (h : j < N) {w z : ℝ}
    (hz : z + log (((N : ℝ) - j) ^ 2) ≤ w) :
    exp (w + credit N j) + exp z ≤ exp (w + credit N (j + 1)) := by
  have ht : 0 < ((N : ℝ) - j) ^ 2 :=
    pow_pos (sub_pos.mpr (by exact_mod_cast h)) _
  let t := 1 / ((N : ℝ) - j) ^ 2
  have hz' : exp z ≤ exp (w + credit N j) * t := by
    dsimp [t]
    rw [← mul_div_assoc, mul_one, le_div_iff₀ ht]
    nth_rw 1 [← exp_log ht]
    rw [← Real.exp_add, exp_le_exp]
    exact hz.trans (le_add_of_nonneg_right (credit_nonneg h.le))
  calc
    _ ≤ exp (w + credit N j) + exp (w + credit N j) * t := by gcongr
    _ ≤ exp (w + credit N j) * exp t := by
      rw [← mul_one_add]
      gcongr
      linarith [Real.add_one_le_exp t]
    _ ≤ _ := by
      rw [← Real.exp_add, exp_le_exp, add_assoc]
      exact add_le_add le_rfl (credit_step h)

variable {sa : ScaleParams}

/-- Pay one unit of normalized digit losses with a credit increment. -/
lemma credit_step_τ {q : ℕ} {s : Scale q sa} (d : Digit s) :
    credit s.N d.j + d.τ ≤ credit s.N (d.j + 1) := by
  apply le_trans _ (credit_step d.lt)
  rw [Digit.τ, ← one_div]
  have hk : 0 < (s.N : ℝ) - d.j := sub_pos.mpr (by exact_mod_cast d.lt)
  have hm : 1 ≤ (s.m : ℝ) := by exact_mod_cast s.m_pos
  have hr : (s.N : ℝ) - d.j ≤ d.r := by
    by_cases hd : d.low
    · rw [d.r_low hd]
      exact (sub_le_self _ (by positivity)).trans <|
        s.N_le.trans (pow_le_pow_right₀ hm (by decide))
    · rw [d.r_high hd]
      exact le_add_of_nonneg_right (Real.log_nonneg hm)
  refine add_le_add le_rfl (one_div_le_one_div_of_le (by positivity) ?_)
  exact (pow_le_pow_left₀ hk.le hr 2).trans (pow_le_pow_right₀ d.one_le_r (by decide))

variable {K : Type} [Field K] [NumberField K]
variable (Q : DigitPrime K)

private theorem ec81416_4772_1_13 :
    ∀ (c y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT c (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT c (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE c (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE c (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → @LE.le Real Real.instLE c (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false c) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false c) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false c

private theorem ec81416_4772_1_33 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec81416_4772_1_105 :
    ∀ (b c : Real), @LT.lt Real Real.instLT ec81416_4772_1_79 b → @LE.le Real Real.instLE b c → @LT.lt Real Real.instLT ec81416_4772_1_79 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec81416_4772_1_79

private theorem ec81416_4772_1_302 :
    ∀ (c C : Real), @LE.le Real Real.instLE (ec81416_4772_1_300 c C) (ec81416_4772_1_300 c C) :=
  fun (c C : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex (ec81416_4772_1_300 c C)

private theorem ec81416_4772_1_306 :
    ∀ (c C x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec81416_4772_1_300 c C) → @LE.le Real Real.instLE y (ec81416_4772_1_300 c C) :=
  fun (c C : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight (ec81416_4772_1_300 c C)

private theorem ec81416_4772_1_309 :
    ∀ (c C x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec81416_4772_1_300 c C) → @LE.le Real Real.instLE x (ec81416_4772_1_300 c C) :=
  fun (c C : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft (ec81416_4772_1_300 c C)

private theorem ec81416_4772_1_314 :
    ∀ (c C : Real) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec81416_4772_1_300 c C) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec81416_4772_1_300 c C) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (c C : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.false (ec81416_4772_1_300 c C)

private theorem ec81416_4772_1_315 :
    ∀ (c C x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) (ec81416_4772_1_300 c C) → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) (ec81416_4772_1_300 c C)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) (ec81416_4772_1_300 c C)) :=
  fun (c C : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs (ec81416_4772_1_300 c C) (nat_lit 1048576)

private theorem ec81416_4772_1_316 :
    ∀ (c C c_1 : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4772_1_300 c C) → @LT.lt Real Real.instLT (ec81416_4772_1_300 c C) c_1 → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c_1 :=
  fun (c C : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4772_1_300 c C)

private theorem ec81416_4772_1_317 :
    ∀ (c C : Real) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec81416_4772_1_300 c C) n x → @LT.lt Real Real.instLT (ec81416_4772_1_300 c C) x :=
  fun (c C : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false (ec81416_4772_1_300 c C)

private theorem ec81416_4772_1_326 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec81416_4772_1_38 ec81416_4772_1_283 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec81416_4772_1_38 ec81416_4772_1_283) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4772_1_38 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec81416_4772_1_38 ec81416_4772_1_283

private theorem ec81416_4772_1_327 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec81416_4772_1_38 ec81416_4772_1_283 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec81416_4772_1_38 ec81416_4772_1_283) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4772_1_38 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec81416_4772_1_38 ec81416_4772_1_283

private theorem ec81416_4772_1_328 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec81416_4772_1_38 ec81416_4772_1_283 ec81416_4772_1_38 ec81416_4772_1_283 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec81416_4772_1_38 ec81416_4772_1_283

private theorem ec81416_4772_1_332 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec81416_4772_1_329 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec81416_4772_1_329 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec81416_4772_1_329

private theorem ec81416_4772_1_333 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec81416_4772_1_329 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec81416_4772_1_329 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec81416_4772_1_329

private theorem ec81416_4772_1_384 :
    ∀ (c C : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec81416_4772_1_35 (ec81416_4772_1_366 c C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec81416_4772_1_35 (ec81416_4772_1_366 c C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4772_1_35 d) :=
  fun (c C : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4194308) ec81416_4772_1_35 (ec81416_4772_1_366 c C)

private theorem ec81416_4772_1_385 :
    ∀ (c C : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec81416_4772_1_35 (ec81416_4772_1_366 c C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec81416_4772_1_35 (ec81416_4772_1_366 c C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4772_1_35 d) :=
  fun (c C : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4194308) ec81416_4772_1_35 (ec81416_4772_1_366 c C)

private theorem ec81416_4772_1_389 :
    ∀ (c C : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec81416_4772_1_35 (ec81416_4772_1_366 c C) ec81416_4772_1_35 (ec81416_4772_1_366 c C) :=
  fun (c C : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4194308) ec81416_4772_1_35 (ec81416_4772_1_366 c C)

private theorem ec81416_4772_1_420 :
    ∀ (c C : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_4772_1_61 (ec81416_4772_1_408 c C) ec81416_4772_1_61 (ec81416_4772_1_408 c C) :=
  fun (c C : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12582916) ec81416_4772_1_61 (ec81416_4772_1_408 c C)

private theorem ec81416_4772_1_422 :
    ∀ (c C : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_4772_1_61 (ec81416_4772_1_408 c C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec81416_4772_1_61 (ec81416_4772_1_408 c C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4772_1_61 d) :=
  fun (c C : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12582916) ec81416_4772_1_61 (ec81416_4772_1_408 c C)

private theorem ec81416_4772_1_423 :
    ∀ (c C : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_4772_1_61 (ec81416_4772_1_408 c C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec81416_4772_1_61 (ec81416_4772_1_408 c C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4772_1_61 d) :=
  fun (c C : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12582916) ec81416_4772_1_61 (ec81416_4772_1_408 c C)

private theorem ec81416_4772_1_424 :
    ∀ (c C : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_4772_1_61 (ec81416_4772_1_408 c C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_4772_1_61 (ec81416_4772_1_408 c C) d t :=
  fun (c C : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12582916) ec81416_4772_1_61 (ec81416_4772_1_408 c C)

private theorem ec81416_4772_1_426 :
    ∀ (c C x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_421 c C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_421 c C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (c C : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4772_1_421 c C)

private theorem ec81416_4772_1_427 :
    ∀ (c C x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_421 c C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_421 c C) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_421 c C) (Nat.add k l) Bool.false :=
  fun (c C : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_4772_1_421 c C)

private theorem ec81416_4772_1_465 :
    ∀ (c C : Real), @LE.le Real Real.instLE (ec81416_4772_1_109 c C) (ec81416_4772_1_300 c C) :=
  fun (c C : Real) ↦ ec81416_4772_1_306 c C ec81416_4772_1_249 (ec81416_4772_1_109 c C) (ec81416_4772_1_302 c C)

private theorem ec81416_4772_1_466 :
    ∀ (c C : Real), @LE.le Real Real.instLE ec81416_4772_1_249 (ec81416_4772_1_300 c C) :=
  fun (c C : Real) ↦ ec81416_4772_1_309 c C ec81416_4772_1_249 (ec81416_4772_1_109 c C) (ec81416_4772_1_302 c C)

private theorem ec81416_4772_1_468 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec81416_4772_1_38 ec81416_4772_1_283 ec81416_4772_1_24 ec81416_4772_1_150 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec81416_4772_1_38 ec81416_4772_1_283 ec81416_4772_1_24 ec81416_4772_1_201 ec81416_4772_1_150 ec81416_4772_1_328

private theorem ec81416_4772_1_498 :
    ∀ (c C : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec81416_4772_1_35 (ec81416_4772_1_366 c C) ec81416_4772_1_15 ec81416_4772_1_140 :=
  fun (c C : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4194308) ec81416_4772_1_35 (ec81416_4772_1_366 c C) ec81416_4772_1_15 (ec81416_4772_1_300 c C) ec81416_4772_1_140 (ec81416_4772_1_389 c C)

private theorem ec81416_4772_1_513 :
    ∀ (c C : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_4772_1_61 (ec81416_4772_1_408 c C) ec81416_4772_1_42 ec81416_4772_1_271 :=
  fun (c C : Real) ↦ ec81416_4772_1_424 c C ec81416_4772_1_42 (ec81416_4772_1_300 c C) ec81416_4772_1_271 (ec81416_4772_1_420 c C)

private theorem ec81416_4772_1_523 :
    ∀ (c C : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_4772_1_61 (ec81416_4772_1_408 c C) ec81416_4772_1_26 ec81416_4772_1_135 :=
  fun (c C : Real) ↦ ec81416_4772_1_424 c C ec81416_4772_1_26 ec81416_4772_1_198 ec81416_4772_1_135 (ec81416_4772_1_513 c C)

private theorem ec81416_4772_1_536 :
    ∀ (c C : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4772_1_300 c C) :=
  fun (c C : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4772_1_300 c C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4194308) ec81416_4772_1_35 (ec81416_4772_1_366 c C) (Nat.add ec81416_4772_1_155 ec81416_4772_1_194) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4772_1_300 c C) (nat_lit 0) (ec81416_4772_1_48 ec81416_4772_1_15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec81416_4772_1_390 c C)) (ec81416_4772_1_384 c C ec81416_4772_1_15 (ec81416_4772_1_300 c C) ec81416_4772_1_140 (ec81416_4772_1_389 c C)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4772_1_390 c C) ec81416_4772_1_155 ec81416_4772_1_194 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4772_1_390 c C) ec81416_4772_1_96 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4772_1_390 c C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4772_1_52 (nat_lit 0) ec81416_4772_1_70 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_4772_1_390 c C)) (ec81416_4772_1_385 c C (nat_lit 1) ec81416_4772_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec81416_4772_1_498 c C)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_4772_1_390 c C) ec81416_4772_1_93 (ec81416_4772_1_300 c C) ec81416_4772_1_115 ec81416_4772_1_100 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4772_1_390 c C) ec81416_4772_1_52 ec81416_4772_1_65 (nat_lit 1048576) (ec81416_4772_1_384 c C (nat_lit 1) ec81416_4772_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec81416_4772_1_498 c C))) (ec81416_4772_1_385 c C ec81416_4772_1_15 (ec81416_4772_1_300 c C) ec81416_4772_1_140 (ec81416_4772_1_389 c C)) (ec81416_4772_1_315 c C ec81416_4772_1_52 (ec81416_4772_1_309 c C ec81416_4772_1_76 ec81416_4772_1_202 (ec81416_4772_1_466 c C))).1)))

private theorem ec81416_4772_1_537 :
    ∀ (c C : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_4772_1_61 (ec81416_4772_1_408 c C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec81416_4772_1_61 (ec81416_4772_1_408 c C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4772_1_61 d) :=
  fun (c C : Real) ↦ ec81416_4772_1_422 c C

private theorem ec81416_4772_1_538 :
    ∀ (c C : Real) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec81416_4772_1_300 c C) n x → @LT.lt Real Real.instLT (ec81416_4772_1_300 c C) x :=
  fun (c C : Real) ↦ ec81416_4772_1_317 c C

private theorem ec81416_4772_1_539 :
    ∀ (c C : Real), @LE.le Real Real.instLE (ec81416_4772_1_109 c C) (ec81416_4772_1_300 c C) :=
  fun (c C : Real) ↦ ec81416_4772_1_465 c C

private theorem ec81416_4772_1_542 :
    ∀ (c C : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_4772_1_61 (ec81416_4772_1_408 c C) ec81416_4772_1_42 ec81416_4772_1_271 :=
  fun (c C : Real) ↦ ec81416_4772_1_513 c C

private theorem ec81416_4772_1_543 :
    ∀ (c C : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_4772_1_61 (ec81416_4772_1_408 c C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec81416_4772_1_61 (ec81416_4772_1_408 c C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4772_1_61 d) :=
  fun (c C : Real) ↦ ec81416_4772_1_423 c C

private theorem ec81416_4772_1_544 :
    ∀ (c C : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4772_1_300 c C) :=
  fun (c C : Real) ↦ ec81416_4772_1_536 c C

private theorem ec81416_4772_1_545 :
    ∀ (c C x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_421 c C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_421 c C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (c C : Real) ↦ ec81416_4772_1_426 c C

private theorem ec81416_4772_1_547 :
    ∀ (c C x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) (ec81416_4772_1_300 c C) → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) (ec81416_4772_1_300 c C)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) (ec81416_4772_1_300 c C)) :=
  fun (c C : Real) ↦ ec81416_4772_1_315 c C

private theorem ec81416_4772_1_548 :
    ∀ (c C : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_4772_1_61 (ec81416_4772_1_408 c C) ec81416_4772_1_26 ec81416_4772_1_135 :=
  fun (c C : Real) ↦ ec81416_4772_1_523 c C

private theorem ec81416_4772_1_549 :
    ∀ (c C c_1 : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4772_1_300 c C) → @LT.lt Real Real.instLT (ec81416_4772_1_300 c C) c_1 → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c_1 :=
  fun (c C : Real) ↦ ec81416_4772_1_316 c C

private theorem ec81416_4772_1_550 :
    ∀ (c C : Real) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec81416_4772_1_300 c C) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec81416_4772_1_300 c C) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (c C : Real) ↦ ec81416_4772_1_314 c C

private theorem ec81416_4772_1_552 :
    ∀ (c C x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec81416_4772_1_300 c C) → @LE.le Real Real.instLE y (ec81416_4772_1_300 c C) :=
  fun (c C : Real) ↦ ec81416_4772_1_306 c C

private theorem ec81416_4772_1_553 :
    ∀ (c C x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_421 c C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_421 c C) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_421 c C) (Nat.add k l) Bool.false :=
  fun (c C : Real) ↦ ec81416_4772_1_427 c C

private theorem ec81416_4772_1_554 :
    ∀ (c C : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_4772_1_61 (ec81416_4772_1_408 c C) ec81416_4772_1_61 (ec81416_4772_1_408 c C) :=
  fun (c C : Real) ↦ ec81416_4772_1_420 c C

private theorem ec81416_4772_1_558 :
    ∀ (c : Real) (m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4772_1_19 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c (ec81416_4772_1_19 m))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → @LT.lt Real Real.instLT (ec81416_4772_1_19 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c (ec81416_4772_1_19 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT c (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4772_1_19 m) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c (ec81416_4772_1_19 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT c (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec81416_4772_1_19 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c (ec81416_4772_1_19 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4772_1_19 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c (ec81416_4772_1_19 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → @LE.le Real Real.instLE (ec81416_4772_1_19 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c (ec81416_4772_1_19 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE c (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4772_1_19 m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c (ec81416_4772_1_19 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE c (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec81416_4772_1_19 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c (ec81416_4772_1_19 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → @LE.le Real Real.instLE c (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c (ec81416_4772_1_19 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4772_1_19 m) → @LE.le Real Real.instLE (ec81416_4772_1_19 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c (ec81416_4772_1_19 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c (ec81416_4772_1_19 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c (ec81416_4772_1_19 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false c) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4772_1_19 m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c (ec81416_4772_1_19 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c (ec81416_4772_1_19 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false c) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4772_1_19 m)))))))))))))) :=
  fun (c : Real) (m : Nat) ↦ ec81416_4772_1_13 c (ec81416_4772_1_19 m)

private theorem ec81416_4772_1_560 :
    ∀ (m : Nat), @Eq Real (Real.sqrt (ec81416_4772_1_551 m)) (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (@Max.max Real Real.instMax (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4772_1_551 m)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sqrt_rule (ec81416_4772_1_551 m)

private theorem ec81416_4772_1_562 :
    ∀ (m : Nat), And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (@Nat.floor Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder Real.instFloorRing) (ec81416_4772_1_557 m))) (@Max.max Real Real.instMax (ec81416_4772_1_557 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) (@LT.lt Real Real.instLT (ec81416_4772_1_557 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast (@Nat.floor Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder Real.instFloorRing) (ec81416_4772_1_557 m))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_floor (ec81416_4772_1_557 m)

private theorem ec81416_4772_1_563 :
    ∀ (m : Nat), And (@LE.le Real Real.instLE ec81416_4772_1_49 (@Max.max Real Real.instMax ec81416_4772_1_49 (ec81416_4772_1_551 m))) (And (@LE.le Real Real.instLE (ec81416_4772_1_551 m) (@Max.max Real Real.instMax ec81416_4772_1_49 (ec81416_4772_1_551 m))) (And (@LE.le Real Real.instLE ec81416_4772_1_49 (ec81416_4772_1_551 m) → @Eq Real (@Max.max Real Real.instMax ec81416_4772_1_49 (ec81416_4772_1_551 m)) (ec81416_4772_1_551 m)) (@LE.le Real Real.instLE (ec81416_4772_1_551 m) ec81416_4772_1_49 → @Eq Real (@Max.max Real Real.instMax ec81416_4772_1_49 (ec81416_4772_1_551 m)) ec81416_4772_1_49))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.max_rules ec81416_4772_1_49 (ec81416_4772_1_551 m)

private theorem ec81416_4772_1_568 :
    ∀ (m : Nat), And (@LE.le Real Real.instLE (ec81416_4772_1_551 m) (@Max.max Real Real.instMax ec81416_4772_1_49 (ec81416_4772_1_551 m))) (And (@LE.le Real Real.instLE ec81416_4772_1_49 (ec81416_4772_1_551 m) → @Eq Real (@Max.max Real Real.instMax ec81416_4772_1_49 (ec81416_4772_1_551 m)) (ec81416_4772_1_551 m)) (@LE.le Real Real.instLE (ec81416_4772_1_551 m) ec81416_4772_1_49 → @Eq Real (@Max.max Real Real.instMax ec81416_4772_1_49 (ec81416_4772_1_551 m)) ec81416_4772_1_49)) :=
  fun (m : Nat) ↦ (ec81416_4772_1_563 m).2

private theorem ec81416_4772_1_569 :
    ∀ (m : Nat), @LE.le Real Real.instLE ec81416_4772_1_49 (@Max.max Real Real.instMax ec81416_4772_1_49 (ec81416_4772_1_551 m)) :=
  fun (m : Nat) ↦ (ec81416_4772_1_563 m).1

private theorem ec81416_4772_1_577 :
    ∀ (i : Real) (m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4772_1_19 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4772_1_555 i) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4772_1_19 m) (ec81416_4772_1_555 i))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4772_1_19 m) → @LT.lt Real Real.instLT (ec81416_4772_1_555 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4772_1_19 m) (ec81416_4772_1_555 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec81416_4772_1_19 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4772_1_555 i) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4772_1_19 m) (ec81416_4772_1_555 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec81416_4772_1_19 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec81416_4772_1_555 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4772_1_19 m) (ec81416_4772_1_555 i))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4772_1_19 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4772_1_555 i) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4772_1_19 m) (ec81416_4772_1_555 i))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4772_1_19 m) → @LE.le Real Real.instLE (ec81416_4772_1_555 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4772_1_19 m) (ec81416_4772_1_555 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec81416_4772_1_19 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4772_1_555 i) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4772_1_19 m) (ec81416_4772_1_555 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec81416_4772_1_19 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec81416_4772_1_555 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4772_1_19 m) (ec81416_4772_1_555 i))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4772_1_19 m) → @LE.le Real Real.instLE (ec81416_4772_1_19 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4772_1_19 m) (ec81416_4772_1_555 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4772_1_555 i) → @LE.le Real Real.instLE (ec81416_4772_1_555 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4772_1_19 m) (ec81416_4772_1_555 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4772_1_19 m) (ec81416_4772_1_555 i)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4772_1_19 m) (ec81416_4772_1_555 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4772_1_19 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4772_1_555 i)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4772_1_19 m) (ec81416_4772_1_555 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4772_1_19 m) (ec81416_4772_1_555 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4772_1_19 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4772_1_555 i)))))))))))))) :=
  fun (i : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec81416_4772_1_19 m) (ec81416_4772_1_555 i)

private theorem ec81416_4772_1_579 :
    ∀ (i : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) i → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) i ec81416_4772_1_34)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) i ec81416_4772_1_34)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec81416_4772_1_34 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false i))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) i → @LE.le Real Real.instLE i (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) i ec81416_4772_1_34) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (i : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false i ec81416_4772_1_34 ((by decide +kernel))).2

private theorem ec81416_4772_1_583 :
    ∀ (m : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4772_1_561 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4772_1_561 m) ec81416_4772_1_262)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4772_1_561 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4772_1_561 m) ec81416_4772_1_262)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4772_1_561 m) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4772_1_561 m) ec81416_4772_1_262)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec81416_4772_1_262 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4772_1_561 m)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec81416_4772_1_262 → @LE.le Real Real.instLE ec81416_4772_1_262 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4772_1_561 m) ec81416_4772_1_262) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4772_1_561 m) → @LE.le Real Real.instLE (ec81416_4772_1_561 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT ec81416_4772_1_262 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4772_1_561 m) ec81416_4772_1_262) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4772_1_561 m) → @LE.le Real Real.instLE (ec81416_4772_1_561 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec81416_4772_1_262 → @Eq Real (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4772_1_561 m) ec81416_4772_1_262) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.rpow_rules Bool.false (ec81416_4772_1_561 m) ec81416_4772_1_262

private theorem ec81416_4772_1_585 :
    ∀ (c : Real) (m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4772_1_572 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c (ec81416_4772_1_572 m))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → @LT.lt Real Real.instLT (ec81416_4772_1_572 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c (ec81416_4772_1_572 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT c (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4772_1_572 m) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c (ec81416_4772_1_572 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT c (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec81416_4772_1_572 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c (ec81416_4772_1_572 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4772_1_572 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c (ec81416_4772_1_572 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → @LE.le Real Real.instLE (ec81416_4772_1_572 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c (ec81416_4772_1_572 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE c (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4772_1_572 m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c (ec81416_4772_1_572 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE c (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec81416_4772_1_572 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c (ec81416_4772_1_572 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → @LE.le Real Real.instLE c (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c (ec81416_4772_1_572 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4772_1_572 m) → @LE.le Real Real.instLE (ec81416_4772_1_572 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c (ec81416_4772_1_572 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c (ec81416_4772_1_572 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c (ec81416_4772_1_572 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false c) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4772_1_572 m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c (ec81416_4772_1_572 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) c (ec81416_4772_1_572 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false c) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4772_1_572 m)))))))))))))) :=
  fun (c : Real) (m : Nat) ↦ ec81416_4772_1_13 c (ec81416_4772_1_572 m)

private theorem ec81416_4772_1_588 :
    ∀ (i : Real), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) i ec81416_4772_1_34)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec81416_4772_1_34 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false i)) :=
  fun (i : Real) ↦ (ec81416_4772_1_579 i).2.1

private theorem ec81416_4772_1_589 :
    ∀ (i : Real) (m : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4772_1_19 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4772_1_555 i) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4772_1_19 m) (ec81416_4772_1_555 i))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4772_1_19 m) → @LE.le Real Real.instLE (ec81416_4772_1_555 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4772_1_19 m) (ec81416_4772_1_555 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec81416_4772_1_19 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4772_1_555 i) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4772_1_19 m) (ec81416_4772_1_555 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec81416_4772_1_19 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec81416_4772_1_555 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4772_1_19 m) (ec81416_4772_1_555 i))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4772_1_19 m) → @LE.le Real Real.instLE (ec81416_4772_1_19 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4772_1_19 m) (ec81416_4772_1_555 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4772_1_555 i) → @LE.le Real Real.instLE (ec81416_4772_1_555 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4772_1_19 m) (ec81416_4772_1_555 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4772_1_19 m) (ec81416_4772_1_555 i)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4772_1_19 m) (ec81416_4772_1_555 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4772_1_19 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4772_1_555 i)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4772_1_19 m) (ec81416_4772_1_555 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4772_1_19 m) (ec81416_4772_1_555 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4772_1_19 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4772_1_555 i)))))))))) :=
  fun (i : Real) (m : Nat) ↦ (ec81416_4772_1_577 i m).2.2.2.2

private theorem ec81416_4772_1_593 :
    ∀ (c i : Real) (m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4772_1_571 i m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4772_1_571 i m) c)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4772_1_571 i m) → @LT.lt Real Real.instLT c (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4772_1_571 i m) c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec81416_4772_1_571 i m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4772_1_571 i m) c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec81416_4772_1_571 i m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT c (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4772_1_571 i m) c)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4772_1_571 i m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4772_1_571 i m) c)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4772_1_571 i m) → @LE.le Real Real.instLE c (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4772_1_571 i m) c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec81416_4772_1_571 i m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4772_1_571 i m) c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec81416_4772_1_571 i m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE c (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4772_1_571 i m) c)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4772_1_571 i m) → @LE.le Real Real.instLE (ec81416_4772_1_571 i m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4772_1_571 i m) c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → @LE.le Real Real.instLE c (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4772_1_571 i m) c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4772_1_571 i m) c) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4772_1_571 i m) c)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4772_1_571 i m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false c))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4772_1_571 i m) c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4772_1_571 i m) c)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4772_1_571 i m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false c))))))))))))) :=
  fun (c i : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec81416_4772_1_571 i m) c

private theorem ec81416_4772_1_597 :
    ∀ (m : Nat), @Eq Real (ec81416_4772_1_592 m) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4772_1_592 m) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec81416_4772_1_592 m)

private theorem ec81416_4772_1_600 :
    ∀ (c i : Real) (m : Nat) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec81416_4772_1_582 c i m)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec81416_4772_1_582 c i m))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec81416_4772_1_582 c i m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 2) y) :=
  fun (c i : Real) (m : Nat) ↦ ec81416_4772_1_33 (nat_lit 2) (ec81416_4772_1_582 c i m)

private theorem ec81416_4772_1_604 :
    ∀ (c i : Real) (m : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4772_1_571 i m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4772_1_571 i m) c)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4772_1_571 i m) → @LE.le Real Real.instLE c (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4772_1_571 i m) c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec81416_4772_1_571 i m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4772_1_571 i m) c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec81416_4772_1_571 i m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE c (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4772_1_571 i m) c)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4772_1_571 i m) → @LE.le Real Real.instLE (ec81416_4772_1_571 i m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4772_1_571 i m) c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → @LE.le Real Real.instLE c (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4772_1_571 i m) c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4772_1_571 i m) c) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4772_1_571 i m) c)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4772_1_571 i m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false c))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4772_1_571 i m) c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4772_1_571 i m) c)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4772_1_571 i m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false c))))))))) :=
  fun (c i : Real) (m : Nat) ↦ (ec81416_4772_1_593 c i m).2.2.2.2

private theorem ec81416_4772_1_614 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18014261066334208) ec81416_4772_1_43 (ec81416_4772_1_603 m) ec81416_4772_1_43 (ec81416_4772_1_603 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 18014261066334208) ec81416_4772_1_43 (ec81416_4772_1_603 m)

private theorem ec81416_4772_1_618 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18014261066334208) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18014261066334208) ec81416_4772_1_43 (ec81416_4772_1_603 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18014261066334208) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18014261066334208) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18014261066334208) ec81416_4772_1_43 (ec81416_4772_1_603 m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4772_1_43 d) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 18014261066334208) ec81416_4772_1_43 (ec81416_4772_1_603 m)

private theorem ec81416_4772_1_619 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18014261066334208) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18014261066334208) ec81416_4772_1_43 (ec81416_4772_1_603 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18014261066334208) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18014261066334208) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18014261066334208) ec81416_4772_1_43 (ec81416_4772_1_603 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4772_1_43 d) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 18014261066334208) ec81416_4772_1_43 (ec81416_4772_1_603 m)

private theorem ec81416_4772_1_620 :
    ∀ (i : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec81416_4772_1_108 (ec81416_4772_1_609 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec81416_4772_1_108 (ec81416_4772_1_609 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4772_1_108 d) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 83888720) ec81416_4772_1_108 (ec81416_4772_1_609 i)

private theorem ec81416_4772_1_622 :
    ∀ (m : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4772_1_561 m) ec81416_4772_1_262) :=
  fun (m : Nat) ↦ (ec81416_4772_1_583 m).1 (ec81416_4772_1_569 m)

private theorem ec81416_4772_1_623 :
    ∀ (i : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec81416_4772_1_108 (ec81416_4772_1_609 i) ec81416_4772_1_108 (ec81416_4772_1_609 i) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 83888720) ec81416_4772_1_108 (ec81416_4772_1_609 i)

private theorem ec81416_4772_1_624 :
    ∀ (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_613 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_613 m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_613 m) (Nat.add k l) Bool.true :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4772_1_613 m)

private theorem ec81416_4772_1_626 :
    ∀ (i : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec81416_4772_1_108 (ec81416_4772_1_609 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec81416_4772_1_108 (ec81416_4772_1_609 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4772_1_108 d) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 83888720) ec81416_4772_1_108 (ec81416_4772_1_609 i)

private theorem ec81416_4772_1_627 :
    ∀ (i : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec81416_4772_1_108 (ec81416_4772_1_609 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec81416_4772_1_108 (ec81416_4772_1_609 i) d t :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 83888720) ec81416_4772_1_108 (ec81416_4772_1_609 i)

private theorem ec81416_4772_1_628 :
    ∀ (i : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_625 i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_625 i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_625 i) (Nat.add k l) (Bool.or s t) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4772_1_625 i)

private theorem ec81416_4772_1_630 :
    ∀ (i x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_625 i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_625 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4772_1_625 i)

private theorem ec81416_4772_1_631 :
    ∀ (i : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_625 i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_625 i) (Nat.mul (Nat.succ n) k) s :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4772_1_625 i)

private theorem ec81416_4772_1_633 :
    ∀ (m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4772_1_561 m) ec81416_4772_1_262)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec81416_4772_1_262 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4772_1_561 m))) :=
  fun (m : Nat) ↦ (ec81416_4772_1_583 m).2.2.1 (ec81416_4772_1_569 m)

private theorem ec81416_4772_1_634 :
    ∀ (i x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_625 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_625 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4772_1_625 i)

private theorem ec81416_4772_1_635 :
    ∀ (i x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_625 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_625 i) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_625 i) (Nat.add k l) Bool.true :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4772_1_625 i)

private theorem ec81416_4772_1_640 :
    ∀ (c C i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i → ec81416_4772_1_323 c C i :=
  fun (c C i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i) ↦ @id (ec81416_4772_1_323 c C i) (@OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.here Real ec81416_4772_1_8 (ec81416_4772_1_335 c C) (ec81416_4772_1_361 c C) i genericMarker.1.2.1.1.1.1)

private theorem ec81416_4772_1_643 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18014261066334216) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18014261066334216) ec81416_4772_1_67 (ec81416_4772_1_637 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18014261066334216) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18014261066334216) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18014261066334216) ec81416_4772_1_67 (ec81416_4772_1_637 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4772_1_67 d) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 18014261066334216) ec81416_4772_1_67 (ec81416_4772_1_637 m)

private theorem ec81416_4772_1_645 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18014261066334216) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18014261066334216) ec81416_4772_1_67 (ec81416_4772_1_637 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18014261066334216) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18014261066334216) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18014261066334216) ec81416_4772_1_67 (ec81416_4772_1_637 m) d t :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 18014261066334216) ec81416_4772_1_67 (ec81416_4772_1_637 m)

private theorem ec81416_4772_1_646 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18014261066334216) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18014261066334216) ec81416_4772_1_67 (ec81416_4772_1_637 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18014261066334216) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18014261066334216) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18014261066334216) ec81416_4772_1_67 (ec81416_4772_1_637 m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4772_1_67 d) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 18014261066334216) ec81416_4772_1_67 (ec81416_4772_1_637 m)

private theorem ec81416_4772_1_647 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18014261066334216) ec81416_4772_1_67 (ec81416_4772_1_637 m) ec81416_4772_1_67 (ec81416_4772_1_637 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 18014261066334216) ec81416_4772_1_67 (ec81416_4772_1_637 m)

private theorem ec81416_4772_1_648 :
    ∀ (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_644 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_644 m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_644 m) (Nat.add k l) Bool.true :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4772_1_644 m)

private theorem ec81416_4772_1_649 :
    ∀ (i : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 549756076036) ec81416_4772_1_60 (ec81416_4772_1_642 i) ec81416_4772_1_60 (ec81416_4772_1_642 i) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 549756076036) ec81416_4772_1_60 (ec81416_4772_1_642 i)

private theorem ec81416_4772_1_650 :
    ∀ (i : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 549756076036) ec81416_4772_1_60 (ec81416_4772_1_642 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 549756076036) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 549756076036) ec81416_4772_1_60 (ec81416_4772_1_642 i) d t :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 549756076036) ec81416_4772_1_60 (ec81416_4772_1_642 i)

private theorem ec81416_4772_1_652 :
    ∀ (i : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 549756076036) ec81416_4772_1_60 (ec81416_4772_1_642 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 549756076036) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 549756076036) ec81416_4772_1_60 (ec81416_4772_1_642 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4772_1_60 d) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 549756076036) ec81416_4772_1_60 (ec81416_4772_1_642 i)

private theorem ec81416_4772_1_653 :
    ∀ (i : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 549756076036) ec81416_4772_1_60 (ec81416_4772_1_642 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 549756076036) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 549756076036) ec81416_4772_1_60 (ec81416_4772_1_642 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4772_1_60 d) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 549756076036) ec81416_4772_1_60 (ec81416_4772_1_642 i)

private theorem ec81416_4772_1_655 :
    ∀ (i x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_651 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_651 i) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_651 i) (Nat.add k l) Bool.true :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4772_1_651 i)

private theorem ec81416_4772_1_656 :
    ∀ (i x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_651 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_651 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4772_1_651 i)

private theorem ec81416_4772_1_657 :
    ∀ (m : Nat), @LE.le Real Real.instLE (ec81416_4772_1_621 m) (ec81416_4772_1_557 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec81416_4772_1_557 m) (ec81416_4772_1_621 m) (ec81416_4772_1_560 m)

private theorem ec81416_4772_1_658 :
    ∀ (c C i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec81416_4772_1_300 c C) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false i) :=
  fun (c C i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i) ↦ ec81416_4772_1_550 c C (nat_lit 2) i (ec81416_4772_1_640 c C i genericMarker)

private theorem ec81416_4772_1_659 :
    ∀ (i : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_651 i) ec81416_4772_1_52 ec81416_4772_1_120 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_651 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec81416_4772_1_52) (Nat.mul n ec81416_4772_1_120) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4772_1_651 i) ec81416_4772_1_52 ec81416_4772_1_120

private theorem ec81416_4772_1_662 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549751619596) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 549751619596) ec81416_4772_1_57 (ec81416_4772_1_654 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549751619596) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 549751619596) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 549751619596) ec81416_4772_1_57 (ec81416_4772_1_654 m) d t :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 549751619596) ec81416_4772_1_57 (ec81416_4772_1_654 m)

private theorem ec81416_4772_1_663 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 549751619596) ec81416_4772_1_57 (ec81416_4772_1_654 m) ec81416_4772_1_57 (ec81416_4772_1_654 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 549751619596) ec81416_4772_1_57 (ec81416_4772_1_654 m)

private theorem ec81416_4772_1_664 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549751619596) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 549751619596) ec81416_4772_1_57 (ec81416_4772_1_654 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549751619596) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 549751619596) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 549751619596) ec81416_4772_1_57 (ec81416_4772_1_654 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4772_1_57 d) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 549751619596) ec81416_4772_1_57 (ec81416_4772_1_654 m)

private theorem ec81416_4772_1_665 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549751619596) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 549751619596) ec81416_4772_1_57 (ec81416_4772_1_654 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549751619596) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 549751619596) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 549751619596) ec81416_4772_1_57 (ec81416_4772_1_654 m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4772_1_57 d) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 549751619596) ec81416_4772_1_57 (ec81416_4772_1_654 m)

private theorem ec81416_4772_1_666 :
    ∀ (m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_660 m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_660 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4772_1_660 m)

private theorem ec81416_4772_1_668 :
    ∀ (c C i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero i :=
  fun (c C i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i) ↦ ec81416_4772_1_549 c C i (ec81416_4772_1_544 c C) (ec81416_4772_1_538 c C (nat_lit 3) i (ec81416_4772_1_640 c C i genericMarker))

private theorem ec81416_4772_1_669 :
    ∀ (c C i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec81416_4772_1_300 c C) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4772_1_540 i)) :=
  fun (c C i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i) ↦ ec81416_4772_1_550 c C (nat_lit 1) (ec81416_4772_1_540 i) (ec81416_4772_1_658 c C i genericMarker)

private theorem ec81416_4772_1_671 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18014261066334208) ec81416_4772_1_43 (ec81416_4772_1_603 m) ec81416_4772_1_2 ec81416_4772_1_146 :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 18014261066334208) ec81416_4772_1_43 (ec81416_4772_1_603 m) ec81416_4772_1_2 (ec81416_4772_1_572 m) ec81416_4772_1_146 (ec81416_4772_1_614 m)

private theorem ec81416_4772_1_672 :
    ∀ (i : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec81416_4772_1_108 (ec81416_4772_1_609 i) ec81416_4772_1_58 ec81416_4772_1_352 :=
  fun (i : Real) ↦ ec81416_4772_1_627 i ec81416_4772_1_58 (ec81416_4772_1_578 i) ec81416_4772_1_352 (ec81416_4772_1_623 i)

private theorem ec81416_4772_1_674 :
    ∀ (c C i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i → ∀ (m : Nat), ec81416_4772_1_21 i (ec81416_4772_1_19 m) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4772_1_19 m) :=
  fun (c C i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i) (m : Nat) (a : ec81416_4772_1_21 i (ec81416_4772_1_19 m)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero i (ec81416_4772_1_19 m) (ec81416_4772_1_668 c C i genericMarker) a

private theorem ec81416_4772_1_676 :
    ∀ (c C i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i → ∀ (m : Nat), ec81416_4772_1_21 i (ec81416_4772_1_19 m) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false i) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4772_1_19 m)) :=
  fun (c C i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i) (m : Nat) (a : ec81416_4772_1_21 i (ec81416_4772_1_19 m)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false i (ec81416_4772_1_19 m) a (ec81416_4772_1_668 c C i genericMarker)

private theorem ec81416_4772_1_679 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18014261070790660) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18014261070790660) ec81416_4772_1_64 (ec81416_4772_1_675 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18014261070790660) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18014261070790660) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18014261070790660) ec81416_4772_1_64 (ec81416_4772_1_675 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4772_1_64 d) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 18014261070790660) ec81416_4772_1_64 (ec81416_4772_1_675 m)

private theorem ec81416_4772_1_680 :
    ∀ (c C i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i → @LT.lt Real Real.instLT (ec81416_4772_1_300 c C) (ec81416_4772_1_567 i) :=
  fun (c C i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i) ↦ ec81416_4772_1_538 c C (nat_lit 1) (ec81416_4772_1_567 i) (ec81416_4772_1_669 c C i genericMarker)

private theorem ec81416_4772_1_681 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18014261070790660) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18014261070790660) ec81416_4772_1_64 (ec81416_4772_1_675 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18014261070790660) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18014261070790660) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18014261070790660) ec81416_4772_1_64 (ec81416_4772_1_675 m) d t :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 18014261070790660) ec81416_4772_1_64 (ec81416_4772_1_675 m)

private theorem ec81416_4772_1_683 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18014261070790660) ec81416_4772_1_64 (ec81416_4772_1_675 m) ec81416_4772_1_64 (ec81416_4772_1_675 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 18014261070790660) ec81416_4772_1_64 (ec81416_4772_1_675 m)

private theorem ec81416_4772_1_684 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18014261070790660) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18014261070790660) ec81416_4772_1_64 (ec81416_4772_1_675 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18014261070790660) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18014261070790660) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18014261070790660) ec81416_4772_1_64 (ec81416_4772_1_675 m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4772_1_64 d) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 18014261070790660) ec81416_4772_1_64 (ec81416_4772_1_675 m)

private theorem ec81416_4772_1_685 :
    ∀ (c C i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4772_1_540 i) :=
  fun (c C i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i) ↦ ec81416_4772_1_549 c C (ec81416_4772_1_540 i) (ec81416_4772_1_544 c C) (ec81416_4772_1_538 c C (nat_lit 2) (ec81416_4772_1_540 i) (ec81416_4772_1_658 c C i genericMarker))

private theorem ec81416_4772_1_686 :
    ∀ (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_678 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_678 m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_678 m) (Nat.add k l) Bool.true :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4772_1_678 m)

private theorem ec81416_4772_1_687 :
    ∀ (m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_678 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_678 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4772_1_678 m)

private theorem ec81416_4772_1_688 :
    ∀ (m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_678 m) ec81416_4772_1_52 ec81416_4772_1_97 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_678 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec81416_4772_1_52) (Nat.mul n ec81416_4772_1_97) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4772_1_678 m) ec81416_4772_1_52 ec81416_4772_1_97

private theorem ec81416_4772_1_689 :
    ∀ (m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 1) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec81416_4772_1_594 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec81416_4772_1_575 m))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec81416_4772_1_594 m) (ec81416_4772_1_575 m) Bool.false (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec81416_4772_1_262 (ec81416_4772_1_575 m) Bool.false (nat_lit 1) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.div ec81416_4772_1_52 ec81416_4772_1_198 Bool.false (nat_lit 1) (nat_lit 1) Bool.false (nat_lit 2) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))))

private theorem ec81416_4772_1_692 :
    ∀ (c C i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4772_1_540 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_4772_1_540 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (c C i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec81416_4772_1_540 i)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4772_1_540 i) (ec81416_4772_1_685 c C i genericMarker))

private theorem ec81416_4772_1_693 :
    ∀ (c C i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4772_1_567 i) :=
  fun (c C i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i) ↦ ec81416_4772_1_549 c C (ec81416_4772_1_567 i) (ec81416_4772_1_544 c C) (ec81416_4772_1_680 c C i genericMarker)

private theorem ec81416_4772_1_695 :
    ∀ (i : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec81416_4772_1_108 (ec81416_4772_1_609 i) ec81416_4772_1_36 ec81416_4772_1_221 :=
  fun (i : Real) ↦ ec81416_4772_1_627 i ec81416_4772_1_36 ec81416_4772_1_201 ec81416_4772_1_221 (ec81416_4772_1_672 i)

private theorem ec81416_4772_1_696 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18014261066334216) ec81416_4772_1_67 (ec81416_4772_1_637 m) ec81416_4772_1_40 (ec81416_4772_1_598 m) :=
  fun (m : Nat) ↦ ec81416_4772_1_645 m ec81416_4772_1_40 (ec81416_4772_1_557 m) (ec81416_4772_1_598 m) (ec81416_4772_1_647 m)

private theorem ec81416_4772_1_698 :
    ∀ (i : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 549756076036) ec81416_4772_1_60 (ec81416_4772_1_642 i) ec81416_4772_1_32 (ec81416_4772_1_591 i) :=
  fun (i : Real) ↦ ec81416_4772_1_650 i ec81416_4772_1_32 (ec81416_4772_1_578 i) (ec81416_4772_1_591 i) (ec81416_4772_1_649 i)

private theorem ec81416_4772_1_702 :
    ∀ (c i : Real) (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908686800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669908686800) ec81416_4772_1_203 (ec81416_4772_1_700 c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908686800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908686800) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669908686800) ec81416_4772_1_203 (ec81416_4772_1_700 c i m) d t :=
  fun (c i : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 483570327845851669908686800) ec81416_4772_1_203 (ec81416_4772_1_700 c i m)

private theorem ec81416_4772_1_704 :
    ∀ (c i : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669908686800) ec81416_4772_1_203 (ec81416_4772_1_700 c i m) ec81416_4772_1_203 (ec81416_4772_1_700 c i m) :=
  fun (c i : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 483570327845851669908686800) ec81416_4772_1_203 (ec81416_4772_1_700 c i m)

private theorem ec81416_4772_1_705 :
    ∀ (c i : Real) (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908686800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669908686800) ec81416_4772_1_203 (ec81416_4772_1_700 c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908686800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908686800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669908686800) ec81416_4772_1_203 (ec81416_4772_1_700 c i m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4772_1_203 d) :=
  fun (c i : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 483570327845851669908686800) ec81416_4772_1_203 (ec81416_4772_1_700 c i m)

private theorem ec81416_4772_1_706 :
    ∀ (c i : Real) (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908686800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669908686800) ec81416_4772_1_203 (ec81416_4772_1_700 c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908686800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908686800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669908686800) ec81416_4772_1_203 (ec81416_4772_1_700 c i m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4772_1_203 d) :=
  fun (c i : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 483570327845851669908686800) ec81416_4772_1_203 (ec81416_4772_1_700 c i m)

private theorem ec81416_4772_1_707 :
    ∀ (c i : Real) (m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_703 c i m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_703 c i m) (Nat.mul (Nat.succ n) k) s :=
  fun (c i : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4772_1_703 c i m)

private theorem ec81416_4772_1_708 :
    ∀ (c i : Real) (m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_703 c i m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_703 c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (c i : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4772_1_703 c i m)

private theorem ec81416_4772_1_709 :
    ∀ (c i : Real) (m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_703 c i m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_703 c i m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_703 c i m) (Nat.add k l) (Bool.or s t) :=
  fun (c i : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4772_1_703 c i m)

private theorem ec81416_4772_1_710 :
    ∀ (c i : Real) (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_703 c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_703 c i m) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_703 c i m) (Nat.add k l) Bool.false :=
  fun (c i : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_4772_1_703 c i m)

private theorem ec81416_4772_1_711 :
    ∀ (c i : Real) (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_703 c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_703 c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_703 c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (c i : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec81416_4772_1_703 c i m)

private theorem ec81416_4772_1_712 :
    ∀ (c i : Real) (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_703 c i m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_703 c i m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_703 c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (c i : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec81416_4772_1_703 c i m)

private theorem ec81416_4772_1_713 :
    ∀ (c i : Real) (m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_703 c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_703 c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (c i : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4772_1_703 c i m)

private theorem ec81416_4772_1_714 :
    ∀ (c i : Real) (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_703 c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_703 c i m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_703 c i m) (Nat.add k l) Bool.true :=
  fun (c i : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4772_1_703 c i m)

private theorem ec81416_4772_1_715 :
    ∀ (c i : Real) (m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_703 c i m) ec81416_4772_1_52 ec81416_4772_1_224 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_703 c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec81416_4772_1_52) (Nat.mul n ec81416_4772_1_224) :=
  fun (c i : Real) (m : Nat) ↦ ec81416_4772_1_708 c i m ec81416_4772_1_52 ec81416_4772_1_224

private theorem ec81416_4772_1_717 :
    ∀ (i : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec81416_4772_1_108 (ec81416_4772_1_609 i) ec81416_4772_1_7 ec81416_4772_1_134 :=
  fun (i : Real) ↦ ec81416_4772_1_627 i ec81416_4772_1_7 ec81416_4772_1_89 ec81416_4772_1_134 (ec81416_4772_1_695 i)

private theorem ec81416_4772_1_719 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 549751619596) ec81416_4772_1_57 (ec81416_4772_1_654 m) ec81416_4772_1_44 (ec81416_4772_1_606 m) :=
  fun (m : Nat) ↦ ec81416_4772_1_662 m ec81416_4772_1_44 (ec81416_4772_1_594 m) (ec81416_4772_1_606 m) (ec81416_4772_1_663 m)

private theorem ec81416_4772_1_721 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18014261066334216) ec81416_4772_1_67 (ec81416_4772_1_637 m) ec81416_4772_1_14 ec81416_4772_1_153 :=
  fun (m : Nat) ↦ ec81416_4772_1_645 m ec81416_4772_1_14 (ec81416_4772_1_572 m) ec81416_4772_1_153 (ec81416_4772_1_696 m)

private theorem ec81416_4772_1_722 :
    ∀ (c C i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i → ∀ (m : Nat), ec81416_4772_1_21 i (ec81416_4772_1_19 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4772_1_19 m) (ec81416_4772_1_555 i)) :=
  fun (c C i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i) (m : Nat) (a : ec81416_4772_1_21 i (ec81416_4772_1_19 m)) ↦ (ec81416_4772_1_577 i m).1 (ec81416_4772_1_674 c C i genericMarker m a) ((ec81416_4772_1_579 i).1 (ec81416_4772_1_668 c C i genericMarker))

private theorem ec81416_4772_1_725 :
    ∀ (c C i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i → ∀ (m : Nat), ec81416_4772_1_21 i (ec81416_4772_1_19 m) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4772_1_540 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4772_1_559 m)) :=
  fun (c C i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i) (m : Nat) (a : ec81416_4772_1_21 i (ec81416_4772_1_19 m)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec81416_4772_1_540 i) (ec81416_4772_1_559 m) (ec81416_4772_1_676 c C i genericMarker m a) (ec81416_4772_1_685 c C i genericMarker)

private theorem ec81416_4772_1_726 :
    ∀ (c C i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i → ∀ (m : Nat), ec81416_4772_1_21 i (ec81416_4772_1_19 m) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4772_1_559 m) :=
  fun (c C i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i) (m : Nat) (a : ec81416_4772_1_21 i (ec81416_4772_1_19 m)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4772_1_540 i) (ec81416_4772_1_559 m) (ec81416_4772_1_685 c C i genericMarker) (ec81416_4772_1_676 c C i genericMarker m a)

private theorem ec81416_4772_1_727 :
    ∀ (i : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec81416_4772_1_108 (ec81416_4772_1_609 i)) ec81416_4772_1_52 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4772_1_108 (nat_lit 1)) :=
  fun (i : Real) ↦ ec81416_4772_1_626 i (nat_lit 1) ec81416_4772_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720)) (ec81416_4772_1_717 i)

private theorem ec81416_4772_1_728 :
    ∀ (i : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 549756076036) ec81416_4772_1_60 (ec81416_4772_1_642 i) ec81416_4772_1_5 ec81416_4772_1_151 :=
  fun (i : Real) ↦ ec81416_4772_1_650 i ec81416_4772_1_5 (ec81416_4772_1_567 i) ec81416_4772_1_151 (ec81416_4772_1_698 i)

private theorem ec81416_4772_1_729 :
    ∀ (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (C i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i → ∀ (m : Nat), ec81416_4772_1_21 i (ec81416_4772_1_19 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4772_1_571 i m) c) :=
  fun (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (C i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i) (m : Nat) (a : ec81416_4772_1_21 i (ec81416_4772_1_19 m)) ↦ (ec81416_4772_1_593 c i m).1 (ec81416_4772_1_722 c C i genericMarker m a) hc

private theorem ec81416_4772_1_730 :
    ∀ (c C i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i → ∀ (m : Nat), ec81416_4772_1_21 i (ec81416_4772_1_19 m) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4772_1_19 m) (ec81416_4772_1_555 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4772_1_19 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4772_1_555 i))) :=
  fun (c C i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i) (m : Nat) (a : ec81416_4772_1_21 i (ec81416_4772_1_19 m)) ↦ (ec81416_4772_1_589 i m).2.2.2.2.2.2.1 (ec81416_4772_1_722 c C i genericMarker m a)

private theorem ec81416_4772_1_733 :
    ∀ (c C i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i → ∀ (m : Nat), ec81416_4772_1_21 i (ec81416_4772_1_19 m) → @Eq Real (@Max.max Real Real.instMax ec81416_4772_1_49 (ec81416_4772_1_551 m)) (ec81416_4772_1_551 m) :=
  fun (c C i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i) (m : Nat) (a : ec81416_4772_1_21 i (ec81416_4772_1_19 m)) ↦ (ec81416_4772_1_568 m).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4772_1_559 m) (ec81416_4772_1_726 c C i genericMarker m a))

private theorem ec81416_4772_1_735 :
    ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18014261066334216) ec81416_4772_1_67 (ec81416_4772_1_637 m)) ec81416_4772_1_52 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4772_1_67 (nat_lit 1)) :=
  fun (m : Nat) ↦ ec81416_4772_1_646 m (nat_lit 1) ec81416_4772_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18014261066334216)) (ec81416_4772_1_721 m)

private theorem ec81416_4772_1_737 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 549751619596) ec81416_4772_1_57 (ec81416_4772_1_654 m) ec81416_4772_1_16 ec81416_4772_1_137 :=
  fun (m : Nat) ↦ ec81416_4772_1_662 m ec81416_4772_1_16 (ec81416_4772_1_575 m) ec81416_4772_1_137 (ec81416_4772_1_719 m)

private theorem ec81416_4772_1_738 :
    ∀ (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (C i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i → ∀ (m : Nat), ec81416_4772_1_21 i (ec81416_4772_1_19 m) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4772_1_571 i m) c)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4772_1_571 i m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false c)) :=
  fun (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (C i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i) (m : Nat) (a : ec81416_4772_1_21 i (ec81416_4772_1_19 m)) ↦ (ec81416_4772_1_604 c i m).2.2.2.2.2.2.1 (ec81416_4772_1_729 c hc C i genericMarker m a)

private theorem ec81416_4772_1_741 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18014261070790660) ec81416_4772_1_64 (ec81416_4772_1_675 m) ec81416_4772_1_37 (ec81416_4772_1_638 m) :=
  fun (m : Nat) ↦ ec81416_4772_1_681 m ec81416_4772_1_37 (ec81416_4772_1_636 m) (ec81416_4772_1_638 m) (ec81416_4772_1_683 m)

private theorem ec81416_4772_1_742 :
    ∀ (i : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 549756076036) ec81416_4772_1_60 (ec81416_4772_1_642 i)) ec81416_4772_1_52 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4772_1_60 (nat_lit 1)) :=
  fun (i : Real) ↦ ec81416_4772_1_653 i (nat_lit 1) ec81416_4772_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 549756076036)) (ec81416_4772_1_728 i)

private theorem ec81416_4772_1_751 :
    ∀ (c C i : Real) (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 498460498416925526939744929155514372) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_259 (ec81416_4772_1_749 c C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 498460498416925526939744929155514372) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 498460498416925526939744929155514372) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_259 (ec81416_4772_1_749 c C i m) d t :=
  fun (c C i : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_259 (ec81416_4772_1_749 c C i m)

private theorem ec81416_4772_1_752 :
    ∀ (c C i : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_259 (ec81416_4772_1_749 c C i m) ec81416_4772_1_259 (ec81416_4772_1_749 c C i m) :=
  fun (c C i : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_259 (ec81416_4772_1_749 c C i m)

private theorem ec81416_4772_1_753 :
    ∀ (c C i : Real) (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 498460498416925526939744929155514372) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_259 (ec81416_4772_1_749 c C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 498460498416925526939744929155514372) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 498460498416925526939744929155514372) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_259 (ec81416_4772_1_749 c C i m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4772_1_259 d) :=
  fun (c C i : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_259 (ec81416_4772_1_749 c C i m)

private theorem ec81416_4772_1_754 :
    ∀ (c C i : Real) (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 498460498416925526939744929155514372) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_259 (ec81416_4772_1_749 c C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 498460498416925526939744929155514372) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 498460498416925526939744929155514372) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_259 (ec81416_4772_1_749 c C i m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4772_1_259 d) :=
  fun (c C i : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_259 (ec81416_4772_1_749 c C i m)

private theorem ec81416_4772_1_755 :
    ∀ (c C i : Real) (m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_750 c C i m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_750 c C i m) (Nat.mul (Nat.succ n) k) s :=
  fun (c C i : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4772_1_750 c C i m)

private theorem ec81416_4772_1_756 :
    ∀ (c C i : Real) (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_750 c C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_750 c C i m) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_750 c C i m) (Nat.add k l) Bool.false :=
  fun (c C i : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_4772_1_750 c C i m)

private theorem ec81416_4772_1_757 :
    ∀ (c C i : Real) (m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_750 c C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_750 c C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (c C i : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4772_1_750 c C i m)

private theorem ec81416_4772_1_758 :
    ∀ (c C i : Real) (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_750 c C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_750 c C i m) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_750 c C i m) (Nat.add k l) Bool.false :=
  fun (c C i : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec81416_4772_1_750 c C i m)

private theorem ec81416_4772_1_759 :
    ∀ (c C i : Real) (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_750 c C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_750 c C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_750 c C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (c C i : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec81416_4772_1_750 c C i m)

private theorem ec81416_4772_1_760 :
    ∀ (c C i : Real) (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_750 c C i m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_750 c C i m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_750 c C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (c C i : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec81416_4772_1_750 c C i m)

private theorem ec81416_4772_1_761 :
    ∀ (c C i : Real) (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_750 c C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_750 c C i m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_750 c C i m) (Nat.add k l) Bool.true :=
  fun (c C i : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4772_1_750 c C i m)

private theorem ec81416_4772_1_762 :
    ∀ (c C i : Real) (m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_750 c C i m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_750 c C i m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_750 c C i m) (Nat.add k l) (Bool.or s t) :=
  fun (c C i : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4772_1_750 c C i m)

private theorem ec81416_4772_1_763 :
    ∀ (c C i : Real) (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_750 c C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_750 c C i m) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_750 c C i m) (Nat.add k l) Bool.false :=
  fun (c C i : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_4772_1_750 c C i m)

private theorem ec81416_4772_1_765 :
    ∀ (c i : Real) (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 725353647094370133934082800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725353647094370133934082800) ec81416_4772_1_268 (ec81416_4772_1_764 c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725353647094370133934082800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 725353647094370133934082800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 725353647094370133934082800) ec81416_4772_1_268 (ec81416_4772_1_764 c i m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4772_1_268 d) :=
  fun (c i : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 725353647094370133934082800) ec81416_4772_1_268 (ec81416_4772_1_764 c i m)

private theorem ec81416_4772_1_767 :
    ∀ (c i : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725353647094370133934082800) ec81416_4772_1_268 (ec81416_4772_1_764 c i m) ec81416_4772_1_268 (ec81416_4772_1_764 c i m) :=
  fun (c i : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 725353647094370133934082800) ec81416_4772_1_268 (ec81416_4772_1_764 c i m)

private theorem ec81416_4772_1_768 :
    ∀ (c i : Real) (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 725353647094370133934082800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725353647094370133934082800) ec81416_4772_1_268 (ec81416_4772_1_764 c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725353647094370133934082800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 725353647094370133934082800) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725353647094370133934082800) ec81416_4772_1_268 (ec81416_4772_1_764 c i m) d t :=
  fun (c i : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 725353647094370133934082800) ec81416_4772_1_268 (ec81416_4772_1_764 c i m)

private theorem ec81416_4772_1_769 :
    ∀ (c i : Real) (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 725353647094370133934082800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725353647094370133934082800) ec81416_4772_1_268 (ec81416_4772_1_764 c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725353647094370133934082800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 725353647094370133934082800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 725353647094370133934082800) ec81416_4772_1_268 (ec81416_4772_1_764 c i m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4772_1_268 d) :=
  fun (c i : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 725353647094370133934082800) ec81416_4772_1_268 (ec81416_4772_1_764 c i m)

private theorem ec81416_4772_1_770 :
    ∀ (c i : Real) (m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_766 c i m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_766 c i m) (Nat.mul (Nat.succ n) k) s :=
  fun (c i : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4772_1_766 c i m)

private theorem ec81416_4772_1_771 :
    ∀ (c i : Real) (m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_766 c i m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_766 c i m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_766 c i m) (Nat.add k l) (Bool.or s t) :=
  fun (c i : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4772_1_766 c i m)

private theorem ec81416_4772_1_772 :
    ∀ (c i : Real) (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_766 c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_766 c i m) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_766 c i m) (Nat.add k l) Bool.false :=
  fun (c i : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_4772_1_766 c i m)

private theorem ec81416_4772_1_773 :
    ∀ (c i : Real) (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_766 c i m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_766 c i m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_766 c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (c i : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec81416_4772_1_766 c i m)

private theorem ec81416_4772_1_774 :
    ∀ (c i : Real) (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_766 c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_766 c i m) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_766 c i m) (Nat.add k l) Bool.false :=
  fun (c i : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec81416_4772_1_766 c i m)

private theorem ec81416_4772_1_775 :
    ∀ (c i : Real) (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_766 c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_766 c i m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_766 c i m) (Nat.add k l) Bool.true :=
  fun (c i : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4772_1_766 c i m)

private theorem ec81416_4772_1_776 :
    ∀ (c i : Real) (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_766 c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_766 c i m) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_766 c i m) (Nat.add k l) Bool.false :=
  fun (c i : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_4772_1_766 c i m)

private theorem ec81416_4772_1_777 :
    ∀ (c i : Real) (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_766 c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_766 c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_766 c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (c i : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec81416_4772_1_766 c i m)

private theorem ec81416_4772_1_778 :
    ∀ (c i : Real) (m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_766 c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_766 c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (c i : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4772_1_766 c i m)

private theorem ec81416_4772_1_779 :
    ∀ (c i : Real) (m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_766 c i m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_766 c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (c i : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4772_1_766 c i m)

private theorem ec81416_4772_1_780 :
    ∀ (c i : Real) (m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_766 c i m) ec81416_4772_1_52 ec81416_4772_1_285 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_766 c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec81416_4772_1_52) (Nat.mul n ec81416_4772_1_285) :=
  fun (c i : Real) (m : Nat) ↦ ec81416_4772_1_779 c i m ec81416_4772_1_52 ec81416_4772_1_285

private theorem ec81416_4772_1_781 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18014261070790660) ec81416_4772_1_64 (ec81416_4772_1_675 m) ec81416_4772_1_0 ec81416_4772_1_130 :=
  fun (m : Nat) ↦ ec81416_4772_1_681 m ec81416_4772_1_0 (ec81416_4772_1_621 m) ec81416_4772_1_130 (ec81416_4772_1_741 m)

private theorem ec81416_4772_1_782 :
    ∀ (c i : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669908686800) ec81416_4772_1_203 (ec81416_4772_1_700 c i m) ec81416_4772_1_195 (ec81416_4772_1_694 c i m) :=
  fun (c i : Real) (m : Nat) ↦ ec81416_4772_1_702 c i m ec81416_4772_1_195 (ec81416_4772_1_581 i m) (ec81416_4772_1_694 c i m) (ec81416_4772_1_704 c i m)

private theorem ec81416_4772_1_783 :
    ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18014261070790660) ec81416_4772_1_64 (ec81416_4772_1_675 m)) ec81416_4772_1_52 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4772_1_64 (nat_lit 1)) :=
  fun (m : Nat) ↦ ec81416_4772_1_684 m (nat_lit 1) ec81416_4772_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18014261070790660)) (ec81416_4772_1_781 m)

private theorem ec81416_4772_1_784 :
    ∀ (c C i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i → @LT.lt Real Real.instLT ec81416_4772_1_81 (ec81416_4772_1_578 i) :=
  fun (c C i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS ec81416_4772_1_81 (ec81416_4772_1_546 c C) (ec81416_4772_1_578 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12582916) ec81416_4772_1_61 (ec81416_4772_1_408 c C) (Nat.add ec81416_4772_1_229 ec81416_4772_1_234) ec81416_4772_1_81 (ec81416_4772_1_546 c C) (Nat.mul (nat_lit 2097152) ec81416_4772_1_107) (ec81416_4772_1_94 ec81416_4772_1_42) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4772_1_541 c C) ec81416_4772_1_52 ec81416_4772_1_107 (nat_lit 2097152) (ec81416_4772_1_543 c C (nat_lit 1) ec81416_4772_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) (ec81416_4772_1_548 c C))) (ec81416_4772_1_537 c C ec81416_4772_1_42 (ec81416_4772_1_546 c C) ec81416_4772_1_271 (ec81416_4772_1_554 c C)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4772_1_541 c C) ec81416_4772_1_229 ec81416_4772_1_234 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4772_1_541 c C) ec81416_4772_1_215 Bool.false (nat_lit 1048575) (ec81416_4772_1_553 c C ec81416_4772_1_75 ec81416_4772_1_198 ec81416_4772_1_129 ec81416_4772_1_136 (ec81416_4772_1_545 c C ec81416_4772_1_52 ec81416_4772_1_116 (nat_lit 2) (ec81416_4772_1_537 c C (nat_lit 1) ec81416_4772_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) (ec81416_4772_1_548 c C))) (ec81416_4772_1_543 c C ec81416_4772_1_26 ec81416_4772_1_198 ec81416_4772_1_135 (ec81416_4772_1_542 c C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec81416_4772_1_198 ec81416_4772_1_75 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec81416_4772_1_198 ec81416_4772_1_52 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))) (ec81416_4772_1_553 c C (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec81416_4772_1_198) (ec81416_4772_1_546 c C) ec81416_4772_1_163 ec81416_4772_1_173 (ec81416_4772_1_545 c C ec81416_4772_1_198 ec81416_4772_1_126 (nat_lit 1048576) (ec81416_4772_1_537 c C ec81416_4772_1_26 ec81416_4772_1_198 ec81416_4772_1_135 (ec81416_4772_1_542 c C))) (ec81416_4772_1_543 c C ec81416_4772_1_42 (ec81416_4772_1_546 c C) ec81416_4772_1_271 (ec81416_4772_1_554 c C)) (ec81416_4772_1_547 c C ec81416_4772_1_198 (ec81416_4772_1_552 c C ec81416_4772_1_76 ec81416_4772_1_202 (ec81416_4772_1_466 c C))).1))) (ec81416_4772_1_538 c C (nat_lit 0) (ec81416_4772_1_578 i) (ec81416_4772_1_550 c C (nat_lit 0) (ec81416_4772_1_567 i) (ec81416_4772_1_669 c C i genericMarker)))

private theorem ec81416_4772_1_785 :
    ∀ (c i : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669908686800) ec81416_4772_1_203 (ec81416_4772_1_700 c i m) ec81416_4772_1_190 (ec81416_4772_1_682 c i m) :=
  fun (c i : Real) (m : Nat) ↦ ec81416_4772_1_702 c i m ec81416_4772_1_190 (ec81416_4772_1_596 c i m) (ec81416_4772_1_682 c i m) (ec81416_4772_1_782 c i m)

private theorem ec81416_4772_1_786 :
    ∀ (c i : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669908686800) ec81416_4772_1_203 (ec81416_4772_1_700 c i m) ec81416_4772_1_181 (ec81416_4772_1_670 c i m) :=
  fun (c i : Real) (m : Nat) ↦ ec81416_4772_1_702 c i m ec81416_4772_1_181 (ec81416_4772_1_567 i) (ec81416_4772_1_670 c i m) (ec81416_4772_1_785 c i m)

private theorem ec81416_4772_1_787 :
    ∀ (c C i : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_259 (ec81416_4772_1_749 c C i m) ec81416_4772_1_254 (ec81416_4772_1_747 c C i m) :=
  fun (c C i : Real) (m : Nat) ↦ ec81416_4772_1_751 c C i m ec81416_4772_1_254 (ec81416_4772_1_564 i) (ec81416_4772_1_747 c C i m) (ec81416_4772_1_752 c C i m)

private theorem ec81416_4772_1_788 :
    ∀ (c i : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725353647094370133934082800) ec81416_4772_1_268 (ec81416_4772_1_764 c i m) ec81416_4772_1_257 (ec81416_4772_1_748 c i m) :=
  fun (c i : Real) (m : Nat) ↦ ec81416_4772_1_768 c i m ec81416_4772_1_257 (ec81416_4772_1_594 m) (ec81416_4772_1_748 c i m) (ec81416_4772_1_767 c i m)

private theorem ec81416_4772_1_789 :
    ∀ (c i : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669908686800) ec81416_4772_1_203 (ec81416_4772_1_700 c i m) ec81416_4772_1_171 (ec81416_4772_1_661 c i m) :=
  fun (c i : Real) (m : Nat) ↦ ec81416_4772_1_702 c i m ec81416_4772_1_171 (ec81416_4772_1_540 i) (ec81416_4772_1_661 c i m) (ec81416_4772_1_786 c i m)

private theorem ec81416_4772_1_790 :
    ∀ (c i : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669908686800) ec81416_4772_1_203 (ec81416_4772_1_700 c i m) ec81416_4772_1_142 (ec81416_4772_1_639 c m) :=
  fun (c i : Real) (m : Nat) ↦ ec81416_4772_1_702 c i m ec81416_4772_1_142 (ec81416_4772_1_564 i) (ec81416_4772_1_639 c m) (ec81416_4772_1_789 c i m)

private theorem ec81416_4772_1_791 :
    ∀ (c i : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669908686800) ec81416_4772_1_203 (ec81416_4772_1_700 c i m) ec81416_4772_1_114 (ec81416_4772_1_590 c m) :=
  fun (c i : Real) (m : Nat) ↦ ec81416_4772_1_702 c i m ec81416_4772_1_114 (ec81416_4772_1_574 c m) (ec81416_4772_1_590 c m) (ec81416_4772_1_790 c i m)

private theorem ec81416_4772_1_792 :
    ∀ (c C i : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_259 (ec81416_4772_1_749 c C i m) ec81416_4772_1_242 (ec81416_4772_1_746 c C i m) :=
  fun (c C i : Real) (m : Nat) ↦ ec81416_4772_1_751 c C i m ec81416_4772_1_242 (ec81416_4772_1_559 m) (ec81416_4772_1_746 c C i m) (ec81416_4772_1_787 c C i m)

private theorem ec81416_4772_1_793 :
    ∀ (c i : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669908686800) ec81416_4772_1_203 (ec81416_4772_1_700 c i m) ec81416_4772_1_59 (ec81416_4772_1_340 c) :=
  fun (c i : Real) (m : Nat) ↦ ec81416_4772_1_702 c i m ec81416_4772_1_59 (ec81416_4772_1_559 m) (ec81416_4772_1_340 c) (ec81416_4772_1_791 c i m)

private theorem ec81416_4772_1_794 :
    ∀ (c i : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725353647094370133934082800) ec81416_4772_1_268 (ec81416_4772_1_764 c i m) ec81416_4772_1_255 (ec81416_4772_1_744 c i m) :=
  fun (c i : Real) (m : Nat) ↦ ec81416_4772_1_768 c i m ec81416_4772_1_255 (ec81416_4772_1_636 m) (ec81416_4772_1_744 c i m) (ec81416_4772_1_788 c i m)

private theorem ec81416_4772_1_795 :
    ∀ (c i : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669908686800) ec81416_4772_1_203 (ec81416_4772_1_700 c i m) ec81416_4772_1_29 (ec81416_4772_1_196 c) :=
  fun (c i : Real) (m : Nat) ↦ ec81416_4772_1_702 c i m ec81416_4772_1_29 ec81416_4772_1_201 (ec81416_4772_1_196 c) (ec81416_4772_1_793 c i m)

private theorem ec81416_4772_1_796 :
    ∀ (c i : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669908686800) ec81416_4772_1_203 (ec81416_4772_1_700 c i m) ec81416_4772_1_10 (ec81416_4772_1_74 c) :=
  fun (c i : Real) (m : Nat) ↦ ec81416_4772_1_702 c i m ec81416_4772_1_10 ec81416_4772_1_52 (ec81416_4772_1_74 c) (ec81416_4772_1_795 c i m)

private theorem ec81416_4772_1_797 :
    ∀ (c i : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669908686800) ec81416_4772_1_203 (ec81416_4772_1_700 c i m)) ec81416_4772_1_52 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4772_1_203 ec81416_4772_1_10) :=
  fun (c i : Real) (m : Nat) ↦ ec81416_4772_1_705 c i m ec81416_4772_1_10 ec81416_4772_1_52 (ec81416_4772_1_74 c) (ec81416_4772_1_795 c i m)

private theorem ec81416_4772_1_798 :
    ∀ (c C i : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_259 (ec81416_4772_1_749 c C i m) ec81416_4772_1_233 (ec81416_4772_1_745 c C i m) :=
  fun (c C i : Real) (m : Nat) ↦ ec81416_4772_1_751 c C i m ec81416_4772_1_233 C (ec81416_4772_1_745 c C i m) (ec81416_4772_1_792 c C i m)

private theorem ec81416_4772_1_799 :
    ∀ (c i : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725353647094370133934082800) ec81416_4772_1_268 (ec81416_4772_1_764 c i m) ec81416_4772_1_247 (ec81416_4772_1_743 c i m) :=
  fun (c i : Real) (m : Nat) ↦ ec81416_4772_1_768 c i m ec81416_4772_1_247 (ec81416_4772_1_561 m) (ec81416_4772_1_743 c i m) (ec81416_4772_1_794 c i m)

private theorem ec81416_4772_1_800 :
    ∀ (c C i : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_259 (ec81416_4772_1_749 c C i m) ec81416_4772_1_228 (ec81416_4772_1_740 c C i m) :=
  fun (c C i : Real) (m : Nat) ↦ ec81416_4772_1_751 c C i m ec81416_4772_1_228 (ec81416_4772_1_611 c m) (ec81416_4772_1_740 c C i m) (ec81416_4772_1_798 c C i m)

private theorem ec81416_4772_1_801 :
    ∀ (c i : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725353647094370133934082800) ec81416_4772_1_268 (ec81416_4772_1_764 c i m) ec81416_4772_1_230 (ec81416_4772_1_739 c i m) :=
  fun (c i : Real) (m : Nat) ↦ ec81416_4772_1_768 c i m ec81416_4772_1_230 (ec81416_4772_1_564 i) (ec81416_4772_1_739 c i m) (ec81416_4772_1_799 c i m)

private theorem ec81416_4772_1_802 :
    ∀ (c C i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i → @LT.lt Real Real.instLT ec81416_4772_1_82 (ec81416_4772_1_567 i) :=
  fun (c C i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec81416_4772_1_567 i) ec81416_4772_1_82 (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec81416_4772_1_567 i) ec81416_4772_1_82) (ec81416_4772_1_578 i) ec81416_4772_1_256 (ec81416_4772_1_33 (nat_lit 64) (ec81416_4772_1_567 i) ec81416_4772_1_52 (ec81416_4772_1_693 c C i genericMarker)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 83888720) ec81416_4772_1_108 (ec81416_4772_1_609 i) (Nat.add ec81416_4772_1_355 ec81416_4772_1_347) ec81416_4772_1_256 (ec81416_4772_1_578 i) (Nat.add ec81416_4772_1_167 ec81416_4772_1_187) (ec81416_4772_1_121 ec81416_4772_1_58) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec81416_4772_1_625 i) ec81416_4772_1_89 ec81416_4772_1_217 ec81416_4772_1_167 ec81416_4772_1_187 (ec81416_4772_1_626 i ec81416_4772_1_7 ec81416_4772_1_89 ec81416_4772_1_134 (ec81416_4772_1_695 i)) (ec81416_4772_1_630 i ec81416_4772_1_201 ec81416_4772_1_176 (nat_lit 64) (ec81416_4772_1_626 i ec81416_4772_1_36 ec81416_4772_1_201 ec81416_4772_1_221 (ec81416_4772_1_672 i)))) (ec81416_4772_1_620 i ec81416_4772_1_58 (ec81416_4772_1_578 i) ec81416_4772_1_352 (ec81416_4772_1_623 i)) (nat_lit 9) ((by decide +kernel)) (ec81416_4772_1_628 i ec81416_4772_1_355 ec81416_4772_1_347 Bool.true Bool.true (ec81416_4772_1_628 i ec81416_4772_1_193 ec81416_4772_1_263 Bool.false Bool.true (ec81416_4772_1_631 i ec81416_4772_1_184 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_4772_1_625 i) ec81416_4772_1_89 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4772_1_170 (nat_lit 0) (ec81416_4772_1_620 i ec81416_4772_1_7 ec81416_4772_1_89 ec81416_4772_1_134 (ec81416_4772_1_695 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec81416_4772_1_625 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec81416_4772_1_89 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))) (ec81416_4772_1_631 i ec81416_4772_1_252 Bool.true (nat_lit 63) (ec81416_4772_1_635 i ec81416_4772_1_219 ec81416_4772_1_73 ec81416_4772_1_189 ec81416_4772_1_174 (ec81416_4772_1_634 i ec81416_4772_1_201 ec81416_4772_1_177 (nat_lit 10) (ec81416_4772_1_620 i ec81416_4772_1_36 ec81416_4772_1_201 ec81416_4772_1_221 (ec81416_4772_1_672 i))) (ec81416_4772_1_630 i ec81416_4772_1_52 ec81416_4772_1_144 (nat_lit 7) (ec81416_4772_1_727 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec81416_4772_1_38 ec81416_4772_1_283 (Nat.add ec81416_4772_1_141 ec81416_4772_1_99) ec81416_4772_1_219 ec81416_4772_1_73 (Nat.mul (nat_lit 10) ec81416_4772_1_113) (Nat.mul (nat_lit 7) ec81416_4772_1_55) (ec81416_4772_1_333 ec81416_4772_1_201 ec81416_4772_1_113 (nat_lit 10) (ec81416_4772_1_326 ec81416_4772_1_24 ec81416_4772_1_201 ec81416_4772_1_150 ec81416_4772_1_328)) (ec81416_4772_1_332 ec81416_4772_1_52 ec81416_4772_1_55 (nat_lit 7) (ec81416_4772_1_327 (nat_lit 1) ec81416_4772_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec81416_4772_1_468)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec81416_4772_1_329 ec81416_4772_1_209 ec81416_4772_1_84 ec81416_4772_1_141 ec81416_4772_1_99 (ec81416_4772_1_332 ec81416_4772_1_201 ec81416_4772_1_106 (nat_lit 100) (ec81416_4772_1_327 ec81416_4772_1_24 ec81416_4772_1_201 ec81416_4772_1_150 ec81416_4772_1_328)) (ec81416_4772_1_333 ec81416_4772_1_52 ec81416_4772_1_66 (nat_lit 70) (ec81416_4772_1_326 (nat_lit 1) ec81416_4772_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec81416_4772_1_468)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2))))) (ec81416_4772_1_628 i ec81416_4772_1_261 ec81416_4772_1_186 Bool.true Bool.true (ec81416_4772_1_631 i ec81416_4772_1_253 Bool.true (nat_lit 9) (ec81416_4772_1_635 i ec81416_4772_1_81 (ec81416_4772_1_578 i) ec81416_4772_1_169 ec81416_4772_1_188 (ec81416_4772_1_634 i ec81416_4772_1_52 ec81416_4772_1_131 (nat_lit 2097152) (ec81416_4772_1_620 i (nat_lit 1) ec81416_4772_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720)) (ec81416_4772_1_717 i))) (ec81416_4772_1_626 i ec81416_4772_1_58 (ec81416_4772_1_578 i) ec81416_4772_1_352 (ec81416_4772_1_623 i)) (ec81416_4772_1_784 c C i genericMarker))) (ec81416_4772_1_631 i ec81416_4772_1_159 Bool.true (nat_lit 20971071) (ec81416_4772_1_635 i OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4772_1_52 (nat_lit 0) ec81416_4772_1_144 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_4772_1_625 i)) (ec81416_4772_1_727 i) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))))

private theorem ec81416_4772_1_803 :
    ∀ (c C i : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_259 (ec81416_4772_1_749 c C i m) ec81416_4772_1_220 (ec81416_4772_1_736 c C i m) :=
  fun (c C i : Real) (m : Nat) ↦ ec81416_4772_1_751 c C i m ec81416_4772_1_220 (ec81416_4772_1_17 c) (ec81416_4772_1_736 c C i m) (ec81416_4772_1_800 c C i m)

private theorem ec81416_4772_1_804 :
    ∀ (c i : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725353647094370133934082800) ec81416_4772_1_268 (ec81416_4772_1_764 c i m) ec81416_4772_1_226 (ec81416_4772_1_734 c i m) :=
  fun (c i : Real) (m : Nat) ↦ ec81416_4772_1_768 c i m ec81416_4772_1_226 (ec81416_4772_1_559 m) (ec81416_4772_1_734 c i m) (ec81416_4772_1_801 c i m)

private theorem ec81416_4772_1_805 :
    ∀ (c C i : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_259 (ec81416_4772_1_749 c C i m) ec81416_4772_1_205 (ec81416_4772_1_732 c C i m) :=
  fun (c C i : Real) (m : Nat) ↦ ec81416_4772_1_751 c C i m ec81416_4772_1_205 (ec81416_4772_1_581 i m) (ec81416_4772_1_732 c C i m) (ec81416_4772_1_803 c C i m)

private theorem ec81416_4772_1_806 :
    ∀ (c i : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725353647094370133934082800) ec81416_4772_1_268 (ec81416_4772_1_764 c i m) ec81416_4772_1_211 (ec81416_4772_1_731 c i m) :=
  fun (c i : Real) (m : Nat) ↦ ec81416_4772_1_768 c i m ec81416_4772_1_211 (ec81416_4772_1_17 c) (ec81416_4772_1_731 c i m) (ec81416_4772_1_804 c i m)

private theorem ec81416_4772_1_807 :
    ∀ (c C i : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_259 (ec81416_4772_1_749 c C i m) ec81416_4772_1_199 (ec81416_4772_1_723 c C i m) :=
  fun (c C i : Real) (m : Nat) ↦ ec81416_4772_1_751 c C i m ec81416_4772_1_199 (ec81416_4772_1_596 c i m) (ec81416_4772_1_723 c C i m) (ec81416_4772_1_805 c C i m)

private theorem ec81416_4772_1_808 :
    ∀ (c i : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725353647094370133934082800) ec81416_4772_1_268 (ec81416_4772_1_764 c i m) ec81416_4772_1_204 (ec81416_4772_1_724 c i m) :=
  fun (c i : Real) (m : Nat) ↦ ec81416_4772_1_768 c i m ec81416_4772_1_204 (ec81416_4772_1_581 i m) (ec81416_4772_1_724 c i m) (ec81416_4772_1_806 c i m)

private theorem ec81416_4772_1_809 :
    ∀ (c C i : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_259 (ec81416_4772_1_749 c C i m)) (ec81416_4772_1_567 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4772_1_259 ec81416_4772_1_192) :=
  fun (c C i : Real) (m : Nat) ↦ ec81416_4772_1_754 c C i m ec81416_4772_1_192 (ec81416_4772_1_567 i) (ec81416_4772_1_720 c C i m) (ec81416_4772_1_807 c C i m)

private theorem ec81416_4772_1_810 :
    ∀ (c C i : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_259 (ec81416_4772_1_749 c C i m) ec81416_4772_1_192 (ec81416_4772_1_720 c C i m) :=
  fun (c C i : Real) (m : Nat) ↦ ec81416_4772_1_751 c C i m ec81416_4772_1_192 (ec81416_4772_1_567 i) (ec81416_4772_1_720 c C i m) (ec81416_4772_1_807 c C i m)

private theorem ec81416_4772_1_811 :
    ∀ (c i : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725353647094370133934082800) ec81416_4772_1_268 (ec81416_4772_1_764 c i m) ec81416_4772_1_197 (ec81416_4772_1_718 c i m) :=
  fun (c i : Real) (m : Nat) ↦ ec81416_4772_1_768 c i m ec81416_4772_1_197 (ec81416_4772_1_596 c i m) (ec81416_4772_1_718 c i m) (ec81416_4772_1_808 c i m)

private theorem ec81416_4772_1_812 :
    ∀ (c C i : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_259 (ec81416_4772_1_749 c C i m) ec81416_4772_1_185 (ec81416_4772_1_716 c C i m) :=
  fun (c C i : Real) (m : Nat) ↦ ec81416_4772_1_751 c C i m ec81416_4772_1_185 (ec81416_4772_1_540 i) (ec81416_4772_1_716 c C i m) (ec81416_4772_1_810 c C i m)

private theorem ec81416_4772_1_813 :
    ∀ (c C i : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_259 (ec81416_4772_1_749 c C i m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec81416_4772_1_540 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4772_1_259 ec81416_4772_1_185) :=
  fun (c C i : Real) (m : Nat) ↦ ec81416_4772_1_753 c C i m ec81416_4772_1_185 (ec81416_4772_1_540 i) (ec81416_4772_1_716 c C i m) (ec81416_4772_1_810 c C i m)

private theorem ec81416_4772_1_814 :
    ∀ (c i : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725353647094370133934082800) ec81416_4772_1_268 (ec81416_4772_1_764 c i m) ec81416_4772_1_191 (ec81416_4772_1_701 c i m) :=
  fun (c i : Real) (m : Nat) ↦ ec81416_4772_1_768 c i m ec81416_4772_1_191 (ec81416_4772_1_567 i) (ec81416_4772_1_701 c i m) (ec81416_4772_1_811 c i m)

private theorem ec81416_4772_1_815 :
    ∀ (c i : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 725353647094370133934082800) ec81416_4772_1_268 (ec81416_4772_1_764 c i m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec81416_4772_1_567 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4772_1_268 ec81416_4772_1_191) :=
  fun (c i : Real) (m : Nat) ↦ ec81416_4772_1_769 c i m ec81416_4772_1_191 (ec81416_4772_1_567 i) (ec81416_4772_1_701 c i m) (ec81416_4772_1_811 c i m)

private theorem ec81416_4772_1_816 :
    ∀ (c C i : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_259 (ec81416_4772_1_749 c C i m) ec81416_4772_1_164 (ec81416_4772_1_699 c C i m) :=
  fun (c C i : Real) (m : Nat) ↦ ec81416_4772_1_751 c C i m ec81416_4772_1_164 (ec81416_4772_1_546 c C) (ec81416_4772_1_699 c C i m) (ec81416_4772_1_812 c C i m)

private theorem ec81416_4772_1_817 :
    ∀ (c C i : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_259 (ec81416_4772_1_749 c C i m)) (ec81416_4772_1_546 c C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4772_1_259 ec81416_4772_1_164) :=
  fun (c C i : Real) (m : Nat) ↦ ec81416_4772_1_754 c C i m ec81416_4772_1_164 (ec81416_4772_1_546 c C) (ec81416_4772_1_699 c C i m) (ec81416_4772_1_812 c C i m)

private theorem ec81416_4772_1_818 :
    ∀ (c i : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725353647094370133934082800) ec81416_4772_1_268 (ec81416_4772_1_764 c i m) ec81416_4772_1_183 (ec81416_4772_1_697 c m) :=
  fun (c i : Real) (m : Nat) ↦ ec81416_4772_1_768 c i m ec81416_4772_1_183 (ec81416_4772_1_540 i) (ec81416_4772_1_697 c m) (ec81416_4772_1_814 c i m)

private theorem ec81416_4772_1_819 :
    ∀ (c C i : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_259 (ec81416_4772_1_749 c C i m)) (ec81416_4772_1_615 c C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4772_1_259 ec81416_4772_1_128) :=
  fun (c C i : Real) (m : Nat) ↦ ec81416_4772_1_754 c C i m ec81416_4772_1_128 (ec81416_4772_1_615 c C m) (ec81416_4772_1_690 c C i m) (ec81416_4772_1_816 c C i m)

private theorem ec81416_4772_1_820 :
    ∀ (c C i : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_259 (ec81416_4772_1_749 c C i m) ec81416_4772_1_128 (ec81416_4772_1_690 c C i m) :=
  fun (c C i : Real) (m : Nat) ↦ ec81416_4772_1_751 c C i m ec81416_4772_1_128 (ec81416_4772_1_615 c C m) (ec81416_4772_1_690 c C i m) (ec81416_4772_1_816 c C i m)

private theorem ec81416_4772_1_821 :
    ∀ (c i : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725353647094370133934082800) ec81416_4772_1_268 (ec81416_4772_1_764 c i m) ec81416_4772_1_166 (ec81416_4772_1_691 c m) :=
  fun (c i : Real) (m : Nat) ↦ ec81416_4772_1_768 c i m ec81416_4772_1_166 (ec81416_4772_1_587 m) (ec81416_4772_1_691 c m) (ec81416_4772_1_818 c i m)

private theorem ec81416_4772_1_822 :
    ∀ (c C i : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_259 (ec81416_4772_1_749 c C i m) ec81416_4772_1_103 (ec81416_4772_1_673 c C m) :=
  fun (c C i : Real) (m : Nat) ↦ ec81416_4772_1_751 c C i m ec81416_4772_1_103 (ec81416_4772_1_582 c i m) (ec81416_4772_1_673 c C m) (ec81416_4772_1_820 c C i m)

private theorem ec81416_4772_1_823 :
    ∀ (c C i : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_259 (ec81416_4772_1_749 c C i m)) (ec81416_4772_1_582 c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4772_1_259 ec81416_4772_1_103) :=
  fun (c C i : Real) (m : Nat) ↦ ec81416_4772_1_754 c C i m ec81416_4772_1_103 (ec81416_4772_1_582 c i m) (ec81416_4772_1_673 c C m) (ec81416_4772_1_820 c C i m)

private theorem ec81416_4772_1_824 :
    ∀ (c i : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725353647094370133934082800) ec81416_4772_1_268 (ec81416_4772_1_764 c i m) ec81416_4772_1_154 (ec81416_4772_1_677 c m) :=
  fun (c i : Real) (m : Nat) ↦ ec81416_4772_1_768 c i m ec81416_4772_1_154 (ec81416_4772_1_570 m) (ec81416_4772_1_677 c m) (ec81416_4772_1_821 c i m)

private theorem ec81416_4772_1_825 :
    ∀ (c C i : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_259 (ec81416_4772_1_749 c C i m) ec81416_4772_1_54 (ec81416_4772_1_641 c m) :=
  fun (c C i : Real) (m : Nat) ↦ ec81416_4772_1_751 c C i m ec81416_4772_1_54 (ec81416_4772_1_629 c C m) (ec81416_4772_1_641 c m) (ec81416_4772_1_822 c C i m)

private theorem ec81416_4772_1_826 :
    ∀ (c i : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725353647094370133934082800) ec81416_4772_1_268 (ec81416_4772_1_764 c i m) ec81416_4772_1_111 (ec81416_4772_1_667 c m) :=
  fun (c i : Real) (m : Nat) ↦ ec81416_4772_1_768 c i m ec81416_4772_1_111 (ec81416_4772_1_580 m) (ec81416_4772_1_667 c m) (ec81416_4772_1_824 c i m)

private theorem ec81416_4772_1_827 :
    ∀ (c C i : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_259 (ec81416_4772_1_749 c C i m) ec81416_4772_1_30 (ec81416_4772_1_586 c m) :=
  fun (c C i : Real) (m : Nat) ↦ ec81416_4772_1_751 c C i m ec81416_4772_1_30 (ec81416_4772_1_584 c m) (ec81416_4772_1_586 c m) (ec81416_4772_1_825 c C i m)

private theorem ec81416_4772_1_828 :
    ∀ (c i : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725353647094370133934082800) ec81416_4772_1_268 (ec81416_4772_1_764 c i m) ec81416_4772_1_62 (ec81416_4772_1_632 m) :=
  fun (c i : Real) (m : Nat) ↦ ec81416_4772_1_768 c i m ec81416_4772_1_62 (ec81416_4772_1_601 c m) (ec81416_4772_1_632 m) (ec81416_4772_1_826 c i m)

private theorem ec81416_4772_1_829 :
    ∀ (c C i : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_259 (ec81416_4772_1_749 c C i m) ec81416_4772_1_25 ec81416_4772_1_127 :=
  fun (c C i : Real) (m : Nat) ↦ ec81416_4772_1_751 c C i m ec81416_4772_1_25 (ec81416_4772_1_556 c m) ec81416_4772_1_127 (ec81416_4772_1_827 c C i m)

private theorem ec81416_4772_1_830 :
    ∀ (c C i : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_259 (ec81416_4772_1_749 c C i m)) ec81416_4772_1_52 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4772_1_259 (nat_lit 1)) :=
  fun (c C i : Real) (m : Nat) ↦ ec81416_4772_1_754 c C i m (nat_lit 1) ec81416_4772_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 498460498416925526939744929155514372)) (ec81416_4772_1_829 c C i m)

private theorem ec81416_4772_1_831 :
    ∀ (c i : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725353647094370133934082800) ec81416_4772_1_268 (ec81416_4772_1_764 c i m) ec81416_4772_1_41 (ec81416_4772_1_608 m) :=
  fun (c i : Real) (m : Nat) ↦ ec81416_4772_1_768 c i m ec81416_4772_1_41 ec81416_4772_1_201 (ec81416_4772_1_608 m) (ec81416_4772_1_828 c i m)

private theorem ec81416_4772_1_832 :
    ∀ (c C i : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_750 c C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec81416_4772_1_52) (Nat.mul (nat_lit 1048576) ec81416_4772_1_267) :=
  fun (c C i : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4772_1_750 c C i m) ec81416_4772_1_52 ec81416_4772_1_267 (nat_lit 1048576) (ec81416_4772_1_830 c C i m)

private theorem ec81416_4772_1_833 :
    ∀ (c i : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 725353647094370133934082800) ec81416_4772_1_268 (ec81416_4772_1_764 c i m)) (ec81416_4772_1_575 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4772_1_268 ec81416_4772_1_1) :=
  fun (c i : Real) (m : Nat) ↦ ec81416_4772_1_765 c i m ec81416_4772_1_1 (ec81416_4772_1_575 m) ec81416_4772_1_132 (ec81416_4772_1_831 c i m)

private theorem ec81416_4772_1_834 :
    ∀ (c i : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725353647094370133934082800) ec81416_4772_1_268 (ec81416_4772_1_764 c i m) ec81416_4772_1_1 ec81416_4772_1_132 :=
  fun (c i : Real) (m : Nat) ↦ ec81416_4772_1_768 c i m ec81416_4772_1_1 (ec81416_4772_1_575 m) ec81416_4772_1_132 (ec81416_4772_1_831 c i m)

private theorem ec81416_4772_1_835 :
    ∀ (c i : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 725353647094370133934082800) ec81416_4772_1_268 (ec81416_4772_1_764 c i m)) ec81416_4772_1_52 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4772_1_268 (nat_lit 1)) :=
  fun (c i : Real) (m : Nat) ↦ ec81416_4772_1_765 c i m (nat_lit 1) ec81416_4772_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 725353647094370133934082800)) (ec81416_4772_1_834 c i m)

private theorem ec81416_4772_1_836 :
    ∀ (c i : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_766 c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec81416_4772_1_52) (Nat.mul (nat_lit 1048576) ec81416_4772_1_285) :=
  fun (c i : Real) (m : Nat) ↦ ec81416_4772_1_780 c i m (nat_lit 1048576) (ec81416_4772_1_835 c i m)

private theorem ec81416_4772_1_837 :
    ∀ (c C i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i → ∀ (m : Nat), ec81416_4772_1_21 i (ec81416_4772_1_19 m) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4772_1_572 m) :=
  fun (c C i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i) (m : Nat) (a : ec81416_4772_1_21 i (ec81416_4772_1_19 m)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 18014261066334208) ec81416_4772_1_43 (ec81416_4772_1_603 m) (Nat.add ec81416_4772_1_200 ec81416_4772_1_157) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4772_1_572 m) (nat_lit 0) (ec81416_4772_1_53 ec81416_4772_1_2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec81416_4772_1_613 m)) (ec81416_4772_1_619 m ec81416_4772_1_2 (ec81416_4772_1_572 m) ec81416_4772_1_146 (ec81416_4772_1_614 m)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4772_1_613 m) ec81416_4772_1_200 ec81416_4772_1_157 Bool.true Bool.true (ec81416_4772_1_624 m ec81416_4772_1_83 (ec81416_4772_1_572 m) ec81416_4772_1_118 ec81416_4772_1_101 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4772_1_613 m) ec81416_4772_1_52 ec81416_4772_1_63 (nat_lit 4503565266583551) (ec81416_4772_1_619 m (nat_lit 1) ec81416_4772_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18014261066334208)) (ec81416_4772_1_671 m))) (ec81416_4772_1_618 m ec81416_4772_1_2 (ec81416_4772_1_572 m) ec81416_4772_1_146 (ec81416_4772_1_614 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 18014261066334216) ec81416_4772_1_67 (ec81416_4772_1_637 m) (Nat.add ec81416_4772_1_227 ec81416_4772_1_266) ec81416_4772_1_83 (ec81416_4772_1_572 m) (Nat.mul (nat_lit 4503565266583551) ec81416_4772_1_95) (ec81416_4772_1_88 ec81416_4772_1_14) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4772_1_644 m) ec81416_4772_1_52 ec81416_4772_1_95 (nat_lit 4503565266583551) (ec81416_4772_1_735 m)) (ec81416_4772_1_643 m ec81416_4772_1_14 (ec81416_4772_1_572 m) ec81416_4772_1_153 (ec81416_4772_1_696 m)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4772_1_644 m) ec81416_4772_1_227 ec81416_4772_1_266 Bool.true Bool.true (ec81416_4772_1_648 m ec81416_4772_1_71 (ec81416_4772_1_557 m) ec81416_4772_1_138 ec81416_4772_1_158 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4772_1_644 m) ec81416_4772_1_52 ec81416_4772_1_119 (nat_lit 4503565266583552) (ec81416_4772_1_643 m (nat_lit 1) ec81416_4772_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18014261066334216)) (ec81416_4772_1_721 m))) (ec81416_4772_1_646 m ec81416_4772_1_40 (ec81416_4772_1_557 m) (ec81416_4772_1_598 m) (ec81416_4772_1_647 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec81416_4772_1_71 (ec81416_4772_1_621 m) (ec81416_4772_1_557 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 18014261070790660) ec81416_4772_1_64 (ec81416_4772_1_675 m) (Nat.add ec81416_4772_1_241 ec81416_4772_1_293) ec81416_4772_1_71 (ec81416_4772_1_621 m) (Nat.mul (nat_lit 4503565266583552) ec81416_4772_1_97) (ec81416_4772_1_87 ec81416_4772_1_0) (ec81416_4772_1_688 m (nat_lit 4503565266583552) (ec81416_4772_1_783 m)) (ec81416_4772_1_679 m ec81416_4772_1_0 (ec81416_4772_1_621 m) ec81416_4772_1_130 (ec81416_4772_1_741 m)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4772_1_678 m) ec81416_4772_1_241 ec81416_4772_1_293 Bool.true Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4772_1_678 m) ec81416_4772_1_223 Bool.true (nat_lit 65535) (ec81416_4772_1_686 m ec81416_4772_1_92 (ec81416_4772_1_636 m) ec81416_4772_1_147 ec81416_4772_1_165 (ec81416_4772_1_687 m ec81416_4772_1_52 ec81416_4772_1_102 (nat_lit 68718952448) (ec81416_4772_1_679 m (nat_lit 1) ec81416_4772_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18014261070790660)) (ec81416_4772_1_781 m))) (ec81416_4772_1_684 m ec81416_4772_1_37 (ec81416_4772_1_636 m) (ec81416_4772_1_638 m) (ec81416_4772_1_683 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec81416_4772_1_92 (ec81416_4772_1_594 m) (ec81416_4772_1_636 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 549751619596) ec81416_4772_1_57 (ec81416_4772_1_654 m) (Nat.add ec81416_4772_1_212 ec81416_4772_1_232) ec81416_4772_1_92 (ec81416_4772_1_594 m) (Nat.mul (nat_lit 68718952448) ec81416_4772_1_98) (ec81416_4772_1_77 ec81416_4772_1_44) (ec81416_4772_1_666 m ec81416_4772_1_52 ec81416_4772_1_98 (nat_lit 68718952448) (ec81416_4772_1_665 m (nat_lit 1) ec81416_4772_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 549751619596)) (ec81416_4772_1_737 m))) (ec81416_4772_1_664 m ec81416_4772_1_44 (ec81416_4772_1_594 m) (ec81416_4772_1_606 m) (ec81416_4772_1_663 m)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4772_1_660 m) ec81416_4772_1_212 ec81416_4772_1_232 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4772_1_660 m) ec81416_4772_1_79 (ec81416_4772_1_575 m) ec81416_4772_1_149 ec81416_4772_1_139 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4772_1_660 m) ec81416_4772_1_52 ec81416_4772_1_112 (nat_lit 137437904896) (ec81416_4772_1_664 m (nat_lit 1) ec81416_4772_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 549751619596)) (ec81416_4772_1_737 m))) (ec81416_4772_1_665 m ec81416_4772_1_16 (ec81416_4772_1_575 m) ec81416_4772_1_137 (ec81416_4772_1_719 m)) (ec81416_4772_1_105 (ec81416_4772_1_570 m) (ec81416_4772_1_575 m) (ec81416_4772_1_105 (ec81416_4772_1_567 i) (ec81416_4772_1_570 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 549756076036) ec81416_4772_1_60 (ec81416_4772_1_642 i) (Nat.add ec81416_4772_1_240 ec81416_4772_1_299) ec81416_4772_1_79 (ec81416_4772_1_567 i) (Nat.mul (nat_lit 137437904896) ec81416_4772_1_120) (ec81416_4772_1_78 ec81416_4772_1_5) (ec81416_4772_1_659 i (nat_lit 137437904896) (ec81416_4772_1_742 i)) (ec81416_4772_1_652 i ec81416_4772_1_5 (ec81416_4772_1_567 i) ec81416_4772_1_151 (ec81416_4772_1_698 i)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4772_1_651 i) ec81416_4772_1_240 ec81416_4772_1_299 Bool.true Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4772_1_651 i) ec81416_4772_1_222 Bool.true (nat_lit 65535) (ec81416_4772_1_655 i ec81416_4772_1_81 (ec81416_4772_1_578 i) ec81416_4772_1_145 ec81416_4772_1_162 (ec81416_4772_1_656 i ec81416_4772_1_52 ec81416_4772_1_110 (nat_lit 2097152) (ec81416_4772_1_652 i (nat_lit 1) ec81416_4772_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 549756076036)) (ec81416_4772_1_728 i))) (ec81416_4772_1_653 i ec81416_4772_1_32 (ec81416_4772_1_578 i) (ec81416_4772_1_591 i) (ec81416_4772_1_649 i)) (ec81416_4772_1_784 c C i genericMarker))) (ec81416_4772_1_655 i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec81416_4772_1_578 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_4772_1_567 i) ec81416_4772_1_93) ec81416_4772_1_182 ec81416_4772_1_213 (ec81416_4772_1_656 i (ec81416_4772_1_578 i) ec81416_4772_1_168 (nat_lit 65536) (ec81416_4772_1_652 i ec81416_4772_1_32 (ec81416_4772_1_578 i) (ec81416_4772_1_591 i) (ec81416_4772_1_649 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec81416_4772_1_651 i) (ec81416_4772_1_567 i) ec81416_4772_1_93 ec81416_4772_1_152 ec81416_4772_1_124 (ec81416_4772_1_653 i ec81416_4772_1_5 (ec81416_4772_1_567 i) ec81416_4772_1_151 (ec81416_4772_1_698 i)) (ec81416_4772_1_659 i (nat_lit 1048576) (ec81416_4772_1_742 i))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec81416_4772_1_567 i)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4772_1_567 i) (ec81416_4772_1_693 c C i genericMarker)))))) (ec81416_4772_1_725 c C i genericMarker m a)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec81416_4772_1_559 m) (ec81416_4772_1_561 m) (ec81416_4772_1_568 m).1 (ec81416_4772_1_726 c C i genericMarker m a)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_4772_1_660 m) (ec81416_4772_1_575 m) (ec81416_4772_1_607 m) ec81416_4772_1_143 ec81416_4772_1_180 (ec81416_4772_1_664 m ec81416_4772_1_16 (ec81416_4772_1_575 m) ec81416_4772_1_137 (ec81416_4772_1_719 m)) (ec81416_4772_1_666 m (ec81416_4772_1_594 m) ec81416_4772_1_172 (nat_lit 2) (ec81416_4772_1_665 m ec81416_4772_1_44 (ec81416_4772_1_594 m) (ec81416_4772_1_606 m) (ec81416_4772_1_663 m))) (ec81416_4772_1_689 m)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec81416_4772_1_636 m) (ec81416_4772_1_594 m) (ec81416_4772_1_633 m))))) (ec81416_4772_1_686 m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec81416_4772_1_636 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_4772_1_621 m) ec81416_4772_1_93) ec81416_4772_1_179 ec81416_4772_1_218 (ec81416_4772_1_687 m (ec81416_4772_1_636 m) ec81416_4772_1_160 (nat_lit 65536) (ec81416_4772_1_679 m ec81416_4772_1_37 (ec81416_4772_1_636 m) (ec81416_4772_1_638 m) (ec81416_4772_1_683 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec81416_4772_1_678 m) (ec81416_4772_1_621 m) ec81416_4772_1_93 ec81416_4772_1_148 ec81416_4772_1_125 (ec81416_4772_1_684 m ec81416_4772_1_0 (ec81416_4772_1_621 m) ec81416_4772_1_130 (ec81416_4772_1_741 m)) (ec81416_4772_1_688 m (nat_lit 1048576) (ec81416_4772_1_783 m))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec81416_4772_1_621 m)).2.1 (ec81416_4772_1_622 m))))) (ec81416_4772_1_657 m))) (ec81416_4772_1_648 m (ec81416_4772_1_557 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_4772_1_572 m) ec81416_4772_1_52) ec81416_4772_1_161 ec81416_4772_1_206 (ec81416_4772_1_643 m ec81416_4772_1_40 (ec81416_4772_1_557 m) (ec81416_4772_1_598 m) (ec81416_4772_1_647 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec81416_4772_1_644 m) (ec81416_4772_1_572 m) ec81416_4772_1_52 ec81416_4772_1_133 ec81416_4772_1_95 (ec81416_4772_1_646 m ec81416_4772_1_14 (ec81416_4772_1_572 m) ec81416_4772_1_153 (ec81416_4772_1_696 m)) (ec81416_4772_1_735 m)) (ec81416_4772_1_562 m).2)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4772_1_613 m) ec81416_4772_1_117 Bool.true (nat_lit 4503565266583550) (ec81416_4772_1_624 m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4772_1_52 (nat_lit 0) ec81416_4772_1_56 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_4772_1_613 m)) (ec81416_4772_1_618 m (nat_lit 1) ec81416_4772_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18014261066334208)) (ec81416_4772_1_671 m)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))

private theorem ec81416_4772_1_838 :
    ∀ (c C i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i → ∀ (m : Nat), ec81416_4772_1_21 i (ec81416_4772_1_19 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_766 c i m) (Nat.add ec81416_4772_1_502 ec81416_4772_1_463) (Bool.or Bool.false Bool.false) :=
  fun (c C i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i) (m : Nat) (a : ec81416_4772_1_21 i (ec81416_4772_1_19 m)) ↦ ec81416_4772_1_771 c i m ec81416_4772_1_502 ec81416_4772_1_463 Bool.false Bool.false (ec81416_4772_1_770 c i m ec81416_4772_1_500 Bool.false (nat_lit 49) (ec81416_4772_1_776 c i m (ec81416_4772_1_602 i m) (ec81416_4772_1_581 i m) ec81416_4772_1_469 ec81416_4772_1_367 (ec81416_4772_1_777 c i m (ec81416_4772_1_559 m) (ec81416_4772_1_564 i) ec81416_4772_1_380 ec81416_4772_1_383 (ec81416_4772_1_769 c i m ec81416_4772_1_226 (ec81416_4772_1_559 m) (ec81416_4772_1_734 c i m) (ec81416_4772_1_801 c i m)) (ec81416_4772_1_769 c i m ec81416_4772_1_230 (ec81416_4772_1_564 i) (ec81416_4772_1_739 c i m) (ec81416_4772_1_799 c i m))) (ec81416_4772_1_765 c i m ec81416_4772_1_204 (ec81416_4772_1_581 i m) (ec81416_4772_1_724 c i m) (ec81416_4772_1_806 c i m)) (ec81416_4772_1_730 c C i genericMarker m a))) (ec81416_4772_1_770 c i m ec81416_4772_1_460 Bool.false (nat_lit 49) (ec81416_4772_1_774 c i m (ec81416_4772_1_587 m) (ec81416_4772_1_636 m) ec81416_4772_1_343 ec81416_4772_1_399 (ec81416_4772_1_769 c i m ec81416_4772_1_166 (ec81416_4772_1_587 m) (ec81416_4772_1_691 c m) (ec81416_4772_1_818 c i m)) (ec81416_4772_1_765 c i m ec81416_4772_1_255 (ec81416_4772_1_636 m) (ec81416_4772_1_744 c i m) (ec81416_4772_1_788 c i m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec81416_4772_1_573 m) (ec81416_4772_1_621 m) (OAI.NumberTheory.Transcendence.Arith.Scl.eqComp (ec81416_4772_1_573 m) (ec81416_4772_1_557 m) (ec81416_4772_1_621 m) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.max_rules (ec81416_4772_1_557 m) ec81416_4772_1_49).2.2.2 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4772_1_621 m) (ec81416_4772_1_557 m) (ec81416_4772_1_622 m) (ec81416_4772_1_657 m))) (ec81416_4772_1_560 m)))))

private theorem ec81416_4772_1_839 :
    ∀ (c i : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_766 c i m) ec81416_4772_1_489 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_766 c i m) (Nat.add ec81416_4772_1_488 ec81416_4772_1_489) (Bool.or Bool.true Bool.true) :=
  fun (c i : Real) (m : Nat) ↦ ec81416_4772_1_771 c i m ec81416_4772_1_488 ec81416_4772_1_489 Bool.true Bool.true (ec81416_4772_1_770 c i m ec81416_4772_1_485 Bool.true (nat_lit 49) (ec81416_4772_1_775 c i m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec81416_4772_1_575 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_4772_1_561 m) ec81416_4772_1_93) ec81416_4772_1_311 ec81416_4772_1_445 (ec81416_4772_1_778 c i m (ec81416_4772_1_575 m) ec81416_4772_1_297 (nat_lit 65536) (ec81416_4772_1_769 c i m ec81416_4772_1_1 (ec81416_4772_1_575 m) ec81416_4772_1_132 (ec81416_4772_1_831 c i m))) (ec81416_4772_1_773 c i m (ec81416_4772_1_561 m) ec81416_4772_1_93 ec81416_4772_1_393 ec81416_4772_1_295 (ec81416_4772_1_765 c i m ec81416_4772_1_247 (ec81416_4772_1_561 m) (ec81416_4772_1_743 c i m) (ec81416_4772_1_794 c i m)) (ec81416_4772_1_836 c i m)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec81416_4772_1_561 m)).2.1 (ec81416_4772_1_569 m))))

private theorem ec81416_4772_1_840 :
    ∀ (c i : Real) (m : Nat), @LT.lt Real Real.instLT (ec81416_4772_1_576 i) (ec81416_4772_1_566 i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_766 c i m) (Nat.add ec81416_4772_1_362 ec81416_4772_1_425) Bool.true :=
  fun (c i : Real) (m : Nat) ↦ ec81416_4772_1_775 c i m (ec81416_4772_1_576 i) (ec81416_4772_1_566 i) ec81416_4772_1_362 ec81416_4772_1_425 (ec81416_4772_1_778 c i m (ec81416_4772_1_567 i) ec81416_4772_1_354 (nat_lit 65536) (ec81416_4772_1_815 c i m)) (ec81416_4772_1_773 c i m (ec81416_4772_1_540 i) ec81416_4772_1_93 ec81416_4772_1_351 ec81416_4772_1_295 (ec81416_4772_1_765 c i m ec81416_4772_1_183 (ec81416_4772_1_540 i) (ec81416_4772_1_697 c m) (ec81416_4772_1_814 c i m)) (ec81416_4772_1_836 c i m))

private theorem ec81416_4772_1_841 :
    ∀ (c C i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_766 c i m) (Nat.add ec81416_4772_1_362 ec81416_4772_1_425) Bool.true :=
  fun (c C i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i) (m : Nat) ↦ ec81416_4772_1_840 c i m (ec81416_4772_1_692 c C i genericMarker)

private theorem ec81416_4772_1_842 :
    ∀ (c C i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i → ∀ (m : Nat), ec81416_4772_1_21 i (ec81416_4772_1_19 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_766 c i m) ec81416_4772_1_506 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_766 c i m) (Nat.add ec81416_4772_1_520 ec81416_4772_1_506) (Bool.or Bool.false Bool.false) :=
  fun (c C i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i) (m : Nat) (a : ec81416_4772_1_21 i (ec81416_4772_1_19 m)) ↦ ec81416_4772_1_771 c i m ec81416_4772_1_520 ec81416_4772_1_506 Bool.false Bool.false (ec81416_4772_1_838 c C i genericMarker m a)

private theorem ec81416_4772_1_843 :
    ∀ (c i : Real) (m n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 725353647094370133934082800) ec81416_4772_1_268 (Nat.add (Nat.add ec81416_4772_1_533 ec81416_4772_1_535) (Nat.mul (Nat.succ n) (Nat.add (ec81416_4772_1_274 ec81416_4772_1_197) (Nat.add ec81416_4772_1_321 ec81416_4772_1_320))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 725353647094370133934082800) ec81416_4772_1_268 (ec81416_4772_1_764 c i m)) (Nat.add ec81416_4772_1_533 ec81416_4772_1_535) Bool.true → @LT.lt Real Real.instLT (ec81416_4772_1_612 c m) (ec81416_4772_1_596 c i m) :=
  fun (c i : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 725353647094370133934082800) ec81416_4772_1_268 (ec81416_4772_1_764 c i m) (Nat.add ec81416_4772_1_533 ec81416_4772_1_535) (ec81416_4772_1_612 c m) (ec81416_4772_1_596 c i m) (Nat.add ec81416_4772_1_321 ec81416_4772_1_320) (ec81416_4772_1_274 ec81416_4772_1_197) (ec81416_4772_1_773 c i m (ec81416_4772_1_601 c m) ec81416_4772_1_216 ec81416_4772_1_321 ec81416_4772_1_320 (ec81416_4772_1_765 c i m ec81416_4772_1_62 (ec81416_4772_1_601 c m) (ec81416_4772_1_632 m) (ec81416_4772_1_826 c i m)) (ec81416_4772_1_779 c i m ec81416_4772_1_201 ec81416_4772_1_312 (nat_lit 2) (ec81416_4772_1_765 c i m ec81416_4772_1_41 ec81416_4772_1_201 (ec81416_4772_1_608 m) (ec81416_4772_1_828 c i m)))) (ec81416_4772_1_769 c i m ec81416_4772_1_197 (ec81416_4772_1_596 c i m) (ec81416_4772_1_718 c i m) (ec81416_4772_1_808 c i m))

private theorem ec81416_4772_1_844 :
    ∀ (c i : Real) (m : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 725353647094370133934082800) ec81416_4772_1_268 (Nat.add (Nat.add ec81416_4772_1_533 ec81416_4772_1_535) (Nat.mul (Nat.succ (nat_lit 49)) (Nat.add (ec81416_4772_1_274 ec81416_4772_1_197) (Nat.add ec81416_4772_1_321 ec81416_4772_1_320))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 725353647094370133934082800) ec81416_4772_1_268 (ec81416_4772_1_764 c i m)) (Nat.add ec81416_4772_1_533 ec81416_4772_1_535) Bool.true → @LT.lt Real Real.instLT (ec81416_4772_1_612 c m) (ec81416_4772_1_596 c i m) :=
  fun (c i : Real) (m : Nat) ↦ ec81416_4772_1_843 c i m (nat_lit 49)

private theorem ec81416_4772_1_845 :
    ∀ (c i : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 725353647094370133934082800) ec81416_4772_1_268 (ec81416_4772_1_764 c i m)) (Nat.add ec81416_4772_1_533 ec81416_4772_1_535) Bool.true → @LT.lt Real Real.instLT (ec81416_4772_1_612 c m) (ec81416_4772_1_596 c i m) :=
  fun (c i : Real) (m : Nat) ↦ ec81416_4772_1_844 c i m ((by decide +kernel))

private theorem ec81416_4772_1_846 :
    ∀ (c C i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_766 c i m) (Nat.mul (Nat.succ (nat_lit 99)) ec81416_4772_1_486) Bool.true :=
  fun (c C i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i) (m : Nat) ↦ ec81416_4772_1_770 c i m ec81416_4772_1_486 Bool.true (nat_lit 99) (ec81416_4772_1_841 c C i genericMarker m)

private theorem ec81416_4772_1_847 :
    ∀ (c C i : Real) (m : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec81416_4772_1_629 c C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_4772_1_615 c C m) ec81416_4772_1_93) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_750 c C i m) (Nat.add ec81416_4772_1_322 ec81416_4772_1_410) Bool.true :=
  fun (c C i : Real) (m : Nat) ↦ ec81416_4772_1_761 c C i m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec81416_4772_1_629 c C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_4772_1_615 c C m) ec81416_4772_1_93) ec81416_4772_1_322 ec81416_4772_1_410 (ec81416_4772_1_757 c C i m (ec81416_4772_1_629 c C m) ec81416_4772_1_310 (nat_lit 65536) (ec81416_4772_1_753 c C i m ec81416_4772_1_54 (ec81416_4772_1_629 c C m) (ec81416_4772_1_641 c m) (ec81416_4772_1_822 c C i m))) (ec81416_4772_1_760 c C i m (ec81416_4772_1_615 c C m) ec81416_4772_1_93 ec81416_4772_1_334 ec81416_4772_1_280 (ec81416_4772_1_819 c C i m) (ec81416_4772_1_832 c C i m))

private theorem ec81416_4772_1_848 :
    ∀ (c C i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i → ∀ (m : Nat), ec81416_4772_1_21 i (ec81416_4772_1_19 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_766 c i m) (Nat.add ec81416_4772_1_474 ec81416_4772_1_419) (Bool.or Bool.false Bool.false) :=
  fun (c C i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i) (m : Nat) (a : ec81416_4772_1_21 i (ec81416_4772_1_19 m)) ↦ ec81416_4772_1_771 c i m ec81416_4772_1_474 ec81416_4772_1_419 Bool.false Bool.false (ec81416_4772_1_770 c i m ec81416_4772_1_470 Bool.false (nat_lit 49) (ec81416_4772_1_774 c i m (ec81416_4772_1_561 m) (ec81416_4772_1_559 m) ec81416_4772_1_398 ec81416_4772_1_379 (ec81416_4772_1_769 c i m ec81416_4772_1_247 (ec81416_4772_1_561 m) (ec81416_4772_1_743 c i m) (ec81416_4772_1_794 c i m)) (ec81416_4772_1_765 c i m ec81416_4772_1_226 (ec81416_4772_1_559 m) (ec81416_4772_1_734 c i m) (ec81416_4772_1_801 c i m)) (ec81416_4772_1_733 c C i genericMarker m a))) (ec81416_4772_1_770 c i m ec81416_4772_1_414 Bool.false (nat_lit 3276774) (ec81416_4772_1_776 c i m (ec81416_4772_1_570 m) (ec81416_4772_1_575 m) ec81416_4772_1_337 ec81416_4772_1_296 (ec81416_4772_1_769 c i m ec81416_4772_1_154 (ec81416_4772_1_570 m) (ec81416_4772_1_677 c m) (ec81416_4772_1_821 c i m)) (ec81416_4772_1_833 c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec81416_4772_1_561 m) (ec81416_4772_1_559 m) (ec81416_4772_1_733 c C i genericMarker m a))))

private theorem ec81416_4772_1_849 :
    ∀ (c C i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_750 c C i m) (Nat.add ec81416_4772_1_439 ec81416_4772_1_493) (Bool.or Bool.true Bool.false) :=
  fun (c C i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i) (m : Nat) ↦ ec81416_4772_1_762 c C i m ec81416_4772_1_439 ec81416_4772_1_493 Bool.true Bool.false (ec81416_4772_1_755 c C i m ec81416_4772_1_436 Bool.true (nat_lit 32768) (ec81416_4772_1_761 c C i m (ec81416_4772_1_546 c C) (ec81416_4772_1_567 i) ec81416_4772_1_339 ec81416_4772_1_349 (ec81416_4772_1_753 c C i m ec81416_4772_1_164 (ec81416_4772_1_546 c C) (ec81416_4772_1_699 c C i m) (ec81416_4772_1_812 c C i m)) (ec81416_4772_1_809 c C i m) (ec81416_4772_1_680 c C i genericMarker))) (ec81416_4772_1_755 c C i m ec81416_4772_1_492 Bool.false (nat_lit 1048575) (ec81416_4772_1_758 c C i m (ec81416_4772_1_615 c C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_4772_1_611 c m) C) ec81416_4772_1_330 ec81416_4772_1_467 (ec81416_4772_1_753 c C i m ec81416_4772_1_128 (ec81416_4772_1_615 c C m) (ec81416_4772_1_690 c C i m) (ec81416_4772_1_816 c C i m)) (ec81416_4772_1_760 c C i m (ec81416_4772_1_611 c m) C ec81416_4772_1_374 ec81416_4772_1_377 (ec81416_4772_1_754 c C i m ec81416_4772_1_228 (ec81416_4772_1_611 c m) (ec81416_4772_1_740 c C i m) (ec81416_4772_1_798 c C i m)) (ec81416_4772_1_754 c C i m ec81416_4772_1_233 C (ec81416_4772_1_745 c C i m) (ec81416_4772_1_792 c C i m))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec81416_4772_1_611 c m) C)))

private theorem ec81416_4772_1_850 :
    ∀ (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (C i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i → ∀ (m : Nat), ec81416_4772_1_21 i (ec81416_4772_1_19 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_703 c i m) (Nat.add ec81416_4772_1_505 ec81416_4772_1_515) (Bool.or Bool.true Bool.true) :=
  fun (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (C i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i) (m : Nat) (a : ec81416_4772_1_21 i (ec81416_4772_1_19 m)) ↦ ec81416_4772_1_709 c i m ec81416_4772_1_505 ec81416_4772_1_515 Bool.true Bool.true (ec81416_4772_1_709 c i m ec81416_4772_1_447 ec81416_4772_1_450 Bool.true Bool.false (ec81416_4772_1_707 c i m ec81416_4772_1_440 Bool.true (nat_lit 99) (ec81416_4772_1_714 c i m (ec81416_4772_1_576 i) (ec81416_4772_1_566 i) ec81416_4772_1_288 ec81416_4772_1_391 (ec81416_4772_1_713 c i m (ec81416_4772_1_567 i) ec81416_4772_1_284 (nat_lit 65536) (ec81416_4772_1_706 c i m ec81416_4772_1_181 (ec81416_4772_1_567 i) (ec81416_4772_1_670 c i m) (ec81416_4772_1_785 c i m))) (ec81416_4772_1_712 c i m (ec81416_4772_1_540 i) ec81416_4772_1_93 ec81416_4772_1_270 ec81416_4772_1_235 (ec81416_4772_1_705 c i m ec81416_4772_1_171 (ec81416_4772_1_540 i) (ec81416_4772_1_661 c i m) (ec81416_4772_1_786 c i m)) (ec81416_4772_1_715 c i m (nat_lit 1048576) (ec81416_4772_1_797 c i m))) (ec81416_4772_1_692 c C i genericMarker))) (ec81416_4772_1_707 c i m ec81416_4772_1_443 Bool.false (nat_lit 49) (ec81416_4772_1_710 c i m (ec81416_4772_1_602 i m) (ec81416_4772_1_581 i m) ec81416_4772_1_387 ec81416_4772_1_305 (ec81416_4772_1_711 c i m (ec81416_4772_1_559 m) (ec81416_4772_1_564 i) ec81416_4772_1_244 ec81416_4772_1_258 (ec81416_4772_1_706 c i m ec81416_4772_1_59 (ec81416_4772_1_559 m) (ec81416_4772_1_340 c) (ec81416_4772_1_791 c i m)) (ec81416_4772_1_706 c i m ec81416_4772_1_142 (ec81416_4772_1_564 i) (ec81416_4772_1_639 c m) (ec81416_4772_1_789 c i m))) (ec81416_4772_1_705 c i m ec81416_4772_1_195 (ec81416_4772_1_581 i m) (ec81416_4772_1_694 c i m) (ec81416_4772_1_704 c i m)) (ec81416_4772_1_730 c C i genericMarker m a)))) (ec81416_4772_1_709 c i m ec81416_4772_1_415 ec81416_4772_1_497 Bool.false Bool.true (ec81416_4772_1_707 c i m ec81416_4772_1_412 Bool.false (nat_lit 49) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec81416_4772_1_703 c i m) (ec81416_4772_1_574 c m) (ec81416_4772_1_27 c (ec81416_4772_1_559 m)) ec81416_4772_1_250 ec81416_4772_1_360 (ec81416_4772_1_706 c i m ec81416_4772_1_114 (ec81416_4772_1_574 c m) (ec81416_4772_1_590 c m) (ec81416_4772_1_790 c i m)) (ec81416_4772_1_712 c i m (ec81416_4772_1_17 c) (ec81416_4772_1_559 m) ec81416_4772_1_210 ec81416_4772_1_245 (ec81416_4772_1_705 c i m (nat_lit 1) (ec81416_4772_1_17 c) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 483570327845851669908686800)) (ec81416_4772_1_796 c i m)) (ec81416_4772_1_705 c i m ec81416_4772_1_59 (ec81416_4772_1_559 m) (ec81416_4772_1_340 c) (ec81416_4772_1_791 c i m))) ((ec81416_4772_1_558 c m).2.2.2.2.2.2.2.2.2.2.1 ((ec81416_4772_1_558 c m).1 hc (ec81416_4772_1_674 c C i genericMarker m a))))) (ec81416_4772_1_709 c i m ec81416_4772_1_449 ec81416_4772_1_401 Bool.false Bool.true (ec81416_4772_1_707 c i m ec81416_4772_1_446 Bool.false (nat_lit 49) (ec81416_4772_1_710 c i m (ec81416_4772_1_605 c i m) (ec81416_4772_1_596 c i m) ec81416_4772_1_395 ec81416_4772_1_294 (ec81416_4772_1_711 c i m (ec81416_4772_1_581 i m) (ec81416_4772_1_17 c) ec81416_4772_1_304 ec81416_4772_1_214 (ec81416_4772_1_706 c i m ec81416_4772_1_195 (ec81416_4772_1_581 i m) (ec81416_4772_1_694 c i m) (ec81416_4772_1_704 c i m)) (ec81416_4772_1_706 c i m (nat_lit 1) (ec81416_4772_1_17 c) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 483570327845851669908686800)) (ec81416_4772_1_796 c i m))) (ec81416_4772_1_705 c i m ec81416_4772_1_190 (ec81416_4772_1_596 c i m) (ec81416_4772_1_682 c i m) (ec81416_4772_1_782 c i m)) (ec81416_4772_1_738 c hc C i genericMarker m a))) (ec81416_4772_1_707 c i m ec81416_4772_1_394 Bool.true (nat_lit 6553599) (ec81416_4772_1_714 c i m ec81416_4772_1_82 (ec81416_4772_1_567 i) ec81416_4772_1_236 ec81416_4772_1_286 (ec81416_4772_1_713 c i m ec81416_4772_1_52 ec81416_4772_1_225 (nat_lit 18446744073709551616) (ec81416_4772_1_706 c i m ec81416_4772_1_10 ec81416_4772_1_52 (ec81416_4772_1_74 c) (ec81416_4772_1_795 c i m))) (ec81416_4772_1_705 c i m ec81416_4772_1_181 (ec81416_4772_1_567 i) (ec81416_4772_1_670 c i m) (ec81416_4772_1_785 c i m)) (ec81416_4772_1_802 c C i genericMarker)))))

private theorem ec81416_4772_1_851 :
    ∀ (c C i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i → ∀ (m : Nat), ec81416_4772_1_21 i (ec81416_4772_1_19 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_766 c i m) (Nat.add ec81416_4772_1_336 ec81416_4772_1_342) Bool.false :=
  fun (c C i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i) (m : Nat) (a : ec81416_4772_1_21 i (ec81416_4772_1_19 m)) ↦ ec81416_4772_1_772 c i m (ec81416_4772_1_580 m) (ec81416_4772_1_587 m) ec81416_4772_1_336 ec81416_4772_1_342 (ec81416_4772_1_769 c i m ec81416_4772_1_111 (ec81416_4772_1_580 m) (ec81416_4772_1_667 c m) (ec81416_4772_1_824 c i m)) (ec81416_4772_1_765 c i m ec81416_4772_1_166 (ec81416_4772_1_587 m) (ec81416_4772_1_691 c m) (ec81416_4772_1_818 c i m)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec81416_4772_1_572 m) (ec81416_4772_1_573 m) (ec81416_4772_1_562 m).1 (ec81416_4772_1_837 c C i genericMarker m a))

private theorem ec81416_4772_1_852 :
    ∀ (c C i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i → ∀ (m : Nat), ec81416_4772_1_21 i (ec81416_4772_1_19 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_766 c i m) (Nat.mul (Nat.succ (nat_lit 49)) ec81416_4772_1_432) Bool.false :=
  fun (c C i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i) (m : Nat) (a : ec81416_4772_1_21 i (ec81416_4772_1_19 m)) ↦ ec81416_4772_1_770 c i m ec81416_4772_1_432 Bool.false (nat_lit 49) (ec81416_4772_1_851 c C i genericMarker m a)

private theorem ec81416_4772_1_853 :
    ∀ (c C i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i → ∀ (m : Nat), ec81416_4772_1_21 i (ec81416_4772_1_19 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_766 c i m) ec81416_4772_1_313 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_766 c i m) (Nat.add ec81416_4772_1_435 ec81416_4772_1_313) (Bool.or Bool.false Bool.true) :=
  fun (c C i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i) (m : Nat) (a : ec81416_4772_1_21 i (ec81416_4772_1_19 m)) ↦ ec81416_4772_1_771 c i m ec81416_4772_1_435 ec81416_4772_1_313 Bool.false Bool.true (ec81416_4772_1_852 c C i genericMarker m a)

private theorem ec81416_4772_1_854 :
    ∀ (c C i : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_750 c C i m) (Nat.add ec81416_4772_1_462 ec81416_4772_1_480) (Bool.or Bool.false Bool.false) :=
  fun (c C i : Real) (m : Nat) ↦ ec81416_4772_1_762 c C i m ec81416_4772_1_462 ec81416_4772_1_480 Bool.false Bool.false (ec81416_4772_1_755 c C i m ec81416_4772_1_461 Bool.false (nat_lit 34359738367) (ec81416_4772_1_763 c C i m (ec81416_4772_1_565 i) (ec81416_4772_1_564 i) ec81416_4772_1_350 ec81416_4772_1_397 (ec81416_4772_1_757 c C i m (ec81416_4772_1_540 i) ec81416_4772_1_344 (nat_lit 2) (ec81416_4772_1_813 c C i m)) (ec81416_4772_1_754 c C i m ec81416_4772_1_254 (ec81416_4772_1_564 i) (ec81416_4772_1_747 c C i m) (ec81416_4772_1_752 c C i m)) (ec81416_4772_1_588 i))) (ec81416_4772_1_755 c C i m ec81416_4772_1_478 Bool.false (nat_lit 1048575) (ec81416_4772_1_758 c C i m (ec81416_4772_1_611 c m) (ec81416_4772_1_617 c m) ec81416_4772_1_376 ec81416_4772_1_407 (ec81416_4772_1_753 c C i m ec81416_4772_1_228 (ec81416_4772_1_611 c m) (ec81416_4772_1_740 c C i m) (ec81416_4772_1_798 c C i m)) (ec81416_4772_1_760 c C i m (ec81416_4772_1_556 c m) (ec81416_4772_1_584 c m) ec81416_4772_1_282 ec81416_4772_1_290 (ec81416_4772_1_754 c C i m ec81416_4772_1_25 (ec81416_4772_1_556 c m) ec81416_4772_1_127 (ec81416_4772_1_827 c C i m)) (ec81416_4772_1_754 c C i m ec81416_4772_1_30 (ec81416_4772_1_584 c m) (ec81416_4772_1_586 c m) (ec81416_4772_1_825 c C i m))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist c (ec81416_4772_1_592 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_4772_1_19 m) (ec81416_4772_1_572 m)) (ec81416_4772_1_611 c m) (ec81416_4772_1_617 c m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec81416_4772_1_80 c (ec81416_4772_1_592 m)) (ec81416_4772_1_611 c m) (ec81416_4772_1_616 c m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge c (ec81416_4772_1_592 m) (ec81416_4772_1_175 c) (ec81416_4772_1_610 m) (ec81416_4772_1_616 c m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single c) (ec81416_4772_1_597 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL c ec81416_4772_1_52 (ec81416_4772_1_610 m) (ec81416_4772_1_610 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec81416_4772_1_610 m)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec81416_4772_1_592 m) c (ec81416_4772_1_610 m) (ec81416_4772_1_175 c) (ec81416_4772_1_616 c m) (ec81416_4772_1_597 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single c) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR c (ec81416_4772_1_610 m) ec81416_4772_1_52 (ec81416_4772_1_610 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec81416_4772_1_610 m))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.add c (ec81416_4772_1_19 m) (ec81416_4772_1_572 m) (ec81416_4772_1_556 c m) (ec81416_4772_1_584 c m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec81416_4772_1_556 c m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec81416_4772_1_584 c m))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec81416_4772_1_19 m) (ec81416_4772_1_572 m)))))

private theorem ec81416_4772_1_855 :
    ∀ (c C i : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_750 c C i m) ec81416_4772_1_507 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_750 c C i m) (Nat.add ec81416_4772_1_512 ec81416_4772_1_507) (Bool.or Bool.false Bool.false) :=
  fun (c C i : Real) (m : Nat) ↦ ec81416_4772_1_762 c C i m ec81416_4772_1_512 ec81416_4772_1_507 Bool.false Bool.false (ec81416_4772_1_854 c C i m)

private theorem ec81416_4772_1_856 :
    ∀ (c C i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i → ∀ (m : Nat), ec81416_4772_1_21 i (ec81416_4772_1_19 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_750 c C i m) (Nat.add ec81416_4772_1_457 ec81416_4772_1_484) (Bool.or Bool.false Bool.true) :=
  fun (c C i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i) (m : Nat) (a : ec81416_4772_1_21 i (ec81416_4772_1_19 m)) ↦ ec81416_4772_1_762 c C i m ec81416_4772_1_457 ec81416_4772_1_484 Bool.false Bool.true (ec81416_4772_1_755 c C i m ec81416_4772_1_454 Bool.false (nat_lit 34359738367) (ec81416_4772_1_756 c C i m (ec81416_4772_1_540 i) (ec81416_4772_1_559 m) ec81416_4772_1_344 ec81416_4772_1_392 (ec81416_4772_1_813 c C i m) (ec81416_4772_1_754 c C i m ec81416_4772_1_242 (ec81416_4772_1_559 m) (ec81416_4772_1_746 c C i m) (ec81416_4772_1_787 c C i m)) (ec81416_4772_1_676 c C i genericMarker m a))) (ec81416_4772_1_755 c C i m ec81416_4772_1_483 Bool.true (nat_lit 103079215103) (ec81416_4772_1_761 c C i m (ec81416_4772_1_576 i) (ec81416_4772_1_566 i) ec81416_4772_1_359 ec81416_4772_1_413 (ec81416_4772_1_757 c C i m (ec81416_4772_1_567 i) ec81416_4772_1_346 (nat_lit 65536) (ec81416_4772_1_753 c C i m ec81416_4772_1_192 (ec81416_4772_1_567 i) (ec81416_4772_1_720 c C i m) (ec81416_4772_1_807 c C i m))) (ec81416_4772_1_760 c C i m (ec81416_4772_1_540 i) ec81416_4772_1_93 ec81416_4772_1_345 ec81416_4772_1_280 (ec81416_4772_1_754 c C i m ec81416_4772_1_185 (ec81416_4772_1_540 i) (ec81416_4772_1_716 c C i m) (ec81416_4772_1_810 c C i m)) (ec81416_4772_1_832 c C i m)) (ec81416_4772_1_692 c C i genericMarker)))

private theorem ec81416_4772_1_857 :
    ∀ (c i : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_766 c i m) (Nat.add ec81416_4772_1_409 ec81416_4772_1_464) (Bool.or Bool.true Bool.false) :=
  fun (c i : Real) (m : Nat) ↦ ec81416_4772_1_771 c i m ec81416_4772_1_409 ec81416_4772_1_464 Bool.true Bool.false (ec81416_4772_1_775 c i m ec81416_4772_1_209 ec81416_4772_1_84 ec81416_4772_1_324 ec81416_4772_1_287 (ec81416_4772_1_778 c i m ec81416_4772_1_201 ec81416_4772_1_307 (nat_lit 100) (ec81416_4772_1_769 c i m ec81416_4772_1_41 ec81416_4772_1_201 (ec81416_4772_1_608 m) (ec81416_4772_1_828 c i m))) (ec81416_4772_1_780 c i m (nat_lit 70) (ec81416_4772_1_835 c i m)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2) (ec81416_4772_1_770 c i m ec81416_4772_1_458 Bool.false (nat_lit 49) (ec81416_4772_1_776 c i m (ec81416_4772_1_565 i) (ec81416_4772_1_564 i) ec81416_4772_1_357 ec81416_4772_1_388 (ec81416_4772_1_778 c i m (ec81416_4772_1_540 i) ec81416_4772_1_348 (nat_lit 2) (ec81416_4772_1_769 c i m ec81416_4772_1_183 (ec81416_4772_1_540 i) (ec81416_4772_1_697 c m) (ec81416_4772_1_814 c i m))) (ec81416_4772_1_765 c i m ec81416_4772_1_230 (ec81416_4772_1_564 i) (ec81416_4772_1_739 c i m) (ec81416_4772_1_799 c i m)) (ec81416_4772_1_588 i)))

private theorem ec81416_4772_1_858 :
    ∀ (c C i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i → ∀ (m : Nat), ec81416_4772_1_21 i (ec81416_4772_1_19 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_750 c C i m) ec81416_4772_1_522 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_750 c C i m) (Nat.add ec81416_4772_1_511 ec81416_4772_1_522) (Bool.or Bool.true Bool.false) :=
  fun (c C i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i) (m : Nat) (a : ec81416_4772_1_21 i (ec81416_4772_1_19 m)) ↦ ec81416_4772_1_762 c C i m ec81416_4772_1_511 ec81416_4772_1_522 Bool.true Bool.false (ec81416_4772_1_856 c C i genericMarker m a)

private theorem ec81416_4772_1_859 :
    ∀ (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (C i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i → ∀ (m : Nat), ec81416_4772_1_21 i (ec81416_4772_1_19 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_766 c i m) (Nat.add ec81416_4772_1_441 ec81416_4772_1_496) (Bool.or Bool.false Bool.false) :=
  fun (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (C i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i) (m : Nat) (a : ec81416_4772_1_21 i (ec81416_4772_1_19 m)) ↦ ec81416_4772_1_771 c i m ec81416_4772_1_441 ec81416_4772_1_496 Bool.false Bool.false (ec81416_4772_1_770 c i m ec81416_4772_1_437 Bool.false (nat_lit 3276774) (ec81416_4772_1_772 c i m (ec81416_4772_1_567 i) (ec81416_4772_1_570 m) ec81416_4772_1_354 ec81416_4772_1_338 (ec81416_4772_1_815 c i m) (ec81416_4772_1_765 c i m ec81416_4772_1_154 (ec81416_4772_1_570 m) (ec81416_4772_1_677 c m) (ec81416_4772_1_821 c i m)) (ec81416_4772_1_725 c C i genericMarker m a))) (ec81416_4772_1_770 c i m ec81416_4772_1_495 Bool.false (nat_lit 49) (ec81416_4772_1_776 c i m (ec81416_4772_1_605 c i m) (ec81416_4772_1_596 c i m) ec81416_4772_1_459 ec81416_4772_1_365 (ec81416_4772_1_777 c i m (ec81416_4772_1_581 i m) (ec81416_4772_1_17 c) ec81416_4772_1_371 ec81416_4772_1_375 (ec81416_4772_1_769 c i m ec81416_4772_1_204 (ec81416_4772_1_581 i m) (ec81416_4772_1_724 c i m) (ec81416_4772_1_806 c i m)) (ec81416_4772_1_769 c i m ec81416_4772_1_211 (ec81416_4772_1_17 c) (ec81416_4772_1_731 c i m) (ec81416_4772_1_804 c i m))) (ec81416_4772_1_765 c i m ec81416_4772_1_197 (ec81416_4772_1_596 c i m) (ec81416_4772_1_718 c i m) (ec81416_4772_1_808 c i m)) (ec81416_4772_1_738 c hc C i genericMarker m a)))

private theorem ec81416_4772_1_860 :
    ∀ (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (C i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i → ∀ (m : Nat), ec81416_4772_1_21 i (ec81416_4772_1_19 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_766 c i m) ec81416_4772_1_509 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_766 c i m) (Nat.add ec81416_4772_1_518 ec81416_4772_1_509) (Bool.or Bool.false Bool.true) :=
  fun (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (C i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i) (m : Nat) (a : ec81416_4772_1_21 i (ec81416_4772_1_19 m)) ↦ ec81416_4772_1_771 c i m ec81416_4772_1_518 ec81416_4772_1_509 Bool.false Bool.true (ec81416_4772_1_859 c hc C i genericMarker m a)

private theorem ec81416_4772_1_861 :
    ∀ (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (C i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i → ∀ (m : Nat), ec81416_4772_1_21 i (ec81416_4772_1_19 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_766 c i m) (Nat.add ec81416_4772_1_318 ec81416_4772_1_444) Bool.false :=
  fun (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (C i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i) (m : Nat) (a : ec81416_4772_1_21 i (ec81416_4772_1_19 m)) ↦ ec81416_4772_1_774 c i m (ec81416_4772_1_601 c m) (ec81416_4772_1_27 c (ec81416_4772_1_580 m)) ec81416_4772_1_318 ec81416_4772_1_444 (ec81416_4772_1_769 c i m ec81416_4772_1_62 (ec81416_4772_1_601 c m) (ec81416_4772_1_632 m) (ec81416_4772_1_826 c i m)) (ec81416_4772_1_773 c i m (ec81416_4772_1_17 c) (ec81416_4772_1_580 m) ec81416_4772_1_373 ec81416_4772_1_331 (ec81416_4772_1_765 c i m ec81416_4772_1_211 (ec81416_4772_1_17 c) (ec81416_4772_1_731 c i m) (ec81416_4772_1_804 c i m)) (ec81416_4772_1_765 c i m ec81416_4772_1_111 (ec81416_4772_1_580 m) (ec81416_4772_1_667 c m) (ec81416_4772_1_824 c i m))) ((ec81416_4772_1_585 c m).2.2.2.2.2.2.2.2.2.2.1 ((ec81416_4772_1_585 c m).1 hc (ec81416_4772_1_837 c C i genericMarker m a)))

private theorem ec81416_4772_1_862 :
    ∀ (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (C i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i → ∀ (m : Nat), ec81416_4772_1_21 i (ec81416_4772_1_19 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_766 c i m) (Nat.mul (Nat.succ (nat_lit 49)) ec81416_4772_1_487) Bool.false :=
  fun (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (C i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i) (m : Nat) (a : ec81416_4772_1_21 i (ec81416_4772_1_19 m)) ↦ ec81416_4772_1_770 c i m ec81416_4772_1_487 Bool.false (nat_lit 49) (ec81416_4772_1_861 c hc C i genericMarker m a)

private theorem ec81416_4772_1_863 :
    ∀ (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (C i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i → ∀ (m : Nat), ec81416_4772_1_21 i (ec81416_4772_1_19 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_766 c i m) ec81416_4772_1_433 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_766 c i m) (Nat.add ec81416_4772_1_490 ec81416_4772_1_433) (Bool.or Bool.false Bool.true) :=
  fun (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (C i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i) (m : Nat) (a : ec81416_4772_1_21 i (ec81416_4772_1_19 m)) ↦ ec81416_4772_1_771 c i m ec81416_4772_1_490 ec81416_4772_1_433 Bool.false Bool.true (ec81416_4772_1_862 c hc C i genericMarker m a)

private theorem ec81416_4772_1_864 :
    ∀ (c C i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i → ∀ (m : Nat), ec81416_4772_1_21 i (ec81416_4772_1_19 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_766 c i m) (Nat.add ec81416_4772_1_435 ec81416_4772_1_313) (Bool.or Bool.false Bool.true) :=
  fun (c C i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i) (m : Nat) (a : ec81416_4772_1_21 i (ec81416_4772_1_19 m)) ↦ ec81416_4772_1_853 c C i genericMarker m a (ec81416_4772_1_770 c i m ec81416_4772_1_292 Bool.true (nat_lit 181338411773592533309849529) (ec81416_4772_1_775 c i m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4772_1_52 (nat_lit 0) ec81416_4772_1_285 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_4772_1_766 c i m)) (ec81416_4772_1_835 c i m) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec81416_4772_1_865 :
    ∀ (c C i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i → ∀ (m : Nat), ec81416_4772_1_21 i (ec81416_4772_1_19 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_766 c i m) ec81416_4772_1_504 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_766 c i m) (Nat.add ec81416_4772_1_482 ec81416_4772_1_504) (Bool.or Bool.true Bool.true) :=
  fun (c C i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i) (m : Nat) (a : ec81416_4772_1_21 i (ec81416_4772_1_19 m)) ↦ ec81416_4772_1_771 c i m ec81416_4772_1_482 ec81416_4772_1_504 Bool.true Bool.true (ec81416_4772_1_864 c C i genericMarker m a)

private theorem ec81416_4772_1_866 :
    ∀ (c C i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_766 c i m) (Nat.add ec81416_4772_1_488 ec81416_4772_1_489) (Bool.or Bool.true Bool.true) :=
  fun (c C i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i) (m : Nat) ↦ ec81416_4772_1_839 c i m (ec81416_4772_1_846 c C i genericMarker m)

private theorem ec81416_4772_1_867 :
    ∀ (c C i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i → ∀ (m : Nat), ec81416_4772_1_21 i (ec81416_4772_1_19 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_766 c i m) (Nat.add ec81416_4772_1_520 ec81416_4772_1_506) (Bool.or Bool.false Bool.false) :=
  fun (c C i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i) (m : Nat) (a : ec81416_4772_1_21 i (ec81416_4772_1_19 m)) ↦ ec81416_4772_1_842 c C i genericMarker m a (ec81416_4772_1_848 c C i genericMarker m a)

private theorem ec81416_4772_1_868 :
    ∀ (c C i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i → ∀ (m : Nat), ec81416_4772_1_21 i (ec81416_4772_1_19 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_766 c i m) ec81416_4772_1_529 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_766 c i m) (Nat.add ec81416_4772_1_528 ec81416_4772_1_529) (Bool.or Bool.false Bool.true) :=
  fun (c C i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i) (m : Nat) (a : ec81416_4772_1_21 i (ec81416_4772_1_19 m)) ↦ ec81416_4772_1_771 c i m ec81416_4772_1_528 ec81416_4772_1_529 Bool.false Bool.true (ec81416_4772_1_867 c C i genericMarker m a)

private theorem ec81416_4772_1_869 :
    ∀ (c C i : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_750 c C i m) (Nat.add ec81416_4772_1_512 ec81416_4772_1_507) (Bool.or Bool.false Bool.false) :=
  fun (c C i : Real) (m : Nat) ↦ ec81416_4772_1_855 c C i m (ec81416_4772_1_762 c C i m ec81416_4772_1_451 ec81416_4772_1_453 Bool.false Bool.false (ec81416_4772_1_755 c C i m ec81416_4772_1_448 Bool.false (nat_lit 32767) (ec81416_4772_1_756 c C i m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec81416_4772_1_28 c)) (ec81416_4772_1_546 c C) ec81416_4772_1_372 ec81416_4772_1_341 (ec81416_4772_1_757 c C i m (ec81416_4772_1_28 c) ec81416_4772_1_369 (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec81416_4772_1_750 c C i m) (ec81416_4772_1_17 c) ec81416_4772_1_369 (ec81416_4772_1_754 c C i m ec81416_4772_1_220 (ec81416_4772_1_17 c) (ec81416_4772_1_736 c C i m) (ec81416_4772_1_800 c C i m)))) (ec81416_4772_1_817 c C i m) (ec81416_4772_1_547 c C (ec81416_4772_1_17 c) (ec81416_4772_1_309 c C (ec81416_4772_1_45 c) (ec81416_4772_1_20 C) (ec81416_4772_1_539 c C))).2)) (ec81416_4772_1_756 c C i m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) C) (ec81416_4772_1_546 c C) ec81416_4772_1_382 ec81416_4772_1_341 (ec81416_4772_1_757 c C i m C ec81416_4772_1_378 (nat_lit 1048576) (ec81416_4772_1_753 c C i m ec81416_4772_1_233 C (ec81416_4772_1_745 c C i m) (ec81416_4772_1_792 c C i m))) (ec81416_4772_1_817 c C i m) (ec81416_4772_1_547 c C C (ec81416_4772_1_552 c C (ec81416_4772_1_45 c) (ec81416_4772_1_20 C) (ec81416_4772_1_539 c C))).1))

private theorem ec81416_4772_1_870 :
    ∀ (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (C i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i → ∀ (m : Nat), ec81416_4772_1_21 i (ec81416_4772_1_19 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_750 c C i m) (Nat.add ec81416_4772_1_511 ec81416_4772_1_522) (Bool.or Bool.true Bool.false) :=
  fun (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (C i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i) (m : Nat) (a : ec81416_4772_1_21 i (ec81416_4772_1_19 m)) ↦ ec81416_4772_1_858 c C i genericMarker m a (ec81416_4772_1_762 c C i m ec81416_4772_1_503 ec81416_4772_1_494 Bool.false Bool.false (ec81416_4772_1_755 c C i m ec81416_4772_1_501 Bool.false (nat_lit 34359738367) (ec81416_4772_1_763 c C i m (ec81416_4772_1_602 i m) (ec81416_4772_1_581 i m) ec81416_4772_1_472 ec81416_4772_1_364 (ec81416_4772_1_759 c C i m (ec81416_4772_1_559 m) (ec81416_4772_1_564 i) ec81416_4772_1_386 ec81416_4772_1_396 (ec81416_4772_1_753 c C i m ec81416_4772_1_242 (ec81416_4772_1_559 m) (ec81416_4772_1_746 c C i m) (ec81416_4772_1_787 c C i m)) (ec81416_4772_1_753 c C i m ec81416_4772_1_254 (ec81416_4772_1_564 i) (ec81416_4772_1_747 c C i m) (ec81416_4772_1_752 c C i m))) (ec81416_4772_1_754 c C i m ec81416_4772_1_205 (ec81416_4772_1_581 i m) (ec81416_4772_1_732 c C i m) (ec81416_4772_1_803 c C i m)) (ec81416_4772_1_730 c C i genericMarker m a))) (ec81416_4772_1_755 c C i m ec81416_4772_1_491 Bool.false (nat_lit 34359738367) (ec81416_4772_1_763 c C i m (ec81416_4772_1_605 c i m) (ec81416_4772_1_596 c i m) ec81416_4772_1_455 ec81416_4772_1_353 (ec81416_4772_1_759 c C i m (ec81416_4772_1_581 i m) (ec81416_4772_1_17 c) ec81416_4772_1_363 ec81416_4772_1_370 (ec81416_4772_1_753 c C i m ec81416_4772_1_205 (ec81416_4772_1_581 i m) (ec81416_4772_1_732 c C i m) (ec81416_4772_1_803 c C i m)) (ec81416_4772_1_753 c C i m ec81416_4772_1_220 (ec81416_4772_1_17 c) (ec81416_4772_1_736 c C i m) (ec81416_4772_1_800 c C i m))) (ec81416_4772_1_754 c C i m ec81416_4772_1_199 (ec81416_4772_1_596 c i m) (ec81416_4772_1_723 c C i m) (ec81416_4772_1_805 c C i m)) (ec81416_4772_1_738 c hc C i genericMarker m a))))

private theorem ec81416_4772_1_871 :
    ∀ (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (C i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i → ∀ (m : Nat), ec81416_4772_1_21 i (ec81416_4772_1_19 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_750 c C i m) ec81416_4772_1_525 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_750 c C i m) (Nat.add ec81416_4772_1_531 ec81416_4772_1_525) (Bool.or Bool.true Bool.true) :=
  fun (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (C i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i) (m : Nat) (a : ec81416_4772_1_21 i (ec81416_4772_1_19 m)) ↦ ec81416_4772_1_762 c C i m ec81416_4772_1_531 ec81416_4772_1_525 Bool.true Bool.true (ec81416_4772_1_870 c hc C i genericMarker m a)

private theorem ec81416_4772_1_872 :
    ∀ (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (C i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i → ∀ (m : Nat), ec81416_4772_1_21 i (ec81416_4772_1_19 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_766 c i m) (Nat.add ec81416_4772_1_490 ec81416_4772_1_433) (Bool.or Bool.false Bool.true) :=
  fun (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (C i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i) (m : Nat) (a : ec81416_4772_1_21 i (ec81416_4772_1_19 m)) ↦ ec81416_4772_1_863 c hc C i genericMarker m a (ec81416_4772_1_770 c i m ec81416_4772_1_430 Bool.true (nat_lit 9830374) (ec81416_4772_1_775 c i m ec81416_4772_1_82 (ec81416_4772_1_567 i) ec81416_4772_1_289 ec81416_4772_1_358 (ec81416_4772_1_778 c i m ec81416_4772_1_52 ec81416_4772_1_278 (nat_lit 18446744073709551616) (ec81416_4772_1_769 c i m (nat_lit 1) ec81416_4772_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 725353647094370133934082800)) (ec81416_4772_1_834 c i m))) (ec81416_4772_1_765 c i m ec81416_4772_1_191 (ec81416_4772_1_567 i) (ec81416_4772_1_701 c i m) (ec81416_4772_1_811 c i m)) (ec81416_4772_1_802 c C i genericMarker)))

private theorem ec81416_4772_1_873 :
    ∀ (c C i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_766 c i m) (Nat.add ec81416_4772_1_510 ec81416_4772_1_519) (Bool.or Bool.false Bool.true) :=
  fun (c C i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i) (m : Nat) ↦ ec81416_4772_1_771 c i m ec81416_4772_1_510 ec81416_4772_1_519 Bool.false Bool.true (ec81416_4772_1_771 c i m ec81416_4772_1_456 ec81416_4772_1_481 Bool.false Bool.false (ec81416_4772_1_770 c i m ec81416_4772_1_452 Bool.false (nat_lit 24) (ec81416_4772_1_774 c i m (ec81416_4772_1_607 m) (ec81416_4772_1_575 m) ec81416_4772_1_405 ec81416_4772_1_296 (ec81416_4772_1_778 c i m (ec81416_4772_1_594 m) ec81416_4772_1_403 (nat_lit 2) (ec81416_4772_1_769 c i m ec81416_4772_1_257 (ec81416_4772_1_594 m) (ec81416_4772_1_748 c i m) (ec81416_4772_1_767 c i m))) (ec81416_4772_1_833 c i m) (ec81416_4772_1_689 m))) (ec81416_4772_1_770 c i m ec81416_4772_1_479 Bool.false (nat_lit 49) (ec81416_4772_1_774 c i m (ec81416_4772_1_636 m) (ec81416_4772_1_594 m) ec81416_4772_1_400 ec81416_4772_1_402 (ec81416_4772_1_769 c i m ec81416_4772_1_255 (ec81416_4772_1_636 m) (ec81416_4772_1_744 c i m) (ec81416_4772_1_788 c i m)) (ec81416_4772_1_765 c i m ec81416_4772_1_257 (ec81416_4772_1_594 m) (ec81416_4772_1_748 c i m) (ec81416_4772_1_767 c i m)) (ec81416_4772_1_633 m)))) (ec81416_4772_1_866 c C i genericMarker m)

private theorem ec81416_4772_1_874 :
    ∀ (c C i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i → ∀ (m : Nat), ec81416_4772_1_21 i (ec81416_4772_1_19 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_766 c i m) (Nat.add ec81416_4772_1_482 ec81416_4772_1_504) (Bool.or Bool.true Bool.true) :=
  fun (c C i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i) (m : Nat) (a : ec81416_4772_1_21 i (ec81416_4772_1_19 m)) ↦ ec81416_4772_1_865 c C i genericMarker m a (ec81416_4772_1_857 c i m)

private theorem ec81416_4772_1_875 :
    ∀ (c C i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i → ∀ (m : Nat), ec81416_4772_1_21 i (ec81416_4772_1_19 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_766 c i m) ec81416_4772_1_530 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_766 c i m) (Nat.add ec81416_4772_1_521 ec81416_4772_1_530) (Bool.or Bool.true Bool.true) :=
  fun (c C i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i) (m : Nat) (a : ec81416_4772_1_21 i (ec81416_4772_1_19 m)) ↦ ec81416_4772_1_771 c i m ec81416_4772_1_521 ec81416_4772_1_530 Bool.true Bool.true (ec81416_4772_1_874 c C i genericMarker m a)

private theorem ec81416_4772_1_876 :
    ∀ (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (C i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i → ∀ (m : Nat), ec81416_4772_1_21 i (ec81416_4772_1_19 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_766 c i m) (Nat.add ec81416_4772_1_518 ec81416_4772_1_509) (Bool.or Bool.false Bool.true) :=
  fun (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (C i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i) (m : Nat) (a : ec81416_4772_1_21 i (ec81416_4772_1_19 m)) ↦ ec81416_4772_1_860 c hc C i genericMarker m a (ec81416_4772_1_872 c hc C i genericMarker m a)

private theorem ec81416_4772_1_877 :
    ∀ (c C i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i → ∀ (m : Nat), ec81416_4772_1_21 i (ec81416_4772_1_19 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_766 c i m) (Nat.add ec81416_4772_1_521 ec81416_4772_1_530) (Bool.or Bool.true Bool.true) :=
  fun (c C i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i) (m : Nat) (a : ec81416_4772_1_21 i (ec81416_4772_1_19 m)) ↦ ec81416_4772_1_875 c C i genericMarker m a (ec81416_4772_1_873 c C i genericMarker m)

private theorem ec81416_4772_1_878 :
    ∀ (c C i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i → ∀ (m : Nat), ec81416_4772_1_21 i (ec81416_4772_1_19 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_766 c i m) ec81416_4772_1_535 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_766 c i m) (Nat.add ec81416_4772_1_533 ec81416_4772_1_535) (Bool.or Bool.true Bool.true) :=
  fun (c C i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i) (m : Nat) (a : ec81416_4772_1_21 i (ec81416_4772_1_19 m)) ↦ ec81416_4772_1_771 c i m ec81416_4772_1_533 ec81416_4772_1_535 Bool.true Bool.true (ec81416_4772_1_877 c C i genericMarker m a)

private theorem ec81416_4772_1_879 :
    ∀ (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (C i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i → ∀ (m : Nat), ec81416_4772_1_21 i (ec81416_4772_1_19 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_766 c i m) (Nat.add ec81416_4772_1_528 ec81416_4772_1_529) (Bool.or Bool.false Bool.true) :=
  fun (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (C i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i) (m : Nat) (a : ec81416_4772_1_21 i (ec81416_4772_1_19 m)) ↦ ec81416_4772_1_868 c C i genericMarker m a (ec81416_4772_1_876 c hc C i genericMarker m a)

private theorem ec81416_4772_1_880 :
    ∀ (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (C i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i → ∀ (m : Nat), ec81416_4772_1_21 i (ec81416_4772_1_19 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_766 c i m) (Nat.add ec81416_4772_1_533 ec81416_4772_1_535) (Bool.or Bool.true Bool.true) :=
  fun (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (C i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i) (m : Nat) (a : ec81416_4772_1_21 i (ec81416_4772_1_19 m)) ↦ ec81416_4772_1_878 c C i genericMarker m a (ec81416_4772_1_879 c hc C i genericMarker m a)

private theorem ec81416_4772_1_881 :
    ∀ (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (C i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i → ∀ (m : Nat), ec81416_4772_1_21 i (ec81416_4772_1_19 m) → @LT.lt Real Real.instLT (ec81416_4772_1_612 c m) (ec81416_4772_1_596 c i m) :=
  fun (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (C i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i) (m : Nat) (a : ec81416_4772_1_21 i (ec81416_4772_1_19 m)) ↦ ec81416_4772_1_845 c i m (ec81416_4772_1_880 c hc C i genericMarker m a)

private theorem ec81416_4772_1_882 :
    ∀ (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (C i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i → ∀ (m : Nat), ec81416_4772_1_21 i (ec81416_4772_1_19 m) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec81416_4772_1_582 c i m) (ec81416_4772_1_599 c m) → False :=
  fun (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (C i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i) (m : Nat) (a : ec81416_4772_1_21 i (ec81416_4772_1_19 m)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec81416_4772_1_582 c i m) (ec81416_4772_1_599 c m)) (ec81416_4772_1_596 c i m) (ec81416_4772_1_612 c m) (ec81416_4772_1_600 c i m (ec81416_4772_1_584 c m) (ec81416_4772_1_729 c hc C i genericMarker m a)) (ec81416_4772_1_881 c hc C i genericMarker m a)

private theorem ec81416_4772_1_883 :
    ∀ (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (C i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i → ∀ (m : Nat), ec81416_4772_1_21 i (ec81416_4772_1_19 m) → @LT.lt Real Real.instLT (ec81416_4772_1_599 c m) (ec81416_4772_1_582 c i m) :=
  fun (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (C i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i) (m : Nat) (a : ec81416_4772_1_21 i (ec81416_4772_1_19 m)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec81416_4772_1_582 c i m) (ec81416_4772_1_599 c m) (ec81416_4772_1_882 c hc C i genericMarker m a)

private theorem ec81416_4772_1_884 :
    ∀ (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (C i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i → ∀ (m : Nat), ec81416_4772_1_21 i (ec81416_4772_1_19 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_750 c C i m) (Nat.add ec81416_4772_1_303 ec81416_4772_1_325) Bool.true :=
  fun (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (C i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i) (m : Nat) (a : ec81416_4772_1_21 i (ec81416_4772_1_19 m)) ↦ ec81416_4772_1_761 c C i m (ec81416_4772_1_599 c m) (ec81416_4772_1_582 c i m) ec81416_4772_1_303 ec81416_4772_1_325 (ec81416_4772_1_757 c C i m (ec81416_4772_1_584 c m) ec81416_4772_1_298 (nat_lit 4) (ec81416_4772_1_753 c C i m ec81416_4772_1_30 (ec81416_4772_1_584 c m) (ec81416_4772_1_586 c m) (ec81416_4772_1_825 c C i m))) (ec81416_4772_1_823 c C i m) (ec81416_4772_1_883 c hc C i genericMarker m a)

private theorem ec81416_4772_1_885 :
    ∀ (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (C i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i → ∀ (m : Nat), ec81416_4772_1_21 i (ec81416_4772_1_19 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_750 c C i m) (Nat.mul (Nat.succ (nat_lit 262143)) ec81416_4772_1_411) Bool.true :=
  fun (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (C i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i) (m : Nat) (a : ec81416_4772_1_21 i (ec81416_4772_1_19 m)) ↦ ec81416_4772_1_755 c C i m ec81416_4772_1_411 Bool.true (nat_lit 262143) (ec81416_4772_1_884 c hc C i genericMarker m a)

private theorem ec81416_4772_1_886 :
    ∀ (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (C i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i → ∀ (m : Nat), ec81416_4772_1_21 i (ec81416_4772_1_19 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_750 c C i m) (Nat.add ec81416_4772_1_429 ec81416_4772_1_416) (Bool.or Bool.true Bool.true) :=
  fun (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (C i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i) (m : Nat) (a : ec81416_4772_1_21 i (ec81416_4772_1_19 m)) ↦ ec81416_4772_1_762 c C i m ec81416_4772_1_429 ec81416_4772_1_416 Bool.true Bool.true (ec81416_4772_1_755 c C i m ec81416_4772_1_417 Bool.true (nat_lit 6755399441022974) (ec81416_4772_1_761 c C i m ec81416_4772_1_82 (ec81416_4772_1_567 i) ec81416_4772_1_281 ec81416_4772_1_349 (ec81416_4772_1_757 c C i m ec81416_4772_1_52 ec81416_4772_1_273 (nat_lit 18446744073709551616) (ec81416_4772_1_753 c C i m (nat_lit 1) ec81416_4772_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 498460498416925526939744929155514372)) (ec81416_4772_1_829 c C i m))) (ec81416_4772_1_809 c C i m) (ec81416_4772_1_802 c C i genericMarker))) (ec81416_4772_1_885 c hc C i genericMarker m a)

private theorem ec81416_4772_1_890 :
    ∀ (c i : Real) (m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_703 c i m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_703 c i m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_703 c i m) (Nat.add k l) (Bool.or s t) :=
  fun (c i : Real) (m : Nat) ↦ ec81416_4772_1_709 c i m

private theorem ec81416_4772_1_891 :
    ∀ (c i : Real) (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_703 c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_703 c i m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_703 c i m) (Nat.add k l) Bool.true :=
  fun (c i : Real) (m : Nat) ↦ ec81416_4772_1_714 c i m

private theorem ec81416_4772_1_893 :
    ∀ (c i : Real) (m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_703 c i m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_703 c i m) (Nat.mul (Nat.succ n) k) s :=
  fun (c i : Real) (m : Nat) ↦ ec81416_4772_1_707 c i m

private theorem ec81416_4772_1_896 :
    ∀ (c i : Real) (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908686800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669908686800) ec81416_4772_1_203 (ec81416_4772_1_700 c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908686800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908686800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669908686800) ec81416_4772_1_203 (ec81416_4772_1_700 c i m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4772_1_203 d) :=
  fun (c i : Real) (m : Nat) ↦ ec81416_4772_1_706 c i m

private theorem ec81416_4772_1_897 :
    ∀ (c i : Real) (m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_703 c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_703 c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (c i : Real) (m : Nat) ↦ ec81416_4772_1_713 c i m

private theorem ec81416_4772_1_898 :
    ∀ (c i : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669908686800) ec81416_4772_1_203 (ec81416_4772_1_700 c i m)) ec81416_4772_1_52 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4772_1_203 ec81416_4772_1_10) :=
  fun (c i : Real) (m : Nat) ↦ ec81416_4772_1_797 c i m

private theorem ec81416_4772_1_899 :
    ∀ (c i : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669908686800) ec81416_4772_1_203 (ec81416_4772_1_700 c i m) ec81416_4772_1_59 (ec81416_4772_1_340 c) :=
  fun (c i : Real) (m : Nat) ↦ ec81416_4772_1_793 c i m

private theorem ec81416_4772_1_901 :
    ∀ (c i : Real) (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908686800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669908686800) ec81416_4772_1_203 (ec81416_4772_1_700 c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908686800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908686800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669908686800) ec81416_4772_1_203 (ec81416_4772_1_700 c i m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4772_1_203 d) :=
  fun (c i : Real) (m : Nat) ↦ ec81416_4772_1_705 c i m

private theorem ec81416_4772_1_902 :
    ∀ (c C i : Real) (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 498460498416925526939744929155514372) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_259 (ec81416_4772_1_749 c C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 498460498416925526939744929155514372) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 498460498416925526939744929155514372) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_259 (ec81416_4772_1_749 c C i m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4772_1_259 d) :=
  fun (c C i : Real) (m : Nat) ↦ ec81416_4772_1_753 c C i m

private theorem ec81416_4772_1_903 :
    ∀ (c C i : Real) (m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_750 c C i m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_750 c C i m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_750 c C i m) (Nat.add k l) (Bool.or s t) :=
  fun (c C i : Real) (m : Nat) ↦ ec81416_4772_1_762 c C i m

private theorem ec81416_4772_1_904 :
    ∀ (c C i : Real) (m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_750 c C i m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_750 c C i m) (Nat.mul (Nat.succ n) k) s :=
  fun (c C i : Real) (m : Nat) ↦ ec81416_4772_1_755 c C i m

private theorem ec81416_4772_1_905 :
    ∀ (c C i : Real) (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_750 c C i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4772_1_750 c C i m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4772_1_750 c C i m) (Nat.add k l) Bool.true :=
  fun (c C i : Real) (m : Nat) ↦ ec81416_4772_1_761 c C i m

private theorem ec81416_4772_1_906 :
    ∀ (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (C i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i → ∀ (m : Nat), ec81416_4772_1_21 i (ec81416_4772_1_19 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_4772_1_571 i m) c) :=
  fun (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (C i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i) (m : Nat) (a : ec81416_4772_1_21 i (ec81416_4772_1_19 m)) ↦ ec81416_4772_1_729 c hc C i genericMarker m a

private theorem ec81416_4772_1_907 :
    ∀ (c C i : Real) (m : Nat), Not (ec81416_4772_1_21 (ec81416_4772_1_615 c C m) (ec81416_4772_1_582 c i m)) → @LT.lt Real Real.instLT (ec81416_4772_1_894 c i m) (ec81416_4772_1_900 c C m) :=
  fun (c C i : Real) (m : Nat) (h : Not (ec81416_4772_1_21 (ec81416_4772_1_615 c C m) (ec81416_4772_1_582 c i m))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec81416_4772_1_900 c C m) (ec81416_4772_1_894 c i m) h

private theorem ec81416_4772_1_908 :
    ∀ (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (C i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i → ∀ (m : Nat), ec81416_4772_1_21 i (ec81416_4772_1_19 m) → Not (ec81416_4772_1_21 (ec81416_4772_1_615 c C m) (ec81416_4772_1_582 c i m)) → False :=
  fun (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (C i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i) (m : Nat) (a : ec81416_4772_1_21 i (ec81416_4772_1_19 m)) (h : Not (ec81416_4772_1_21 (ec81416_4772_1_615 c C m) (ec81416_4772_1_582 c i m))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 483570327845851669908686800) ec81416_4772_1_203 (ec81416_4772_1_700 c i m) (Nat.add ec81416_4772_1_516 ec81416_4772_1_526) (ec81416_4772_1_890 c i m ec81416_4772_1_516 ec81416_4772_1_526 Bool.true Bool.true (ec81416_4772_1_890 c i m ec81416_4772_1_477 ec81416_4772_1_475 Bool.true Bool.true (ec81416_4772_1_890 c i m ec81416_4772_1_442 ec81416_4772_1_248 Bool.false Bool.true (ec81416_4772_1_893 c i m ec81416_4772_1_438 Bool.false (nat_lit 49) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_4772_1_892 c i m) (ec81416_4772_1_895 c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_4772_1_888 c m) ec81416_4772_1_216) ec81416_4772_1_291 ec81416_4772_1_381 (ec81416_4772_1_896 c i m ec81416_4772_1_190 (ec81416_4772_1_895 c i m) (ec81416_4772_1_682 c i m) (ec81416_4772_1_782 c i m)) (ec81416_4772_1_712 c i m (ec81416_4772_1_888 c m) ec81416_4772_1_216 ec81416_4772_1_251 ec81416_4772_1_246 (ec81416_4772_1_901 c i m ec81416_4772_1_114 (ec81416_4772_1_888 c m) (ec81416_4772_1_590 c m) (ec81416_4772_1_790 c i m)) (ec81416_4772_1_708 c i m ec81416_4772_1_201 ec81416_4772_1_238 (nat_lit 2) (ec81416_4772_1_901 c i m ec81416_4772_1_29 ec81416_4772_1_201 (ec81416_4772_1_196 c) (ec81416_4772_1_899 c i m)))) (ec81416_4772_1_600 c i m (ec81416_4772_1_887 c m) (ec81416_4772_1_906 c hc C i genericMarker m a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 498460498416925526939744929155514372) ec81416_4772_1_259 (ec81416_4772_1_749 c C i m) (Nat.add ec81416_4772_1_532 ec81416_4772_1_534) (ec81416_4772_1_894 c i m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec81416_4772_1_887 c m)) ec81416_4772_1_325 (Nat.mul (nat_lit 4) ec81416_4772_1_279) (ec81416_4772_1_823 c C i m) (ec81416_4772_1_757 c C i m (ec81416_4772_1_887 c m) ec81416_4772_1_279 (nat_lit 4) (ec81416_4772_1_902 c C i m ec81416_4772_1_25 (ec81416_4772_1_887 c m) ec81416_4772_1_127 (ec81416_4772_1_827 c C i m))) (nat_lit 262143) ((by decide +kernel)) Bool.true (ec81416_4772_1_903 c C i m ec81416_4772_1_532 ec81416_4772_1_534 Bool.true Bool.true (ec81416_4772_1_903 c C i m ec81416_4772_1_524 ec81416_4772_1_527 Bool.true Bool.false (ec81416_4772_1_903 c C i m ec81416_4772_1_476 ec81416_4772_1_517 Bool.true Bool.true (ec81416_4772_1_903 c C i m ec81416_4772_1_428 ec81416_4772_1_301 Bool.true Bool.true (ec81416_4772_1_904 c C i m ec81416_4772_1_418 Bool.true (nat_lit 524287) (ec81416_4772_1_905 c C i m (ec81416_4772_1_894 c i m) (ec81416_4772_1_900 c C m) ec81416_4772_1_319 ec81416_4772_1_334 (ec81416_4772_1_902 c C i m ec81416_4772_1_103 (ec81416_4772_1_894 c i m) (ec81416_4772_1_673 c C m) (ec81416_4772_1_820 c C i m)) (ec81416_4772_1_819 c C i m) (ec81416_4772_1_907 c C i m h))) (ec81416_4772_1_904 c C i m ec81416_4772_1_276 Bool.true (nat_lit 124615124604231381620093582791671807) (ec81416_4772_1_905 c C i m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4772_1_52 (nat_lit 0) ec81416_4772_1_267 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_4772_1_750 c C i m)) (ec81416_4772_1_830 c C i m) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec81416_4772_1_849 c C i genericMarker m)) (ec81416_4772_1_869 c C i m)) (ec81416_4772_1_871 c hc C i genericMarker m a (ec81416_4772_1_903 c C i m ec81416_4772_1_508 ec81416_4772_1_499 Bool.true Bool.true (ec81416_4772_1_903 c C i m ec81416_4772_1_473 ec81416_4772_1_434 Bool.true Bool.true (ec81416_4772_1_904 c C i m ec81416_4772_1_471 Bool.true (nat_lit 524287) (ec81416_4772_1_847 c C i m ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec81416_4772_1_900 c C m)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4772_1_900 c C m) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4772_1_894 c i m) (ec81416_4772_1_900 c C m) ((ec81416_4772_1_604 c i m).1 ((ec81416_4772_1_589 i m).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules m).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules i ec81416_4772_1_34 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 1))).1) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c hc)) (ec81416_4772_1_907 c C i m h)))))) (ec81416_4772_1_904 c C i m ec81416_4772_1_431 Bool.true (nat_lit 34359738367) (ec81416_4772_1_905 c C i m (ec81416_4772_1_895 c i m) (ec81416_4772_1_889 c C m) ec81416_4772_1_356 ec81416_4772_1_308 (ec81416_4772_1_902 c C i m ec81416_4772_1_199 (ec81416_4772_1_895 c i m) (ec81416_4772_1_723 c C i m) (ec81416_4772_1_805 c C i m)) (ec81416_4772_1_754 c C i m ec81416_4772_1_54 (ec81416_4772_1_889 c C m) (ec81416_4772_1_641 c m) (ec81416_4772_1_822 c C i m)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec81416_4772_1_894 c i m) (ec81416_4772_1_900 c C m) (ec81416_4772_1_907 c C i m h) (ec81416_4772_1_906 c hc C i genericMarker m a))))) (ec81416_4772_1_886 c hc C i genericMarker m a)))))))) (ec81416_4772_1_893 c i m ec81416_4772_1_237 Bool.true (nat_lit 120892581961462917365759929) (ec81416_4772_1_891 c i m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4772_1_52 (nat_lit 0) ec81416_4772_1_224 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_4772_1_892 c i m)) (ec81416_4772_1_898 c i m) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec81416_4772_1_890 c i m ec81416_4772_1_368 ec81416_4772_1_406 Bool.true Bool.false (ec81416_4772_1_891 c i m ec81416_4772_1_209 ec81416_4772_1_84 ec81416_4772_1_243 ec81416_4772_1_239 (ec81416_4772_1_897 c i m ec81416_4772_1_201 ec81416_4772_1_231 (nat_lit 100) (ec81416_4772_1_896 c i m ec81416_4772_1_29 ec81416_4772_1_201 (ec81416_4772_1_196 c) (ec81416_4772_1_899 c i m))) (ec81416_4772_1_715 c i m (nat_lit 70) (ec81416_4772_1_898 c i m)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2) (ec81416_4772_1_893 c i m ec81416_4772_1_404 Bool.false (nat_lit 49) (ec81416_4772_1_710 c i m (ec81416_4772_1_565 i) (ec81416_4772_1_564 i) ec81416_4772_1_277 ec81416_4772_1_260 (ec81416_4772_1_897 c i m (ec81416_4772_1_540 i) ec81416_4772_1_272 (nat_lit 2) (ec81416_4772_1_896 c i m ec81416_4772_1_171 (ec81416_4772_1_540 i) (ec81416_4772_1_661 c i m) (ec81416_4772_1_786 c i m))) (ec81416_4772_1_901 c i m ec81416_4772_1_142 (ec81416_4772_1_564 i) (ec81416_4772_1_639 c m) (ec81416_4772_1_789 c i m)) (ec81416_4772_1_588 i))))) (ec81416_4772_1_850 c hc C i genericMarker m a)) ((by decide +kernel))

private theorem ec81416_4772_1_909 :
    ∀ (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (C i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i → ∀ (m : Nat), ec81416_4772_1_21 i (ec81416_4772_1_19 m) → ec81416_4772_1_21 (ec81416_4772_1_615 c C m) (ec81416_4772_1_582 c i m) :=
  fun (c : Real) (hc : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c) (C i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec81416_4772_1_8 (ec81416_4772_1_514 c C) i) (m : Nat) (a : ec81416_4772_1_21 i (ec81416_4772_1_19 m)) ↦ @Classical.byContradiction (ec81416_4772_1_21 (ec81416_4772_1_615 c C m) (ec81416_4772_1_582 c i m)) (ec81416_4772_1_908 c hc C i genericMarker m a)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
private lemma initial_estimate {c : ℝ} (hc : 0 < c) (C : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ m : ℕ, b ≤ m →
      ((m : ℝ) + extra m) * c + C ≤ (m : ℝ) * b ^ 2 * c := by
  exact (@OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.enter Real ec81416_4772_1_8 (fun (b : Real) ↦ ∀ (m : Nat), ec81416_4772_1_21 b (ec81416_4772_1_19 m) → ec81416_4772_1_21 (ec81416_4772_1_69 (ec81416_4772_1_68 (ec81416_4772_1_69 (ec81416_4772_1_19 m) (ec81416_4772_1_19 (ec81416_4772_1_104 (Real.sqrt (Real.log (ec81416_4772_1_19 m)))))) c) C) (ec81416_4772_1_68 (ec81416_4772_1_68 (ec81416_4772_1_19 m) (ec81416_4772_1_156 b ec81416_4772_1_34)) c)) (ec81416_4772_1_514 c C) (ec81416_4772_1_909 c hc C))

private theorem ec81416_4995_1_200 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec81416_4995_1_105), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_105 s ec81416_4995_1_105 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec81416_4995_1_105

private theorem ec81416_4995_1_204 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec81416_4995_1_105) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_105 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_105 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec81416_4995_1_105 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_105 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec81416_4995_1_105

private theorem ec81416_4995_1_205 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec81416_4995_1_105) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_105 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_105 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_105 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec81416_4995_1_105

private theorem ec81416_4995_1_214 :
    ∀ (y : Real), And (@LE.le Real Real.instLE ec81416_4995_1_177 (@Max.max Real Real.instMax ec81416_4995_1_177 y)) (And (@LE.le Real Real.instLE y (@Max.max Real Real.instMax ec81416_4995_1_177 y)) (And (@LE.le Real Real.instLE ec81416_4995_1_177 y → @Eq Real (@Max.max Real Real.instMax ec81416_4995_1_177 y) y) (@LE.le Real Real.instLE y ec81416_4995_1_177 → @Eq Real (@Max.max Real Real.instMax ec81416_4995_1_177 y) ec81416_4995_1_177))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.max_rules ec81416_4995_1_177

private theorem ec81416_4995_1_216 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec81416_4995_1_105) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_105 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_105 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec81416_4995_1_105

private theorem ec81416_4995_1_221 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec81416_4995_1_105) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_105 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_105 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_105 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec81416_4995_1_105

private theorem ec81416_4995_1_308 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec81416_4995_1_208) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_4995_1_208 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec81416_4995_1_208 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_208 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 108) ec81416_4995_1_208

private theorem ec81416_4995_1_350 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec81416_4995_1_208) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_4995_1_208 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_4995_1_208 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 108) ec81416_4995_1_208

private theorem ec81416_4995_1_366 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec81416_4995_1_208), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_4995_1_208 s ec81416_4995_1_208 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 108) ec81416_4995_1_208

private theorem ec81416_4995_1_379 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec81416_4995_1_208) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec81416_4995_1_208 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec81416_4995_1_208 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 108) ec81416_4995_1_208 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec81416_4995_1_208 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 108) ec81416_4995_1_208

private theorem ec81416_4995_1_381 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec81416_4995_1_208) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_4995_1_208 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec81416_4995_1_208 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_208 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 108) ec81416_4995_1_208

private theorem ec81416_4995_1_969 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec81416_4995_1_741) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) ec81416_4995_1_153)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec81416_4995_1_741 ec81416_4995_1_153 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))

private theorem ec81416_4995_1_1063 :
    ∀ (y : Real) (s : Bool) (n d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale ec81416_4995_1_1049 (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) s n d → OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec81416_4995_1_1049 y) y s n d :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec81416_4995_1_1049

private theorem ec81416_4995_1_1076 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) ec81416_4995_1_153 ec81416_4995_1_741) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@bne Bool (@instBEqOfDecidableEq Bool instDecidableEqBool) Bool.false Bool.false) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (nat_lit 1) (nat_lit 1)) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (nat_lit 1) (nat_lit 2)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.div ec81416_4995_1_153 ec81416_4995_1_741 Bool.false (nat_lit 1) (nat_lit 1) Bool.false (nat_lit 2) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))

private theorem ec81416_4995_1_1165 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_4995_1_208 ec81416_4995_1_967 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_4995_1_208 ec81416_4995_1_967 d t :=
  ec81416_4995_1_350 ec81416_4995_1_967

private theorem ec81416_4995_1_1167 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_4995_1_208 ec81416_4995_1_967 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec81416_4995_1_208 ec81416_4995_1_967) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_208 d) :=
  ec81416_4995_1_308 ec81416_4995_1_967

private theorem ec81416_4995_1_1168 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_4995_1_208 ec81416_4995_1_967 ec81416_4995_1_208 ec81416_4995_1_967 :=
  ec81416_4995_1_366 ec81416_4995_1_967

private theorem ec81416_4995_1_1169 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_4995_1_208 ec81416_4995_1_967 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec81416_4995_1_208 ec81416_4995_1_967) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_208 d) :=
  ec81416_4995_1_381 ec81416_4995_1_967

private theorem ec81416_4995_1_1180 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec81416_4995_1_1166 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec81416_4995_1_1166 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec81416_4995_1_1166

private theorem ec81416_4995_1_1217 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec81416_4995_1_147 ec81416_4995_1_1127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec81416_4995_1_147 ec81416_4995_1_1127) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_147 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec81416_4995_1_147 ec81416_4995_1_1127

private theorem ec81416_4995_1_1226 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec81416_4995_1_147 ec81416_4995_1_1127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec81416_4995_1_147 ec81416_4995_1_1127) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_147 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec81416_4995_1_147 ec81416_4995_1_1127

private theorem ec81416_4995_1_1227 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec81416_4995_1_147 ec81416_4995_1_1127 ec81416_4995_1_147 ec81416_4995_1_1127 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec81416_4995_1_147 ec81416_4995_1_1127

private theorem ec81416_4995_1_1237 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec81416_4995_1_1221 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec81416_4995_1_1221 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec81416_4995_1_1221

private theorem ec81416_4995_1_1239 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec81416_4995_1_1221 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec81416_4995_1_1221 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec81416_4995_1_1221

private theorem ec81416_4995_1_1254 :
    ∀ (D : Nat) (c x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec81416_4995_1_1250 D c) → @LE.le Real Real.instLE y (ec81416_4995_1_1250 D c) :=
  fun (D : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight (ec81416_4995_1_1250 D c)

private theorem ec81416_4995_1_1257 :
    ∀ (D : Nat) (c : Real), @LE.le Real Real.instLE (ec81416_4995_1_1250 D c) (ec81416_4995_1_1250 D c) :=
  fun (D : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex (ec81416_4995_1_1250 D c)

private theorem ec81416_4995_1_1261 :
    ∀ (D : Nat) (c x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec81416_4995_1_1250 D c) → @LE.le Real Real.instLE x (ec81416_4995_1_1250 D c) :=
  fun (D : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft (ec81416_4995_1_1250 D c)

private theorem ec81416_4995_1_1269 :
    ∀ (D : Nat) (c x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) (ec81416_4995_1_1250 D c) → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) (ec81416_4995_1_1250 D c)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) (ec81416_4995_1_1250 D c)) :=
  fun (D : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs (ec81416_4995_1_1250 D c) (nat_lit 1048576)

private theorem ec81416_4995_1_1277 :
    ∀ (D : Nat) (c : Real) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec81416_4995_1_1250 D c) n x → @LT.lt Real Real.instLT (ec81416_4995_1_1250 D c) x :=
  fun (D : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false (ec81416_4995_1_1250 D c)

private theorem ec81416_4995_1_1281 :
    ∀ (D : Nat) (c : Real) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec81416_4995_1_1250 D c) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec81416_4995_1_1250 D c) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (D : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.false (ec81416_4995_1_1250 D c)

private theorem ec81416_4995_1_1292 :
    ∀ (D : Nat) (c c_1 : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_1250 D c) → @LT.lt Real Real.instLT (ec81416_4995_1_1250 D c) c_1 → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c_1 :=
  fun (D : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_1250 D c)

private theorem ec81416_4995_1_1415 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_4995_1_208 ec81416_4995_1_1298 ec81416_4995_1_208 ec81416_4995_1_1298 :=
  ec81416_4995_1_366 ec81416_4995_1_1298

private theorem ec81416_4995_1_1418 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_4995_1_208 ec81416_4995_1_1298 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_4995_1_208 ec81416_4995_1_1298 d t :=
  ec81416_4995_1_350 ec81416_4995_1_1298

private theorem ec81416_4995_1_1420 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_4995_1_208 ec81416_4995_1_1298 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec81416_4995_1_208 ec81416_4995_1_1298) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_208 d) :=
  ec81416_4995_1_381 ec81416_4995_1_1298

private theorem ec81416_4995_1_1421 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_4995_1_208 ec81416_4995_1_1298 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec81416_4995_1_208 ec81416_4995_1_1298) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_208 d) :=
  ec81416_4995_1_308 ec81416_4995_1_1298

private theorem ec81416_4995_1_1432 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec81416_4995_1_1419 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec81416_4995_1_1419 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec81416_4995_1_1419

private theorem ec81416_4995_1_1433 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec81416_4995_1_1419 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec81416_4995_1_1419 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec81416_4995_1_1419

private theorem ec81416_4995_1_1531 :
    ∀ (D : Nat) (c : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec81416_4995_1_130 (ec81416_4995_1_1472 D c) ec81416_4995_1_130 (ec81416_4995_1_1472 D c) :=
  fun (D : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4194308) ec81416_4995_1_130 (ec81416_4995_1_1472 D c)

private theorem ec81416_4995_1_1536 :
    ∀ (D : Nat) (c : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec81416_4995_1_130 (ec81416_4995_1_1472 D c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec81416_4995_1_130 (ec81416_4995_1_1472 D c)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_130 d) :=
  fun (D : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4194308) ec81416_4995_1_130 (ec81416_4995_1_1472 D c)

private theorem ec81416_4995_1_1537 :
    ∀ (D : Nat) (c : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec81416_4995_1_130 (ec81416_4995_1_1472 D c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec81416_4995_1_130 (ec81416_4995_1_1472 D c)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_130 d) :=
  fun (D : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4194308) ec81416_4995_1_130 (ec81416_4995_1_1472 D c)

private theorem ec81416_4995_1_1749 :
    ∀ (D : Nat) (c : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_207 d) :=
  fun (D : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c)

private theorem ec81416_4995_1_1750 :
    ∀ (D : Nat) (c : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c) d t :=
  fun (D : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c)

private theorem ec81416_4995_1_1751 :
    ∀ (D : Nat) (c : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_207 d) :=
  fun (D : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c)

private theorem ec81416_4995_1_1753 :
    ∀ (D : Nat) (c : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c) ec81416_4995_1_207 (ec81416_4995_1_1702 D c) :=
  fun (D : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c)

private theorem ec81416_4995_1_1756 :
    ∀ (D : Nat) (c x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_1754 D c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_1754 D c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (D : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_1754 D c)

private theorem ec81416_4995_1_1757 :
    ∀ (D : Nat) (c x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_1754 D c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_1754 D c) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_1754 D c) (Nat.add k l) Bool.false :=
  fun (D : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_4995_1_1754 D c)

private theorem ec81416_4995_1_1813 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_4995_1_208 ec81416_4995_1_967 ec81416_4995_1_129 ec81416_4995_1_756 :=
  ec81416_4995_1_1165 ec81416_4995_1_129 ec81416_4995_1_93 ec81416_4995_1_756 ec81416_4995_1_1168

private theorem ec81416_4995_1_1872 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec81416_4995_1_147 ec81416_4995_1_1127 ec81416_4995_1_88 ec81416_4995_1_489 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec81416_4995_1_147 ec81416_4995_1_1127 ec81416_4995_1_88 ec81416_4995_1_763 ec81416_4995_1_489 ec81416_4995_1_1227

private theorem ec81416_4995_1_1920 :
    ∀ (D : Nat) (c : Real), @LE.le Real Real.instLE ec81416_4995_1_963 (ec81416_4995_1_1250 D c) :=
  fun (D : Nat) (c : Real) ↦ ec81416_4995_1_1261 D c ec81416_4995_1_963 (ec81416_4995_1_617 D c) (ec81416_4995_1_1257 D c)

private theorem ec81416_4995_1_1979 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_4995_1_208 ec81416_4995_1_1298 ec81416_4995_1_129 ec81416_4995_1_1125 :=
  ec81416_4995_1_1418 ec81416_4995_1_129 ec81416_4995_1_93 ec81416_4995_1_1125 ec81416_4995_1_1415

private theorem ec81416_4995_1_1996 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_4995_1_208 ec81416_4995_1_967 ec81416_4995_1_68 ec81416_4995_1_418 :=
  ec81416_4995_1_1165 ec81416_4995_1_68 ec81416_4995_1_90 ec81416_4995_1_418 ec81416_4995_1_1813

private theorem ec81416_4995_1_2037 :
    ∀ (D : Nat) (c : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec81416_4995_1_130 (ec81416_4995_1_1472 D c) ec81416_4995_1_56 ec81416_4995_1_429 :=
  fun (D : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4194308) ec81416_4995_1_130 (ec81416_4995_1_1472 D c) ec81416_4995_1_56 (ec81416_4995_1_1250 D c) ec81416_4995_1_429 (ec81416_4995_1_1531 D c)

private theorem ec81416_4995_1_2094 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_4995_1_208 ec81416_4995_1_1298 ec81416_4995_1_68 ec81416_4995_1_418 :=
  ec81416_4995_1_1418 ec81416_4995_1_68 ec81416_4995_1_763 ec81416_4995_1_418 ec81416_4995_1_1979

private theorem ec81416_4995_1_2106 :
    ∀ (D : Nat) (c : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c) ec81416_4995_1_97 ec81416_4995_1_1073 :=
  fun (D : Nat) (c : Real) ↦ ec81416_4995_1_1750 D c ec81416_4995_1_97 (ec81416_4995_1_1250 D c) ec81416_4995_1_1073 (ec81416_4995_1_1753 D c)

private theorem ec81416_4995_1_2108 :
    ∀ (D : Nat) (c : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec81416_4995_1_741) (ec81416_4995_1_1250 D c) :=
  fun (D : Nat) (c : Real) ↦ (ec81416_4995_1_1269 D c ec81416_4995_1_741 (ec81416_4995_1_1254 D c ec81416_4995_1_263 ec81416_4995_1_779 (ec81416_4995_1_1920 D c))).1

private theorem ec81416_4995_1_2149 :
    ∀ (D : Nat) (c : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c) ec81416_4995_1_48 ec81416_4995_1_493 :=
  fun (D : Nat) (c : Real) ↦ ec81416_4995_1_1750 D c ec81416_4995_1_48 ec81416_4995_1_741 ec81416_4995_1_493 (ec81416_4995_1_2106 D c)

private theorem ec81416_4995_1_2203 :
    @LT.lt Real Real.instLT ec81416_4995_1_819 ec81416_4995_1_288 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec81416_4995_1_147 ec81416_4995_1_1127 (Nat.add ec81416_4995_1_440 ec81416_4995_1_307) ec81416_4995_1_819 ec81416_4995_1_288 (Nat.mul (nat_lit 10) ec81416_4995_1_363) (Nat.mul (nat_lit 7) ec81416_4995_1_233) (ec81416_4995_1_1237 ec81416_4995_1_763 ec81416_4995_1_363 (nat_lit 10) (ec81416_4995_1_1226 ec81416_4995_1_88 ec81416_4995_1_763 ec81416_4995_1_489 ec81416_4995_1_1227)) (ec81416_4995_1_1239 ec81416_4995_1_153 ec81416_4995_1_233 (nat_lit 7) (ec81416_4995_1_1217 (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec81416_4995_1_1872)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec81416_4995_1_1221 ec81416_4995_1_805 ec81416_4995_1_272 ec81416_4995_1_440 ec81416_4995_1_307 (ec81416_4995_1_1239 ec81416_4995_1_763 ec81416_4995_1_377 (nat_lit 100) (ec81416_4995_1_1217 ec81416_4995_1_88 ec81416_4995_1_763 ec81416_4995_1_489 ec81416_4995_1_1227)) (ec81416_4995_1_1237 ec81416_4995_1_153 ec81416_4995_1_182 (nat_lit 70) (ec81416_4995_1_1226 (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec81416_4995_1_1872)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)

private theorem ec81416_4995_1_2214 :
    ∀ (D : Nat) (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_1250 D c) :=
  fun (D : Nat) (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_1250 D c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4194308) ec81416_4995_1_130 (ec81416_4995_1_1472 D c) (Nat.add ec81416_4995_1_526 ec81416_4995_1_737) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_1250 D c) (nat_lit 0) (ec81416_4995_1_161 ec81416_4995_1_56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec81416_4995_1_1535 D c)) (ec81416_4995_1_1536 D c ec81416_4995_1_56 (ec81416_4995_1_1250 D c) ec81416_4995_1_429 (ec81416_4995_1_1531 D c)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_1535 D c) ec81416_4995_1_526 ec81416_4995_1_737 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_1535 D c) ec81416_4995_1_346 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_1535 D c) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_4995_1_153 (nat_lit 0) ec81416_4995_1_201 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_4995_1_1535 D c)) (ec81416_4995_1_1537 D c (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec81416_4995_1_2037 D c)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_4995_1_1535 D c) ec81416_4995_1_292 (ec81416_4995_1_1250 D c) ec81416_4995_1_348 ec81416_4995_1_324 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_1535 D c) ec81416_4995_1_153 ec81416_4995_1_223 (nat_lit 1048576) (ec81416_4995_1_1536 D c (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec81416_4995_1_2037 D c))) (ec81416_4995_1_1537 D c ec81416_4995_1_56 (ec81416_4995_1_1250 D c) ec81416_4995_1_429 (ec81416_4995_1_1531 D c)) (ec81416_4995_1_1269 D c ec81416_4995_1_153 (ec81416_4995_1_1261 D c ec81416_4995_1_263 ec81416_4995_1_779 (ec81416_4995_1_1920 D c))).1)))

private theorem ec81416_4995_1_2215 :
    @LT.lt Real Real.instLT ec81416_4995_1_301 ec81416_4995_1_170 :=
  ec81416_4995_1_379 ec81416_4995_1_967 (Nat.add ec81416_4995_1_904 ec81416_4995_1_916) ec81416_4995_1_301 ec81416_4995_1_170 ec81416_4995_1_480 ec81416_4995_1_569 (ec81416_4995_1_1180 ec81416_4995_1_153 ec81416_4995_1_311 (nat_lit 7) (ec81416_4995_1_1167 (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108)) ec81416_4995_1_1996)) (ec81416_4995_1_1180 ec81416_4995_1_90 ec81416_4995_1_506 (nat_lit 10) (ec81416_4995_1_1167 ec81416_4995_1_68 ec81416_4995_1_90 ec81416_4995_1_418 ec81416_4995_1_1813)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec81416_4995_1_1166 ec81416_4995_1_904 ec81416_4995_1_916 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec81416_4995_1_1166 ec81416_4995_1_164 ec81416_4995_1_288 ec81416_4995_1_655 ec81416_4995_1_500 (ec81416_4995_1_1180 ec81416_4995_1_93 ec81416_4995_1_582 (nat_lit 10) (ec81416_4995_1_1167 ec81416_4995_1_129 ec81416_4995_1_93 ec81416_4995_1_756 ec81416_4995_1_1168)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec81416_4995_1_1166 ec81416_4995_1_153 ec81416_4995_1_387 (nat_lit 7) (ec81416_4995_1_1169 (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108)) ec81416_4995_1_1996)) (ec81416_4995_1_379 ec81416_4995_1_1298 (Nat.add ec81416_4995_1_867 ec81416_4995_1_920) ec81416_4995_1_164 ec81416_4995_1_288 (Nat.mul (nat_lit 10) ec81416_4995_1_589) ec81416_4995_1_480 (ec81416_4995_1_1432 ec81416_4995_1_93 ec81416_4995_1_589 (nat_lit 10) (ec81416_4995_1_1420 ec81416_4995_1_129 ec81416_4995_1_93 ec81416_4995_1_1125 ec81416_4995_1_1415)) (ec81416_4995_1_1433 ec81416_4995_1_153 ec81416_4995_1_311 (nat_lit 7) (ec81416_4995_1_1421 (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108)) ec81416_4995_1_2094)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec81416_4995_1_1419 ec81416_4995_1_867 ec81416_4995_1_920 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec81416_4995_1_1419 ec81416_4995_1_819 ec81416_4995_1_288 ec81416_4995_1_569 ec81416_4995_1_500 (ec81416_4995_1_1433 ec81416_4995_1_763 ec81416_4995_1_506 (nat_lit 10) (ec81416_4995_1_1421 ec81416_4995_1_68 ec81416_4995_1_763 ec81416_4995_1_418 ec81416_4995_1_1979)) (ec81416_4995_1_1432 ec81416_4995_1_153 ec81416_4995_1_387 (nat_lit 7) (ec81416_4995_1_1420 (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108)) ec81416_4995_1_2094)) ec81416_4995_1_2203) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec81416_4995_1_1419 ec81416_4995_1_838 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq ec81416_4995_1_1419 ec81416_4995_1_93 ec81416_4995_1_763 ec81416_4995_1_582 ec81416_4995_1_442 (ec81416_4995_1_1421 ec81416_4995_1_129 ec81416_4995_1_93 ec81416_4995_1_1125 ec81416_4995_1_1415) (ec81416_4995_1_1420 ec81416_4995_1_68 ec81416_4995_1_763 ec81416_4995_1_418 ec81416_4995_1_1979) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec81416_4995_1_1166 ec81416_4995_1_855 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec81416_4995_1_1166 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec81416_4995_1_93) ec81416_4995_1_90 ec81416_4995_1_589 ec81416_4995_1_442 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM ec81416_4995_1_1166 ec81416_4995_1_93 ec81416_4995_1_589 (ec81416_4995_1_1169 ec81416_4995_1_129 ec81416_4995_1_93 ec81416_4995_1_756 ec81416_4995_1_1168)) (ec81416_4995_1_1169 ec81416_4995_1_68 ec81416_4995_1_90 ec81416_4995_1_418 ec81416_4995_1_1813) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv Bool.false (nat_lit 2)))))

private theorem ec81416_4995_1_2216 :
    ∀ (D : Nat) (c : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_207 d) :=
  fun (D : Nat) (c : Real) ↦ ec81416_4995_1_1749 D c

private theorem ec81416_4995_1_2217 :
    ∀ (D : Nat) (c : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c) ec81416_4995_1_207 (ec81416_4995_1_1702 D c) :=
  fun (D : Nat) (c : Real) ↦ ec81416_4995_1_1753 D c

private theorem ec81416_4995_1_2219 :
    ∀ (D : Nat) (c : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec81416_4995_1_741) (ec81416_4995_1_1250 D c) :=
  fun (D : Nat) (c : Real) ↦ ec81416_4995_1_2108 D c

private theorem ec81416_4995_1_2220 :
    ∀ (D : Nat) (c : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_207 d) :=
  fun (D : Nat) (c : Real) ↦ ec81416_4995_1_1751 D c

private theorem ec81416_4995_1_2224 :
    ∀ (D : Nat) (c : Real) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec81416_4995_1_1250 D c) n x → @LT.lt Real Real.instLT (ec81416_4995_1_1250 D c) x :=
  fun (D : Nat) (c : Real) ↦ ec81416_4995_1_1277 D c

private theorem ec81416_4995_1_2225 :
    ∀ (D : Nat) (c x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_1754 D c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_1754 D c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (D : Nat) (c : Real) ↦ ec81416_4995_1_1756 D c

private theorem ec81416_4995_1_2226 :
    ∀ (D : Nat) (c : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c) ec81416_4995_1_97 ec81416_4995_1_1073 :=
  fun (D : Nat) (c : Real) ↦ ec81416_4995_1_2106 D c

private theorem ec81416_4995_1_2227 :
    ∀ (D : Nat) (c c_1 : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_1250 D c) → @LT.lt Real Real.instLT (ec81416_4995_1_1250 D c) c_1 → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c_1 :=
  fun (D : Nat) (c : Real) ↦ ec81416_4995_1_1292 D c

private theorem ec81416_4995_1_2231 :
    ∀ (D : Nat) (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_1250 D c) :=
  fun (D : Nat) (c : Real) ↦ ec81416_4995_1_2214 D c

private theorem ec81416_4995_1_2232 :
    ∀ (D : Nat) (c : Real) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec81416_4995_1_1250 D c) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec81416_4995_1_1250 D c) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (D : Nat) (c : Real) ↦ ec81416_4995_1_1281 D c

private theorem ec81416_4995_1_2233 :
    ∀ (D : Nat) (c : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c) ec81416_4995_1_48 ec81416_4995_1_493 :=
  fun (D : Nat) (c : Real) ↦ ec81416_4995_1_2149 D c

private theorem ec81416_4995_1_2234 :
    ∀ (D : Nat) (c x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_1754 D c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_1754 D c) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_1754 D c) (Nat.add k l) Bool.false :=
  fun (D : Nat) (c : Real) ↦ ec81416_4995_1_1757 D c

private theorem ec81416_4995_1_2239 :
    ∀ (i : Nat), And (@LE.le Real Real.instLE ec81416_4995_1_177 (@Max.max Real Real.instMax ec81416_4995_1_177 (ec81416_4995_1_2229 i))) (And (@LE.le Real Real.instLE (ec81416_4995_1_2229 i) (@Max.max Real Real.instMax ec81416_4995_1_177 (ec81416_4995_1_2229 i))) (And (@LE.le Real Real.instLE ec81416_4995_1_177 (ec81416_4995_1_2229 i) → @Eq Real (@Max.max Real Real.instMax ec81416_4995_1_177 (ec81416_4995_1_2229 i)) (ec81416_4995_1_2229 i)) (@LE.le Real Real.instLE (ec81416_4995_1_2229 i) ec81416_4995_1_177 → @Eq Real (@Max.max Real Real.instMax ec81416_4995_1_177 (ec81416_4995_1_2229 i)) ec81416_4995_1_177))) :=
  fun (i : Nat) ↦ ec81416_4995_1_214 (ec81416_4995_1_2229 i)

private theorem ec81416_4995_1_2243 :
    ∀ (i : Nat), @Eq Real (Real.sqrt (ec81416_4995_1_2229 i)) (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (@Max.max Real Real.instMax (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2229 i)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sqrt_rule (ec81416_4995_1_2229 i)

private theorem ec81416_4995_1_2247 :
    ∀ (i : Nat), And (@LE.le Real Real.instLE (ec81416_4995_1_2229 i) (@Max.max Real Real.instMax ec81416_4995_1_177 (ec81416_4995_1_2229 i))) (And (@LE.le Real Real.instLE ec81416_4995_1_177 (ec81416_4995_1_2229 i) → @Eq Real (@Max.max Real Real.instMax ec81416_4995_1_177 (ec81416_4995_1_2229 i)) (ec81416_4995_1_2229 i)) (@LE.le Real Real.instLE (ec81416_4995_1_2229 i) ec81416_4995_1_177 → @Eq Real (@Max.max Real Real.instMax ec81416_4995_1_177 (ec81416_4995_1_2229 i)) ec81416_4995_1_177)) :=
  fun (i : Nat) ↦ (ec81416_4995_1_2239 i).2

private theorem ec81416_4995_1_2248 :
    ∀ (i : Nat), @LE.le Real Real.instLE ec81416_4995_1_177 (@Max.max Real Real.instMax ec81416_4995_1_177 (ec81416_4995_1_2229 i)) :=
  fun (i : Nat) ↦ (ec81416_4995_1_2239 i).1

private theorem ec81416_4995_1_2254 :
    ∀ (i : Nat), And (@LE.le Real Real.instLE ec81416_4995_1_177 (@Max.max Real Real.instMax ec81416_4995_1_177 (ec81416_4995_1_2242 i))) (And (@LE.le Real Real.instLE (ec81416_4995_1_2242 i) (@Max.max Real Real.instMax ec81416_4995_1_177 (ec81416_4995_1_2242 i))) (And (@LE.le Real Real.instLE ec81416_4995_1_177 (ec81416_4995_1_2242 i) → @Eq Real (@Max.max Real Real.instMax ec81416_4995_1_177 (ec81416_4995_1_2242 i)) (ec81416_4995_1_2242 i)) (@LE.le Real Real.instLE (ec81416_4995_1_2242 i) ec81416_4995_1_177 → @Eq Real (@Max.max Real Real.instMax ec81416_4995_1_177 (ec81416_4995_1_2242 i)) ec81416_4995_1_177))) :=
  fun (i : Nat) ↦ ec81416_4995_1_214 (ec81416_4995_1_2242 i)

private theorem ec81416_4995_1_2262 :
    ∀ (i : Nat), @LE.le Real Real.instLE (ec81416_4995_1_2229 i) (@Max.max Real Real.instMax ec81416_4995_1_177 (ec81416_4995_1_2229 i)) :=
  fun (i : Nat) ↦ (ec81416_4995_1_2247 i).1

private theorem ec81416_4995_1_2283 :
    ∀ (i : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2237 i) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2237 i) ec81416_4995_1_1049)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2237 i) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2237 i) ec81416_4995_1_1049)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2237 i) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2237 i) ec81416_4995_1_1049)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec81416_4995_1_1049 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2237 i)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec81416_4995_1_1049 → @LE.le Real Real.instLE ec81416_4995_1_1049 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2237 i) ec81416_4995_1_1049) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2237 i) → @LE.le Real Real.instLE (ec81416_4995_1_2237 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT ec81416_4995_1_1049 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2237 i) ec81416_4995_1_1049) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2237 i) → @LE.le Real Real.instLE (ec81416_4995_1_2237 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec81416_4995_1_1049 → @Eq Real (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2237 i) ec81416_4995_1_1049) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))))) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.rpow_rules Bool.false (ec81416_4995_1_2237 i) ec81416_4995_1_1049

private theorem ec81416_4995_1_2284 :
    ∀ (i : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2237 i) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2237 i) ec81416_4995_1_1049)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2237 i) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2237 i) ec81416_4995_1_1049)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec81416_4995_1_1049 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2237 i)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec81416_4995_1_1049 → @LE.le Real Real.instLE ec81416_4995_1_1049 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2237 i) ec81416_4995_1_1049) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2237 i) → @LE.le Real Real.instLE (ec81416_4995_1_2237 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT ec81416_4995_1_1049 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2237 i) ec81416_4995_1_1049) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_4995_1_2237 i) → @LE.le Real Real.instLE (ec81416_4995_1_2237 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec81416_4995_1_1049 → @Eq Real (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2237 i) ec81416_4995_1_1049) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (i : Nat) ↦ (ec81416_4995_1_2283 i).2

private theorem ec81416_4995_1_2293 :
    ∀ (i : Nat) (c : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2272 i) → @LE.le Real Real.instLE (ec81416_4995_1_2272 i) c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2272 i)

private theorem ec81416_4995_1_2344 :
    ∀ (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec81416_4995_1_1049 (ec81416_4995_1_2265 i)) (ec81416_4995_1_2265 i) Bool.false (nat_lit 1) (nat_lit 2) :=
  fun (i : Nat) ↦ ec81416_4995_1_1063 (ec81416_4995_1_2265 i) Bool.false (nat_lit 1) (nat_lit 2) ec81416_4995_1_1076

private theorem ec81416_4995_1_2372 :
    ∀ (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec81416_4995_1_1049 (ec81416_4995_1_2281 i)) (ec81416_4995_1_2281 i) Bool.false (nat_lit 1) (nat_lit 2) :=
  fun (i : Nat) ↦ ec81416_4995_1_1063 (ec81416_4995_1_2281 i) Bool.false (nat_lit 1) (nat_lit 2) ec81416_4995_1_1076

private theorem ec81416_4995_1_2393 :
    ∀ (i : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4995_1_2237 i) ec81416_4995_1_1049)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec81416_4995_1_1049 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2237 i))) :=
  fun (i : Nat) ↦ (ec81416_4995_1_2284 i).2.1 (ec81416_4995_1_2248 i)

private theorem ec81416_4995_1_2407 :
    ∀ (i : Nat), @LE.le Real Real.instLE (ec81416_4995_1_2273 i) (ec81416_4995_1_2242 i) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec81416_4995_1_2242 i) (ec81416_4995_1_2273 i) (ec81416_4995_1_2243 i)

private theorem ec81416_4995_1_2456 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_105 (ec81416_4995_1_2448 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_105 (ec81416_4995_1_2448 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_105 d) :=
  fun (i : Nat) ↦ ec81416_4995_1_221 (ec81416_4995_1_2448 i)

private theorem ec81416_4995_1_2459 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_105 (ec81416_4995_1_2448 i) ec81416_4995_1_105 (ec81416_4995_1_2448 i) :=
  fun (i : Nat) ↦ ec81416_4995_1_200 (ec81416_4995_1_2448 i)

private theorem ec81416_4995_1_2464 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_105 (ec81416_4995_1_2448 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_4995_1_105 (ec81416_4995_1_2448 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_105 d) :=
  fun (i : Nat) ↦ ec81416_4995_1_205 (ec81416_4995_1_2448 i)

private theorem ec81416_4995_1_2589 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec81416_4995_1_1250 D c) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_64 i)) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_2232 D c (nat_lit 2) (ec81416_4995_1_64 i) (@id (ec81416_4995_1_1300 D c (ec81416_4995_1_64 i)) (@OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.here Nat ec81416_4995_1_62 (ec81416_4995_1_1381 D c) (ec81416_4995_1_1441 D c) i genericMarker.1.2.1.1.1.1))

private theorem ec81416_4995_1_2618 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83886132) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886132) ec81416_4995_1_198 (ec81416_4995_1_2579 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886132) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83886132) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83886132) ec81416_4995_1_198 (ec81416_4995_1_2579 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_198 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 83886132) ec81416_4995_1_198 (ec81416_4995_1_2579 i)

private theorem ec81416_4995_1_2622 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886132) ec81416_4995_1_198 (ec81416_4995_1_2579 i) ec81416_4995_1_198 (ec81416_4995_1_2579 i) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 83886132) ec81416_4995_1_198 (ec81416_4995_1_2579 i)

private theorem ec81416_4995_1_2625 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83886132) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886132) ec81416_4995_1_198 (ec81416_4995_1_2579 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886132) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83886132) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886132) ec81416_4995_1_198 (ec81416_4995_1_2579 i) d t :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 83886132) ec81416_4995_1_198 (ec81416_4995_1_2579 i)

private theorem ec81416_4995_1_2629 :
    ∀ (i : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 1) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec81416_4995_1_2279 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec81416_4995_1_2265 i))) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec81416_4995_1_2279 i) (ec81416_4995_1_2265 i) Bool.false (nat_lit 1) (nat_lit 1) (ec81416_4995_1_2344 i)

private theorem ec81416_4995_1_2631 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83886132) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886132) ec81416_4995_1_198 (ec81416_4995_1_2579 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886132) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83886132) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83886132) ec81416_4995_1_198 (ec81416_4995_1_2579 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_198 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 83886132) ec81416_4995_1_198 (ec81416_4995_1_2579 i)

private theorem ec81416_4995_1_2635 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2621 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2621 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_2621 i)

private theorem ec81416_4995_1_2639 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2621 i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2621 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_2621 i)

private theorem ec81416_4995_1_2646 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83886200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886200) ec81416_4995_1_325 (ec81416_4995_1_2620 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83886200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83886200) ec81416_4995_1_325 (ec81416_4995_1_2620 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_325 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 83886200) ec81416_4995_1_325 (ec81416_4995_1_2620 i)

private theorem ec81416_4995_1_2652 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83886200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886200) ec81416_4995_1_325 (ec81416_4995_1_2620 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83886200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83886200) ec81416_4995_1_325 (ec81416_4995_1_2620 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_325 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 83886200) ec81416_4995_1_325 (ec81416_4995_1_2620 i)

private theorem ec81416_4995_1_2653 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83886200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886200) ec81416_4995_1_325 (ec81416_4995_1_2620 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83886200) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886200) ec81416_4995_1_325 (ec81416_4995_1_2620 i) d t :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 83886200) ec81416_4995_1_325 (ec81416_4995_1_2620 i)

private theorem ec81416_4995_1_2657 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886200) ec81416_4995_1_325 (ec81416_4995_1_2620 i) ec81416_4995_1_325 (ec81416_4995_1_2620 i) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 83886200) ec81416_4995_1_325 (ec81416_4995_1_2620 i)

private theorem ec81416_4995_1_2662 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2656 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2656 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_2656 i)

private theorem ec81416_4995_1_2664 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2656 i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2656 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_2656 i)

private theorem ec81416_4995_1_2665 :
    ∀ (i k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2656 i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2656 i) (Nat.mul (Nat.succ n) k) s :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_2656 i)

private theorem ec81416_4995_1_2666 :
    ∀ (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2656 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2656 i) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2656 i) (Nat.add k l) Bool.true :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2656 i)

private theorem ec81416_4995_1_2667 :
    ∀ (i k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2656 i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2656 i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2656 i) (Nat.add k l) (Bool.or s t) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2656 i)

private theorem ec81416_4995_1_2672 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec81416_4995_1_1250 D c) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2245 i)) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_2232 D c (nat_lit 1) (ec81416_4995_1_2245 i) (ec81416_4995_1_2589 D c i genericMarker)

private theorem ec81416_4995_1_2673 :
    ∀ (i n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2656 i) ec81416_4995_1_153 ec81416_4995_1_445 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2656 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec81416_4995_1_153) (Nat.mul n ec81416_4995_1_445) :=
  fun (i : Nat) ↦ ec81416_4995_1_2664 i ec81416_4995_1_153 ec81416_4995_1_445

private theorem ec81416_4995_1_2700 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 838861720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 838861720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 838861720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_376 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i)

private theorem ec81416_4995_1_2701 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 838861720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 838861720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 838861720) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i) d t :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i)

private theorem ec81416_4995_1_2702 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i) ec81416_4995_1_376 (ec81416_4995_1_2676 i) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i)

private theorem ec81416_4995_1_2704 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 838861720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 838861720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 838861720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_376 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i)

private theorem ec81416_4995_1_2705 :
    ∀ (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2693 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2693 i) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2693 i) (Nat.add k l) Bool.true :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2693 i)

private theorem ec81416_4995_1_2706 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2693 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2693 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_4995_1_2693 i)

private theorem ec81416_4995_1_2707 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2693 i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2693 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_2693 i)

private theorem ec81416_4995_1_2708 :
    ∀ (i k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2693 i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2693 i) (Nat.mul (Nat.succ n) k) s :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_2693 i)

private theorem ec81416_4995_1_2709 :
    ∀ (i k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2693 i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2693 i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2693 i) (Nat.add k l) (Bool.or s t) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2693 i)

private theorem ec81416_4995_1_2716 :
    ∀ (i n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2693 i) ec81416_4995_1_153 ec81416_4995_1_572 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_4995_1_2693 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec81416_4995_1_153) (Nat.mul n ec81416_4995_1_572) :=
  fun (i : Nat) ↦ ec81416_4995_1_2707 i ec81416_4995_1_153 ec81416_4995_1_572

private theorem ec81416_4995_1_2727 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT (ec81416_4995_1_1250 D c) (ec81416_4995_1_2272 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_2224 D c (nat_lit 1) (ec81416_4995_1_2272 i) (ec81416_4995_1_2672 D c i genericMarker)

private theorem ec81416_4995_1_2728 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2245 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_2227 D c (ec81416_4995_1_2245 i) (ec81416_4995_1_2231 D c) (ec81416_4995_1_2224 D c (nat_lit 2) (ec81416_4995_1_2245 i) (ec81416_4995_1_2589 D c i genericMarker))

private theorem ec81416_4995_1_2729 :
    ∀ (i : Nat), @Eq Real (@Max.max Real Real.instMax ec81416_4995_1_177 (ec81416_4995_1_2242 i)) (ec81416_4995_1_2242 i) :=
  fun (i : Nat) ↦ (ec81416_4995_1_2254 i).2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2273 i) (ec81416_4995_1_2242 i) ((ec81416_4995_1_2283 i).1 (ec81416_4995_1_2248 i)) (ec81416_4995_1_2407 i))

private theorem ec81416_4995_1_2744 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2245 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2245 i) (ec81416_4995_1_2728 D c i genericMarker)

private theorem ec81416_4995_1_2749 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_4995_1_105 (ec81416_4995_1_2448 i) ec81416_4995_1_12 (ec81416_4995_1_2327 i) :=
  fun (i : Nat) ↦ ec81416_4995_1_216 (ec81416_4995_1_2448 i) ec81416_4995_1_12 (ec81416_4995_1_2265 i) (ec81416_4995_1_2327 i) (ec81416_4995_1_2459 i)

private theorem ec81416_4995_1_2755 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT (ec81416_4995_1_1250 D c) (ec81416_4995_1_2299 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_2224 D c (nat_lit 0) (ec81416_4995_1_2299 i) (ec81416_4995_1_2232 D c (nat_lit 0) (ec81416_4995_1_2272 i) (ec81416_4995_1_2672 D c i genericMarker))

private theorem ec81416_4995_1_2756 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2272 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_2227 D c (ec81416_4995_1_2272 i) (ec81416_4995_1_2231 D c) (ec81416_4995_1_2727 D c i genericMarker)

private theorem ec81416_4995_1_2789 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2237 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2245 i)) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec81416_4995_1_2237 i) (ec81416_4995_1_2245 i) ((ec81416_4995_1_2247 i).2.1 (ec81416_4995_1_2744 D c i genericMarker))

private theorem ec81416_4995_1_2821 :
    ∀ (i : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2256 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_4995_1_2273 i)) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec81416_4995_1_2256 i) (ec81416_4995_1_2273 i) (OAI.NumberTheory.Transcendence.Arith.Scl.eqComp (ec81416_4995_1_2256 i) (ec81416_4995_1_2242 i) (ec81416_4995_1_2273 i) (ec81416_4995_1_2729 i) (ec81416_4995_1_2243 i))

private theorem ec81416_4995_1_2822 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886132) ec81416_4995_1_198 (ec81416_4995_1_2579 i) ec81416_4995_1_133 (ec81416_4995_1_2386 i) :=
  fun (i : Nat) ↦ ec81416_4995_1_2625 i ec81416_4995_1_133 (ec81416_4995_1_2314 i) (ec81416_4995_1_2386 i) (ec81416_4995_1_2622 i)

private theorem ec81416_4995_1_2870 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886200) ec81416_4995_1_325 (ec81416_4995_1_2620 i) ec81416_4995_1_237 (ec81416_4995_1_2452 i) :=
  fun (i : Nat) ↦ ec81416_4995_1_2653 i ec81416_4995_1_237 (ec81416_4995_1_2295 i) (ec81416_4995_1_2452 i) (ec81416_4995_1_2657 i)

private theorem ec81416_4995_1_2933 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i) ec81416_4995_1_180 (ec81416_4995_1_2655 i) :=
  fun (i : Nat) ↦ ec81416_4995_1_2701 i ec81416_4995_1_180 ec81416_4995_1_90 (ec81416_4995_1_2655 i) (ec81416_4995_1_2702 i)

private theorem ec81416_4995_1_2954 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886132) ec81416_4995_1_198 (ec81416_4995_1_2579 i) ec81416_4995_1_58 ec81416_4995_1_457 :=
  fun (i : Nat) ↦ ec81416_4995_1_2625 i ec81416_4995_1_58 (ec81416_4995_1_2311 i) ec81416_4995_1_457 (ec81416_4995_1_2822 i)

private theorem ec81416_4995_1_2971 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2265 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ ec81416_4995_1_2293 i (ec81416_4995_1_2265 i) (ec81416_4995_1_2756 D c i genericMarker) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec81416_4995_1_2245 i) (ec81416_4995_1_2237 i) (ec81416_4995_1_2262 i) (ec81416_4995_1_2728 D c i genericMarker))

private theorem ec81416_4995_1_2974 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886200) ec81416_4995_1_325 (ec81416_4995_1_2620 i) ec81416_4995_1_99 (ec81416_4995_1_2388 i) :=
  fun (i : Nat) ↦ ec81416_4995_1_2653 i ec81416_4995_1_99 ec81416_4995_1_90 (ec81416_4995_1_2388 i) (ec81416_4995_1_2870 i)

private theorem ec81416_4995_1_3048 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886200) ec81416_4995_1_325 (ec81416_4995_1_2620 i) ec81416_4995_1_11 ec81416_4995_1_476 :=
  fun (i : Nat) ↦ ec81416_4995_1_2653 i ec81416_4995_1_11 (ec81416_4995_1_2311 i) ec81416_4995_1_476 (ec81416_4995_1_2974 i)

private theorem ec81416_4995_1_3049 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i) ec81416_4995_1_149 (ec81416_4995_1_2470 i) :=
  fun (i : Nat) ↦ ec81416_4995_1_2701 i ec81416_4995_1_149 (ec81416_4995_1_2314 i) (ec81416_4995_1_2470 i) (ec81416_4995_1_2933 i)

private theorem ec81416_4995_1_3091 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT ec81416_4995_1_256 (ec81416_4995_1_2299 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS ec81416_4995_1_256 (ec81416_4995_1_2230 D c) (ec81416_4995_1_2299 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12582916) ec81416_4995_1_207 (ec81416_4995_1_1702 D c) (Nat.add ec81416_4995_1_872 ec81416_4995_1_908) ec81416_4995_1_256 (ec81416_4995_1_2230 D c) (Nat.mul (nat_lit 2097152) ec81416_4995_1_305) (ec81416_4995_1_247 ec81416_4995_1_97) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_2222 D c) ec81416_4995_1_153 ec81416_4995_1_305 (nat_lit 2097152) (ec81416_4995_1_2216 D c (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) (ec81416_4995_1_2233 D c))) (ec81416_4995_1_2220 D c ec81416_4995_1_97 (ec81416_4995_1_2230 D c) ec81416_4995_1_1073 (ec81416_4995_1_2217 D c)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2222 D c) ec81416_4995_1_872 ec81416_4995_1_908 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_2222 D c) ec81416_4995_1_808 Bool.false (nat_lit 1048575) (ec81416_4995_1_2234 D c ec81416_4995_1_270 ec81416_4995_1_741 ec81416_4995_1_409 ec81416_4995_1_488 (ec81416_4995_1_2225 D c ec81416_4995_1_153 ec81416_4995_1_351 (nat_lit 2) (ec81416_4995_1_2220 D c (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) (ec81416_4995_1_2233 D c))) (ec81416_4995_1_2216 D c ec81416_4995_1_48 ec81416_4995_1_741 ec81416_4995_1_493 (ec81416_4995_1_2226 D c)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec81416_4995_1_741 ec81416_4995_1_270 ec81416_4995_1_969))) (ec81416_4995_1_2234 D c ec81416_4995_1_777 (ec81416_4995_1_2230 D c) ec81416_4995_1_543 ec81416_4995_1_534 (ec81416_4995_1_2225 D c ec81416_4995_1_741 ec81416_4995_1_414 (nat_lit 1048576) (ec81416_4995_1_2220 D c ec81416_4995_1_48 ec81416_4995_1_741 ec81416_4995_1_493 (ec81416_4995_1_2226 D c))) (ec81416_4995_1_2216 D c ec81416_4995_1_97 (ec81416_4995_1_2230 D c) ec81416_4995_1_1073 (ec81416_4995_1_2217 D c)) (ec81416_4995_1_2219 D c)))) (ec81416_4995_1_2755 D c i genericMarker)

private theorem ec81416_4995_1_3104 :
    ∀ (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83886200) ec81416_4995_1_325 (ec81416_4995_1_2620 i)) ec81416_4995_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_325 (nat_lit 1)) :=
  fun (i : Nat) ↦ ec81416_4995_1_2646 i (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83886200)) (ec81416_4995_1_3048 i)

private theorem ec81416_4995_1_3142 :
    ∀ (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i)) ec81416_4995_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_376 ec81416_4995_1_29) :=
  fun (i : Nat) ↦ ec81416_4995_1_2704 i ec81416_4995_1_29 ec81416_4995_1_153 (ec81416_4995_1_2400 i) (ec81416_4995_1_3049 i)

private theorem ec81416_4995_1_3143 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i) ec81416_4995_1_29 (ec81416_4995_1_2400 i) :=
  fun (i : Nat) ↦ ec81416_4995_1_2701 i ec81416_4995_1_29 ec81416_4995_1_153 (ec81416_4995_1_2400 i) (ec81416_4995_1_3049 i)

private theorem ec81416_4995_1_3199 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2281 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2297 i) (ec81416_4995_1_2281 i) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2279 i) (ec81416_4995_1_2297 i) (ec81416_4995_1_204 (ec81416_4995_1_2448 i) (Nat.add ec81416_4995_1_492 ec81416_4995_1_740) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2279 i) (nat_lit 0) ec81416_4995_1_229 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec81416_4995_1_2457 i)) (ec81416_4995_1_2456 i (nat_lit 1) (ec81416_4995_1_2279 i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec81416_4995_1_2749 i)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2457 i) ec81416_4995_1_492 ec81416_4995_1_740 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2457 i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_4995_1_2265 i) (nat_lit 0) ec81416_4995_1_322 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_4995_1_2457 i)) (ec81416_4995_1_2464 i ec81416_4995_1_12 (ec81416_4995_1_2265 i) (ec81416_4995_1_2327 i) (ec81416_4995_1_2459 i)) (ec81416_4995_1_2971 D c i genericMarker)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_4995_1_2457 i) (ec81416_4995_1_2265 i) (ec81416_4995_1_2309 i) ec81416_4995_1_339 ec81416_4995_1_329 (ec81416_4995_1_2456 i ec81416_4995_1_12 (ec81416_4995_1_2265 i) (ec81416_4995_1_2327 i) (ec81416_4995_1_2459 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_4995_1_2457 i) (ec81416_4995_1_2279 i) ec81416_4995_1_195 (nat_lit 2) (ec81416_4995_1_2464 i (nat_lit 1) (ec81416_4995_1_2279 i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec81416_4995_1_2749 i))) (ec81416_4995_1_2629 i)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec81416_4995_1_2297 i) (ec81416_4995_1_2279 i) (ec81416_4995_1_2393 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec81416_4995_1_2281 i) (ec81416_4995_1_2297 i) (ec81416_4995_1_2821 i))

private theorem ec81416_4995_1_3399 :
    ∀ (D : Nat) (c : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → @LT.lt Real Real.instLT ec81416_4995_1_255 (ec81416_4995_1_2366 i) :=
  fun (D : Nat) (c : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 838861720) ec81416_4995_1_376 (ec81416_4995_1_2676 i) (Nat.add ec81416_4995_1_1097 ec81416_4995_1_1700) ec81416_4995_1_255 (ec81416_4995_1_2366 i) (Nat.mul (nat_lit 10485753) ec81416_4995_1_572) (Nat.mul (nat_lit 5) ec81416_4995_1_462) (ec81416_4995_1_2716 i (nat_lit 10485753) (ec81416_4995_1_3142 i)) (ec81416_4995_1_2706 i (ec81416_4995_1_2335 i) ec81416_4995_1_462 (nat_lit 5) (ec81416_4995_1_2700 i (nat_lit 1) (ec81416_4995_1_2335 i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 838861720)) (ec81416_4995_1_3143 i))) (nat_lit 19) ((by decide +kernel)) (ec81416_4995_1_2709 i ec81416_4995_1_1097 ec81416_4995_1_1700 Bool.true Bool.true (ec81416_4995_1_2708 i ec81416_4995_1_1026 Bool.true (nat_lit 9) (ec81416_4995_1_2705 i ec81416_4995_1_281 (ec81416_4995_1_2337 i) ec81416_4995_1_664 ec81416_4995_1_699 (ec81416_4995_1_2706 i ec81416_4995_1_153 ec81416_4995_1_595 (nat_lit 20971513) (ec81416_4995_1_2700 i ec81416_4995_1_29 ec81416_4995_1_153 (ec81416_4995_1_2400 i) (ec81416_4995_1_3049 i))) (ec81416_4995_1_2707 i (ec81416_4995_1_2314 i) ec81416_4995_1_663 (nat_lit 10) (ec81416_4995_1_2704 i ec81416_4995_1_149 (ec81416_4995_1_2314 i) (ec81416_4995_1_2470 i) (ec81416_4995_1_2933 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 83886132) ec81416_4995_1_198 (ec81416_4995_1_2579 i) (Nat.add ec81416_4995_1_845 ec81416_4995_1_914) ec81416_4995_1_281 (ec81416_4995_1_2337 i) (Nat.mul (nat_lit 20971513) ec81416_4995_1_373) (Nat.mul (nat_lit 10) ec81416_4995_1_609) (ec81416_4995_1_2639 i ec81416_4995_1_153 ec81416_4995_1_373 (nat_lit 20971513) (ec81416_4995_1_2618 i (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83886132)) (ec81416_4995_1_2954 i))) (ec81416_4995_1_2635 i (ec81416_4995_1_2314 i) ec81416_4995_1_609 (nat_lit 10) (ec81416_4995_1_2631 i ec81416_4995_1_133 (ec81416_4995_1_2314 i) (ec81416_4995_1_2386 i) (ec81416_4995_1_2622 i))) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_4995_1_2621 i) ec81416_4995_1_845 ec81416_4995_1_914 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_4995_1_2621 i) ec81416_4995_1_281 (ec81416_4995_1_2339 i) ec81416_4995_1_463 ec81416_4995_1_550 (ec81416_4995_1_2635 i ec81416_4995_1_153 ec81416_4995_1_323 (nat_lit 20971513) (ec81416_4995_1_2631 i (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83886132)) (ec81416_4995_1_2954 i))) (ec81416_4995_1_2639 i (ec81416_4995_1_2311 i) ec81416_4995_1_425 (nat_lit 10) (ec81416_4995_1_2618 i ec81416_4995_1_58 (ec81416_4995_1_2311 i) ec81416_4995_1_457 (ec81416_4995_1_2822 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 83886200) ec81416_4995_1_325 (ec81416_4995_1_2620 i) (Nat.add ec81416_4995_1_1053 ec81416_4995_1_1665) ec81416_4995_1_281 (ec81416_4995_1_2339 i) (Nat.mul (nat_lit 20971513) ec81416_4995_1_445) (Nat.mul (nat_lit 10) ec81416_4995_1_600) (ec81416_4995_1_2673 i (nat_lit 20971513) (ec81416_4995_1_3104 i)) (ec81416_4995_1_2662 i (ec81416_4995_1_2311 i) ec81416_4995_1_600 (nat_lit 10) (ec81416_4995_1_2652 i ec81416_4995_1_11 (ec81416_4995_1_2311 i) ec81416_4995_1_476 (ec81416_4995_1_2974 i))) (nat_lit 0) ((by decide +kernel)) (ec81416_4995_1_2667 i ec81416_4995_1_1053 ec81416_4995_1_1665 Bool.true Bool.true (ec81416_4995_1_2665 i ec81416_4995_1_970 Bool.true (nat_lit 9) (ec81416_4995_1_2666 i ec81416_4995_1_256 (ec81416_4995_1_2295 i) ec81416_4995_1_586 ec81416_4995_1_711 (ec81416_4995_1_2662 i ec81416_4995_1_153 ec81416_4995_1_449 (nat_lit 2097152) (ec81416_4995_1_2652 i (nat_lit 1) ec81416_4995_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83886200)) (ec81416_4995_1_3048 i))) (ec81416_4995_1_2646 i ec81416_4995_1_237 (ec81416_4995_1_2295 i) (ec81416_4995_1_2452 i) (ec81416_4995_1_2657 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec81416_4995_1_256 (ec81416_4995_1_2299 i) (ec81416_4995_1_2295 i) (ec81416_4995_1_3091 D c i genericMarker) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec81416_4995_1_2295 i) (ec81416_4995_1_2299 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec81416_4995_1_2265 i) (ec81416_4995_1_2272 i) (ec81416_4995_1_2789 D c i genericMarker)))))) (ec81416_4995_1_2667 i ec81416_4995_1_968 ec81416_4995_1_1332 Bool.true Bool.false (ec81416_4995_1_2666 i ec81416_4995_1_301 ec81416_4995_1_170 ec81416_4995_1_594 ec81416_4995_1_708 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec81416_4995_1_2656 i) ec81416_4995_1_288 ec81416_4995_1_594 (ec81416_4995_1_2673 i (nat_lit 7) (ec81416_4995_1_3104 i))) (ec81416_4995_1_2664 i ec81416_4995_1_90 ec81416_4995_1_662 (nat_lit 10) (ec81416_4995_1_2646 i ec81416_4995_1_99 ec81416_4995_1_90 (ec81416_4995_1_2388 i) (ec81416_4995_1_2870 i))) ec81416_4995_1_2215) (ec81416_4995_1_2665 i ec81416_4995_1_1291 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_4995_1_2656 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_4995_1_2295 i) ec81416_4995_1_90) (ec81416_4995_1_2311 i) ec81416_4995_1_1035 ec81416_4995_1_549 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec81416_4995_1_2656 i) (ec81416_4995_1_2295 i) ec81416_4995_1_90 ec81416_4995_1_701 ec81416_4995_1_660 (ec81416_4995_1_2652 i ec81416_4995_1_237 (ec81416_4995_1_2295 i) (ec81416_4995_1_2452 i) (ec81416_4995_1_2657 i)) (ec81416_4995_1_2652 i ec81416_4995_1_99 ec81416_4995_1_90 (ec81416_4995_1_2388 i) (ec81416_4995_1_2870 i))) (ec81416_4995_1_2646 i ec81416_4995_1_11 (ec81416_4995_1_2311 i) ec81416_4995_1_476 (ec81416_4995_1_2974 i)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec81416_4995_1_2279 i) (ec81416_4995_1_2265 i) Bool.false (nat_lit 1) (nat_lit 2) (ec81416_4995_1_2344 i) ((by decide +kernel))).1 (ec81416_4995_1_2971 D c i genericMarker)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_4995_1_2621 i) ec81416_4995_1_854 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_4995_1_2621 i) (ec81416_4995_1_2311 i) (ec81416_4995_1_2314 i) ec81416_4995_1_420 ec81416_4995_1_606 (ec81416_4995_1_2631 i ec81416_4995_1_58 (ec81416_4995_1_2311 i) ec81416_4995_1_457 (ec81416_4995_1_2822 i)) (ec81416_4995_1_2618 i ec81416_4995_1_133 (ec81416_4995_1_2314 i) (ec81416_4995_1_2386 i) (ec81416_4995_1_2622 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec81416_4995_1_2281 i) (ec81416_4995_1_2279 i) (OAI.NumberTheory.Transcendence.Arith.Scl.eqComp (ec81416_4995_1_2281 i) (ec81416_4995_1_2297 i) (ec81416_4995_1_2279 i) (ec81416_4995_1_2821 i) (ec81416_4995_1_2393 i))))))))) (ec81416_4995_1_2709 i ec81416_4995_1_1137 ec81416_4995_1_1299 Bool.true Bool.false (ec81416_4995_1_2708 i ec81416_4995_1_1058 Bool.true (nat_lit 9) (ec81416_4995_1_2705 i ec81416_4995_1_301 ec81416_4995_1_170 ec81416_4995_1_632 ec81416_4995_1_726 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec81416_4995_1_2693 i) ec81416_4995_1_288 ec81416_4995_1_632 (ec81416_4995_1_2716 i (nat_lit 7) (ec81416_4995_1_3142 i))) (ec81416_4995_1_2707 i ec81416_4995_1_90 ec81416_4995_1_678 (nat_lit 10) (ec81416_4995_1_2704 i ec81416_4995_1_180 ec81416_4995_1_90 (ec81416_4995_1_2655 i) (ec81416_4995_1_2702 i))) ec81416_4995_1_2215)) (ec81416_4995_1_2708 i ec81416_4995_1_1252 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_4995_1_2693 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_4995_1_2314 i) ec81416_4995_1_90) (ec81416_4995_1_2335 i) ec81416_4995_1_1025 ec81416_4995_1_451 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec81416_4995_1_2693 i) (ec81416_4995_1_2314 i) ec81416_4995_1_90 ec81416_4995_1_650 ec81416_4995_1_681 (ec81416_4995_1_2700 i ec81416_4995_1_149 (ec81416_4995_1_2314 i) (ec81416_4995_1_2470 i) (ec81416_4995_1_2933 i)) (ec81416_4995_1_2700 i ec81416_4995_1_180 ec81416_4995_1_90 (ec81416_4995_1_2655 i) (ec81416_4995_1_2702 i))) (ec81416_4995_1_2704 i (nat_lit 1) (ec81416_4995_1_2335 i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 838861720)) (ec81416_4995_1_3143 i)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec81416_4995_1_2302 i) (ec81416_4995_1_2281 i) Bool.false (nat_lit 1) (nat_lit 2) (ec81416_4995_1_2372 i) ((by decide +kernel))).1 (ec81416_4995_1_3199 D c i genericMarker))))))

/-- At large scales the accumulator growth schedule can afford each digit. -/
lemma eventually_fits (D : ℕ) :
    ∀ᶠ s in Scale.large Q.q sa, Fits Q D s := by
  filter_upwards [
    Scale.tendsto_b_real.eventually (initial_estimate Q.c_pos (2 * Q.C + log 2)),
    Scale.tendsto_b_real.eventually (low_polylog_q846 D sa.J Q.c_pos),
    Scale.tendsto_m.eventually (high_polylog_q846 D Q.c_pos)] with s hi hl hh
  constructor
  · apply le_trans _ (le_add_of_nonneg_right (credit_nonneg s.m_le_N))
    apply le_trans _ (le_add_of_nonneg_right (slack_nonneg _))
    rw [outputWidth, add_assoc, Scale.N]
    push_cast
    exact hi _ (by exact_mod_cast s.b_le_m)
  intro d
  apply add_exp_le d.lt
  rw [add_assoc, ← le_sub_iff_add_le', add_sub_right_comm, ← sub_mul, mul_comm _ Q.c]
  by_cases hd : d.low
  · rw [ite_eq_left hd, d.R_low hd]
    apply le_trans _ (le_add_of_nonneg_right (slack_nonneg _))
    apply hl _ _ (by exact_mod_cast s.m_eq)
    have : 2 * (d.j : ℝ) < s.N := by exact_mod_cast hd
    rw [← Nat.cast_pow, ← Nat.cast_mul, ← Scale.N]
    linarith
  · rw [ite_eq_right hd, one_mul, Digit.R, d.r_high hd]
    exact hh _ (by rw [le_sub_iff_add_le, add_comm]; exact_mod_cast d.lt)

private theorem ec81416_6656_1_2 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv Bool.false (nat_lit 2)

private theorem ec81416_6656_1_35 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (y a b c : Real), @Eq Real (ec81416_6656_1_32 K ec_h0 ec_h1 Q) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_6656_1_32 K ec_h0 ec_h1 Q) y) c :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec81416_6656_1_32 K ec_h0 ec_h1 Q)

private theorem ec81416_6656_1_39 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @Eq Real (ec81416_6656_1_32 K ec_h0 ec_h1 Q) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_6656_1_32 K ec_h0 ec_h1 Q) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec81416_6656_1_32 K ec_h0 ec_h1 Q)

private theorem ec81416_6656_1_46 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (a b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_6656_1_32 K ec_h0 ec_h1 Q) b)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_6656_1_32 K ec_h0 ec_h1 Q) c) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec81416_6656_1_32 K ec_h0 ec_h1 Q)

private theorem ec81416_6656_1_72 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real), @LT.lt Real Real.instLT (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) C → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) C (ec81416_6656_1_32 K ec_h0 ec_h1 Q)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (h : @LT.lt Real Real.instLT (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) C) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.grew (ec81416_6656_1_32 K ec_h0 ec_h1 Q) C h

private theorem ec81416_6656_1_85 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec81416_6656_1_54) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_6656_1_54 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec81416_6656_1_54 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_6656_1_54 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 108) ec81416_6656_1_54

private theorem ec81416_6656_1_91 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec81416_6656_1_54), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_6656_1_54 s ec81416_6656_1_54 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 108) ec81416_6656_1_54

private theorem ec81416_6656_1_94 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec81416_6656_1_54) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_6656_1_54 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec81416_6656_1_54 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_6656_1_54 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 108) ec81416_6656_1_54

private theorem ec81416_6656_1_97 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec81416_6656_1_54) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_6656_1_54 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_6656_1_54 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 108) ec81416_6656_1_54

private theorem ec81416_6656_1_98 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec81416_6656_1_54) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec81416_6656_1_54 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec81416_6656_1_54 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 108) ec81416_6656_1_54 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec81416_6656_1_54 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 108) ec81416_6656_1_54

private theorem ec81416_6656_1_132 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec81416_6656_1_36 b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_6656_1_32 K ec_h0 ec_h1 Q) ec81416_6656_1_36) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_6656_1_32 K ec_h0 ec_h1 Q) c) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec81416_6656_1_32 K ec_h0 ec_h1 Q) ec81416_6656_1_36

private theorem ec81416_6656_1_223 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_6656_1_54 ec81416_6656_1_203 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec81416_6656_1_54 ec81416_6656_1_203) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_6656_1_54 d) :=
  ec81416_6656_1_85 ec81416_6656_1_203

private theorem ec81416_6656_1_227 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_6656_1_54 ec81416_6656_1_203 ec81416_6656_1_54 ec81416_6656_1_203 :=
  ec81416_6656_1_91 ec81416_6656_1_203

private theorem ec81416_6656_1_228 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_6656_1_54 ec81416_6656_1_203 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec81416_6656_1_54 ec81416_6656_1_203) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_6656_1_54 d) :=
  ec81416_6656_1_94 ec81416_6656_1_203

private theorem ec81416_6656_1_229 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_6656_1_54 ec81416_6656_1_203 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_6656_1_54 ec81416_6656_1_203 d t :=
  ec81416_6656_1_97 ec81416_6656_1_203

private theorem ec81416_6656_1_231 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec81416_6656_1_225 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec81416_6656_1_225 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec81416_6656_1_225

private theorem ec81416_6656_1_239 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec81416_6656_1_22 ec81416_6656_1_220 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec81416_6656_1_22 ec81416_6656_1_220) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_6656_1_22 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec81416_6656_1_22 ec81416_6656_1_220

private theorem ec81416_6656_1_240 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec81416_6656_1_22 ec81416_6656_1_220 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec81416_6656_1_22 ec81416_6656_1_220) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_6656_1_22 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec81416_6656_1_22 ec81416_6656_1_220

private theorem ec81416_6656_1_242 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec81416_6656_1_22 ec81416_6656_1_220 ec81416_6656_1_22 ec81416_6656_1_220 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec81416_6656_1_22 ec81416_6656_1_220

private theorem ec81416_6656_1_243 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec81416_6656_1_241 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec81416_6656_1_241 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec81416_6656_1_241

private theorem ec81416_6656_1_247 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec81416_6656_1_241 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec81416_6656_1_241 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec81416_6656_1_241

private theorem ec81416_6656_1_265 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_6656_1_54 ec81416_6656_1_252 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec81416_6656_1_54 ec81416_6656_1_252) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_6656_1_54 d) :=
  ec81416_6656_1_94 ec81416_6656_1_252

private theorem ec81416_6656_1_267 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_6656_1_54 ec81416_6656_1_252 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec81416_6656_1_54 ec81416_6656_1_252) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_6656_1_54 d) :=
  ec81416_6656_1_85 ec81416_6656_1_252

private theorem ec81416_6656_1_269 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_6656_1_54 ec81416_6656_1_252 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_6656_1_54 ec81416_6656_1_252 d t :=
  ec81416_6656_1_97 ec81416_6656_1_252

private theorem ec81416_6656_1_272 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_6656_1_54 ec81416_6656_1_252 ec81416_6656_1_54 ec81416_6656_1_252 :=
  ec81416_6656_1_91 ec81416_6656_1_252

private theorem ec81416_6656_1_273 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec81416_6656_1_266 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec81416_6656_1_266 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec81416_6656_1_266

private theorem ec81416_6656_1_274 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec81416_6656_1_266 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec81416_6656_1_266 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec81416_6656_1_266

private theorem ec81416_6656_1_308 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_6656_1_54 ec81416_6656_1_203 ec81416_6656_1_29 ec81416_6656_1_178 :=
  ec81416_6656_1_229 ec81416_6656_1_29 ec81416_6656_1_20 ec81416_6656_1_178 ec81416_6656_1_227

private theorem ec81416_6656_1_313 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec81416_6656_1_312 K ec_h0 ec_h1 Q C) → @LE.le Real Real.instLE x (ec81416_6656_1_312 K ec_h0 ec_h1 Q C) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft (ec81416_6656_1_312 K ec_h0 ec_h1 Q C)

private theorem ec81416_6656_1_315 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec81416_6656_1_312 K ec_h0 ec_h1 Q C) → @LE.le Real Real.instLE y (ec81416_6656_1_312 K ec_h0 ec_h1 Q C) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight (ec81416_6656_1_312 K ec_h0 ec_h1 Q C)

private theorem ec81416_6656_1_316 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real), @LE.le Real Real.instLE (ec81416_6656_1_312 K ec_h0 ec_h1 Q C) (ec81416_6656_1_312 K ec_h0 ec_h1 Q C) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex (ec81416_6656_1_312 K ec_h0 ec_h1 Q C)

private theorem ec81416_6656_1_318 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec81416_6656_1_312 K ec_h0 ec_h1 Q C) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec81416_6656_1_312 K ec_h0 ec_h1 Q C) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.false (ec81416_6656_1_312 K ec_h0 ec_h1 Q C)

private theorem ec81416_6656_1_319 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec81416_6656_1_312 K ec_h0 ec_h1 Q C) n x → @LT.lt Real Real.instLT (ec81416_6656_1_312 K ec_h0 ec_h1 Q C) x :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false (ec81416_6656_1_312 K ec_h0 ec_h1 Q C)

private theorem ec81416_6656_1_320 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_6656_1_312 K ec_h0 ec_h1 Q C) → @LT.lt Real Real.instLT (ec81416_6656_1_312 K ec_h0 ec_h1 Q C) c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_6656_1_312 K ec_h0 ec_h1 Q C)

private theorem ec81416_6656_1_321 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) (ec81416_6656_1_312 K ec_h0 ec_h1 Q C) → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) (ec81416_6656_1_312 K ec_h0 ec_h1 Q C)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) (ec81416_6656_1_312 K ec_h0 ec_h1 Q C)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs (ec81416_6656_1_312 K ec_h0 ec_h1 Q C) (nat_lit 1048576)

private theorem ec81416_6656_1_331 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec81416_6656_1_22 ec81416_6656_1_220 ec81416_6656_1_10 ec81416_6656_1_117 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec81416_6656_1_22 ec81416_6656_1_220 ec81416_6656_1_10 ec81416_6656_1_181 ec81416_6656_1_117 ec81416_6656_1_242

private theorem ec81416_6656_1_340 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec81416_6656_1_34 (ec81416_6656_1_335 K ec_h0 ec_h1 Q C) ec81416_6656_1_34 (ec81416_6656_1_335 K ec_h0 ec_h1 Q C) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4194308) ec81416_6656_1_34 (ec81416_6656_1_335 K ec_h0 ec_h1 Q C)

private theorem ec81416_6656_1_341 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec81416_6656_1_34 (ec81416_6656_1_335 K ec_h0 ec_h1 Q C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec81416_6656_1_34 (ec81416_6656_1_335 K ec_h0 ec_h1 Q C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_6656_1_34 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4194308) ec81416_6656_1_34 (ec81416_6656_1_335 K ec_h0 ec_h1 Q C)

private theorem ec81416_6656_1_342 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec81416_6656_1_34 (ec81416_6656_1_335 K ec_h0 ec_h1 Q C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec81416_6656_1_34 (ec81416_6656_1_335 K ec_h0 ec_h1 Q C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_6656_1_34 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4194308) ec81416_6656_1_34 (ec81416_6656_1_335 K ec_h0 ec_h1 Q C)

private theorem ec81416_6656_1_356 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_6656_1_54 ec81416_6656_1_252 ec81416_6656_1_29 ec81416_6656_1_221 :=
  ec81416_6656_1_269 ec81416_6656_1_29 ec81416_6656_1_19 ec81416_6656_1_221 ec81416_6656_1_272

private theorem ec81416_6656_1_357 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_6656_1_55 (ec81416_6656_1_352 K ec_h0 ec_h1 Q C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec81416_6656_1_55 (ec81416_6656_1_352 K ec_h0 ec_h1 Q C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_6656_1_55 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12582916) ec81416_6656_1_55 (ec81416_6656_1_352 K ec_h0 ec_h1 Q C)

private theorem ec81416_6656_1_358 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_6656_1_55 (ec81416_6656_1_352 K ec_h0 ec_h1 Q C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_6656_1_55 (ec81416_6656_1_352 K ec_h0 ec_h1 Q C) d t :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12582916) ec81416_6656_1_55 (ec81416_6656_1_352 K ec_h0 ec_h1 Q C)

private theorem ec81416_6656_1_359 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_6656_1_55 (ec81416_6656_1_352 K ec_h0 ec_h1 Q C) ec81416_6656_1_55 (ec81416_6656_1_352 K ec_h0 ec_h1 Q C) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12582916) ec81416_6656_1_55 (ec81416_6656_1_352 K ec_h0 ec_h1 Q C)

private theorem ec81416_6656_1_360 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_6656_1_55 (ec81416_6656_1_352 K ec_h0 ec_h1 Q C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec81416_6656_1_55 (ec81416_6656_1_352 K ec_h0 ec_h1 Q C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_6656_1_55 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12582916) ec81416_6656_1_55 (ec81416_6656_1_352 K ec_h0 ec_h1 Q C)

private theorem ec81416_6656_1_362 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6656_1_361 K ec_h0 ec_h1 Q C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6656_1_361 K ec_h0 ec_h1 Q C) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_361 K ec_h0 ec_h1 Q C) (Nat.add k l) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_6656_1_361 K ec_h0 ec_h1 Q C)

private theorem ec81416_6656_1_363 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6656_1_361 K ec_h0 ec_h1 Q C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6656_1_361 K ec_h0 ec_h1 Q C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_6656_1_361 K ec_h0 ec_h1 Q C)

private theorem ec81416_6656_1_364 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_6656_1_54 ec81416_6656_1_203 ec81416_6656_1_7 ec81416_6656_1_114 :=
  ec81416_6656_1_229 ec81416_6656_1_7 ec81416_6656_1_19 ec81416_6656_1_114 ec81416_6656_1_308

private theorem ec81416_6656_1_374 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_6656_1_54 ec81416_6656_1_252 ec81416_6656_1_7 ec81416_6656_1_114 :=
  ec81416_6656_1_269 ec81416_6656_1_7 ec81416_6656_1_181 ec81416_6656_1_114 ec81416_6656_1_356

private theorem ec81416_6656_1_380 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real), @LE.le Real Real.instLE (ec81416_6656_1_300 K ec_h0 ec_h1 Q C) (ec81416_6656_1_312 K ec_h0 ec_h1 Q C) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) ↦ ec81416_6656_1_315 K ec_h0 ec_h1 Q C ec81416_6656_1_202 (ec81416_6656_1_300 K ec_h0 ec_h1 Q C) (ec81416_6656_1_316 K ec_h0 ec_h1 Q C)

private theorem ec81416_6656_1_381 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real), @LE.le Real Real.instLE ec81416_6656_1_202 (ec81416_6656_1_312 K ec_h0 ec_h1 Q C) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) ↦ ec81416_6656_1_313 K ec_h0 ec_h1 Q C ec81416_6656_1_202 (ec81416_6656_1_300 K ec_h0 ec_h1 Q C) (ec81416_6656_1_316 K ec_h0 ec_h1 Q C)

private theorem ec81416_6656_1_383 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec81416_6656_1_34 (ec81416_6656_1_335 K ec_h0 ec_h1 Q C) ec81416_6656_1_14 ec81416_6656_1_113 :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4194308) ec81416_6656_1_34 (ec81416_6656_1_335 K ec_h0 ec_h1 Q C) ec81416_6656_1_14 (ec81416_6656_1_312 K ec_h0 ec_h1 Q C) ec81416_6656_1_113 (ec81416_6656_1_340 K ec_h0 ec_h1 Q C)

private theorem ec81416_6656_1_388 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_6656_1_55 (ec81416_6656_1_352 K ec_h0 ec_h1 Q C) ec81416_6656_1_26 ec81416_6656_1_216 :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) ↦ ec81416_6656_1_358 K ec_h0 ec_h1 Q C ec81416_6656_1_26 (ec81416_6656_1_312 K ec_h0 ec_h1 Q C) ec81416_6656_1_216 (ec81416_6656_1_359 K ec_h0 ec_h1 Q C)

private theorem ec81416_6656_1_390 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_6656_1_55 (ec81416_6656_1_352 K ec_h0 ec_h1 Q C) ec81416_6656_1_18 ec81416_6656_1_112 :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) ↦ ec81416_6656_1_358 K ec_h0 ec_h1 Q C ec81416_6656_1_18 ec81416_6656_1_173 ec81416_6656_1_112 (ec81416_6656_1_388 K ec_h0 ec_h1 Q C)

private theorem ec81416_6656_1_395 :
    @LT.lt Real Real.instLT ec81416_6656_1_184 ec81416_6656_1_69 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec81416_6656_1_22 ec81416_6656_1_220 (Nat.add ec81416_6656_1_126 ec81416_6656_1_84) ec81416_6656_1_184 ec81416_6656_1_69 (Nat.mul (nat_lit 10) ec81416_6656_1_96) (Nat.mul (nat_lit 7) ec81416_6656_1_49) (ec81416_6656_1_247 ec81416_6656_1_181 ec81416_6656_1_96 (nat_lit 10) (ec81416_6656_1_239 ec81416_6656_1_10 ec81416_6656_1_181 ec81416_6656_1_117 ec81416_6656_1_242)) (ec81416_6656_1_243 ec81416_6656_1_36 ec81416_6656_1_49 (nat_lit 7) (ec81416_6656_1_240 (nat_lit 1) ec81416_6656_1_36 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec81416_6656_1_331)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec81416_6656_1_241 ec81416_6656_1_187 ec81416_6656_1_70 ec81416_6656_1_126 ec81416_6656_1_84 (ec81416_6656_1_243 ec81416_6656_1_181 ec81416_6656_1_88 (nat_lit 100) (ec81416_6656_1_240 ec81416_6656_1_10 ec81416_6656_1_181 ec81416_6656_1_117 ec81416_6656_1_242)) (ec81416_6656_1_247 ec81416_6656_1_36 ec81416_6656_1_58 (nat_lit 70) (ec81416_6656_1_239 (nat_lit 1) ec81416_6656_1_36 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec81416_6656_1_331)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)

private theorem ec81416_6656_1_397 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_6656_1_312 K ec_h0 ec_h1 Q C) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_6656_1_312 K ec_h0 ec_h1 Q C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4194308) ec81416_6656_1_34 (ec81416_6656_1_335 K ec_h0 ec_h1 Q C) (Nat.add ec81416_6656_1_133 ec81416_6656_1_176) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_6656_1_312 K ec_h0 ec_h1 Q C) (nat_lit 0) (ec81416_6656_1_44 ec81416_6656_1_14) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec81416_6656_1_339 K ec_h0 ec_h1 Q C)) (ec81416_6656_1_342 K ec_h0 ec_h1 Q C ec81416_6656_1_14 (ec81416_6656_1_312 K ec_h0 ec_h1 Q C) ec81416_6656_1_113 (ec81416_6656_1_340 K ec_h0 ec_h1 Q C)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_6656_1_339 K ec_h0 ec_h1 Q C) ec81416_6656_1_133 ec81416_6656_1_176 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_6656_1_339 K ec_h0 ec_h1 Q C) ec81416_6656_1_100 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_6656_1_339 K ec_h0 ec_h1 Q C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_6656_1_36 (nat_lit 0) ec81416_6656_1_48 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_6656_1_339 K ec_h0 ec_h1 Q C)) (ec81416_6656_1_341 K ec_h0 ec_h1 Q C (nat_lit 1) ec81416_6656_1_36 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec81416_6656_1_383 K ec_h0 ec_h1 Q C)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_6656_1_339 K ec_h0 ec_h1 Q C) ec81416_6656_1_76 (ec81416_6656_1_312 K ec_h0 ec_h1 Q C) ec81416_6656_1_80 ec81416_6656_1_93 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_6656_1_339 K ec_h0 ec_h1 Q C) ec81416_6656_1_36 ec81416_6656_1_57 (nat_lit 1048576) (ec81416_6656_1_342 K ec_h0 ec_h1 Q C (nat_lit 1) ec81416_6656_1_36 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec81416_6656_1_383 K ec_h0 ec_h1 Q C))) (ec81416_6656_1_341 K ec_h0 ec_h1 Q C ec81416_6656_1_14 (ec81416_6656_1_312 K ec_h0 ec_h1 Q C) ec81416_6656_1_113 (ec81416_6656_1_340 K ec_h0 ec_h1 Q C)) (ec81416_6656_1_321 K ec_h0 ec_h1 Q C ec81416_6656_1_36 (ec81416_6656_1_313 K ec_h0 ec_h1 Q C ec81416_6656_1_63 ec81416_6656_1_179 (ec81416_6656_1_381 K ec_h0 ec_h1 Q C))).1)))

private theorem ec81416_6656_1_400 :
    ∀ (i : Nat), @Eq Real (Real.sqrt (ec81416_6656_1_398 i)) (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (@Max.max Real Real.instMax (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_6656_1_398 i)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sqrt_rule (ec81416_6656_1_398 i)

private theorem ec81416_6656_1_402 :
    ∀ (i : Nat) (y a b c : Real), @Eq Real (ec81416_6656_1_399 i) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_6656_1_399 i) y) c :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec81416_6656_1_399 i)

private theorem ec81416_6656_1_406 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @Eq Real (ec81416_6656_1_32 K ec_h0 ec_h1 Q) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_6656_1_32 K ec_h0 ec_h1 Q) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec81416_6656_1_39 K ec_h0 ec_h1 Q

private theorem ec81416_6656_1_407 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (a b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_6656_1_32 K ec_h0 ec_h1 Q) b)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_6656_1_32 K ec_h0 ec_h1 Q) c) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec81416_6656_1_46 K ec_h0 ec_h1 Q

private theorem ec81416_6656_1_409 :
    ∀ (i : Nat), And (@LE.le Real Real.instLE ec81416_6656_1_37 (@Max.max Real Real.instMax ec81416_6656_1_37 (ec81416_6656_1_398 i))) (And (@LE.le Real Real.instLE (ec81416_6656_1_398 i) (@Max.max Real Real.instMax ec81416_6656_1_37 (ec81416_6656_1_398 i))) (And (@LE.le Real Real.instLE ec81416_6656_1_37 (ec81416_6656_1_398 i) → @Eq Real (@Max.max Real Real.instMax ec81416_6656_1_37 (ec81416_6656_1_398 i)) (ec81416_6656_1_398 i)) (@LE.le Real Real.instLE (ec81416_6656_1_398 i) ec81416_6656_1_37 → @Eq Real (@Max.max Real Real.instMax ec81416_6656_1_37 (ec81416_6656_1_398 i)) ec81416_6656_1_37))) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.max_rules ec81416_6656_1_37 (ec81416_6656_1_398 i)

private theorem ec81416_6656_1_410 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec81416_6656_1_36 b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_6656_1_32 K ec_h0 ec_h1 Q) ec81416_6656_1_36) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_6656_1_32 K ec_h0 ec_h1 Q) c) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec81416_6656_1_132 K ec_h0 ec_h1 Q

private theorem ec81416_6656_1_411 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (y a b c : Real), @Eq Real (ec81416_6656_1_32 K ec_h0 ec_h1 Q) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_6656_1_32 K ec_h0 ec_h1 Q) y) c :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec81416_6656_1_35 K ec_h0 ec_h1 Q

private theorem ec81416_6656_1_415 :
    ∀ (i : Nat), @Eq Real (ec81416_6656_1_399 i) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_6656_1_399 i) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec81416_6656_1_399 i)

private theorem ec81416_6656_1_416 :
    ∀ (i : Nat), @LE.le Real Real.instLE ec81416_6656_1_37 (@Max.max Real Real.instMax ec81416_6656_1_37 (ec81416_6656_1_398 i)) :=
  fun (i : Nat) ↦ (ec81416_6656_1_409 i).1

private theorem ec81416_6656_1_417 :
    ∀ (i : Nat), And (@LE.le Real Real.instLE (ec81416_6656_1_398 i) (@Max.max Real Real.instMax ec81416_6656_1_37 (ec81416_6656_1_398 i))) (And (@LE.le Real Real.instLE ec81416_6656_1_37 (ec81416_6656_1_398 i) → @Eq Real (@Max.max Real Real.instMax ec81416_6656_1_37 (ec81416_6656_1_398 i)) (ec81416_6656_1_398 i)) (@LE.le Real Real.instLE (ec81416_6656_1_398 i) ec81416_6656_1_37 → @Eq Real (@Max.max Real Real.instMax ec81416_6656_1_37 (ec81416_6656_1_398 i)) ec81416_6656_1_37)) :=
  fun (i : Nat) ↦ (ec81416_6656_1_409 i).2

private theorem ec81416_6656_1_419 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_6656_1_55 (ec81416_6656_1_352 K ec_h0 ec_h1 Q C) ec81416_6656_1_18 ec81416_6656_1_112 :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) ↦ ec81416_6656_1_390 K ec_h0 ec_h1 Q C

private theorem ec81416_6656_1_420 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_6656_1_55 (ec81416_6656_1_352 K ec_h0 ec_h1 Q C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec81416_6656_1_55 (ec81416_6656_1_352 K ec_h0 ec_h1 Q C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_6656_1_55 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) ↦ ec81416_6656_1_360 K ec_h0 ec_h1 Q C

private theorem ec81416_6656_1_422 :
    ∀ (i : Nat), @LE.le Real Real.instLE (ec81416_6656_1_398 i) (@Max.max Real Real.instMax ec81416_6656_1_37 (ec81416_6656_1_398 i)) :=
  fun (i : Nat) ↦ (ec81416_6656_1_417 i).1

private theorem ec81416_6656_1_426 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec81416_6656_1_312 K ec_h0 ec_h1 Q C) n x → @LT.lt Real Real.instLT (ec81416_6656_1_312 K ec_h0 ec_h1 Q C) x :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) ↦ ec81416_6656_1_319 K ec_h0 ec_h1 Q C

private theorem ec81416_6656_1_427 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec81416_6656_1_312 K ec_h0 ec_h1 Q C) → @LE.le Real Real.instLE y (ec81416_6656_1_312 K ec_h0 ec_h1 Q C) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) ↦ ec81416_6656_1_315 K ec_h0 ec_h1 Q C

private theorem ec81416_6656_1_432 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_6656_1_55 (ec81416_6656_1_352 K ec_h0 ec_h1 Q C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec81416_6656_1_55 (ec81416_6656_1_352 K ec_h0 ec_h1 Q C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_6656_1_55 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) ↦ ec81416_6656_1_357 K ec_h0 ec_h1 Q C

private theorem ec81416_6656_1_433 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_6656_1_312 K ec_h0 ec_h1 Q C) → @LT.lt Real Real.instLT (ec81416_6656_1_312 K ec_h0 ec_h1 Q C) c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) ↦ ec81416_6656_1_320 K ec_h0 ec_h1 Q C

private theorem ec81416_6656_1_434 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_6656_1_55 (ec81416_6656_1_352 K ec_h0 ec_h1 Q C) ec81416_6656_1_55 (ec81416_6656_1_352 K ec_h0 ec_h1 Q C) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) ↦ ec81416_6656_1_359 K ec_h0 ec_h1 Q C

private theorem ec81416_6656_1_435 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec81416_6656_1_312 K ec_h0 ec_h1 Q C) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec81416_6656_1_312 K ec_h0 ec_h1 Q C) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) ↦ ec81416_6656_1_318 K ec_h0 ec_h1 Q C

private theorem ec81416_6656_1_436 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6656_1_361 K ec_h0 ec_h1 Q C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6656_1_361 K ec_h0 ec_h1 Q C) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_361 K ec_h0 ec_h1 Q C) (Nat.add k l) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) ↦ ec81416_6656_1_362 K ec_h0 ec_h1 Q C

private theorem ec81416_6656_1_439 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6656_1_361 K ec_h0 ec_h1 Q C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6656_1_361 K ec_h0 ec_h1 Q C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) ↦ ec81416_6656_1_363 K ec_h0 ec_h1 Q C

private theorem ec81416_6656_1_440 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real), @LE.le Real Real.instLE (ec81416_6656_1_300 K ec_h0 ec_h1 Q C) (ec81416_6656_1_312 K ec_h0 ec_h1 Q C) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) ↦ ec81416_6656_1_380 K ec_h0 ec_h1 Q C

private theorem ec81416_6656_1_441 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) (ec81416_6656_1_312 K ec_h0 ec_h1 Q C) → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) (ec81416_6656_1_312 K ec_h0 ec_h1 Q C)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) (ec81416_6656_1_312 K ec_h0 ec_h1 Q C)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) ↦ ec81416_6656_1_321 K ec_h0 ec_h1 Q C

private theorem ec81416_6656_1_442 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_6656_1_312 K ec_h0 ec_h1 Q C) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) ↦ ec81416_6656_1_397 K ec_h0 ec_h1 Q C

private theorem ec81416_6656_1_443 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_6656_1_55 (ec81416_6656_1_352 K ec_h0 ec_h1 Q C) ec81416_6656_1_26 ec81416_6656_1_216 :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) ↦ ec81416_6656_1_388 K ec_h0 ec_h1 Q C

private theorem ec81416_6656_1_446 :
    ∀ (i : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (ec81416_6656_1_418 i)) (ec81416_6656_1_418 i) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec81416_6656_1_418 i)

private theorem ec81416_6656_1_448 :
    ∀ (i : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_6656_1_418 i) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (ec81416_6656_1_418 i) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec81416_6656_1_418 i)

private theorem ec81416_6656_1_449 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real), @LT.lt Real Real.instLT (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) C → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) C (ec81416_6656_1_32 K ec_h0 ec_h1 Q)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (h : @LT.lt Real Real.instLT (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) C) ↦ ec81416_6656_1_72 K ec_h0 ec_h1 Q C h

private theorem ec81416_6656_1_450 :
    ∀ (i : Nat), @Eq Real (ec81416_6656_1_421 i) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_6656_1_421 i) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec81416_6656_1_421 i)

private theorem ec81416_6656_1_453 :
    ∀ (i : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_6656_1_414 i) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_6656_1_414 i) ec81416_6656_1_212)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_6656_1_414 i) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_6656_1_414 i) ec81416_6656_1_212)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_6656_1_414 i) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_6656_1_414 i) ec81416_6656_1_212)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec81416_6656_1_212 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6656_1_414 i)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec81416_6656_1_212 → @LE.le Real Real.instLE ec81416_6656_1_212 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_6656_1_414 i) ec81416_6656_1_212) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_6656_1_414 i) → @LE.le Real Real.instLE (ec81416_6656_1_414 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT ec81416_6656_1_212 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_6656_1_414 i) ec81416_6656_1_212) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_6656_1_414 i) → @LE.le Real Real.instLE (ec81416_6656_1_414 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec81416_6656_1_212 → @Eq Real (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_6656_1_414 i) ec81416_6656_1_212) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))))) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.rpow_rules Bool.false (ec81416_6656_1_414 i) ec81416_6656_1_212

private theorem ec81416_6656_1_455 :
    ∀ (i : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_6656_1_414 i) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_6656_1_414 i) ec81416_6656_1_212)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_6656_1_414 i) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_6656_1_414 i) ec81416_6656_1_212)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec81416_6656_1_212 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6656_1_414 i)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec81416_6656_1_212 → @LE.le Real Real.instLE ec81416_6656_1_212 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_6656_1_414 i) ec81416_6656_1_212) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_6656_1_414 i) → @LE.le Real Real.instLE (ec81416_6656_1_414 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT ec81416_6656_1_212 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_6656_1_414 i) ec81416_6656_1_212) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_6656_1_414 i) → @LE.le Real Real.instLE (ec81416_6656_1_414 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec81416_6656_1_212 → @Eq Real (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_6656_1_414 i) ec81416_6656_1_212) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (i : Nat) ↦ (ec81416_6656_1_453 i).2

private theorem ec81416_6656_1_464 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_6656_1_399 i) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_6656_1_438 K ec_h0 ec_h1 Q C) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_6656_1_399 i) (ec81416_6656_1_438 K ec_h0 ec_h1 Q C))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_6656_1_399 i) → @LT.lt Real Real.instLT (ec81416_6656_1_438 K ec_h0 ec_h1 Q C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_6656_1_399 i) (ec81416_6656_1_438 K ec_h0 ec_h1 Q C)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec81416_6656_1_399 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_6656_1_438 K ec_h0 ec_h1 Q C) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_6656_1_399 i) (ec81416_6656_1_438 K ec_h0 ec_h1 Q C)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec81416_6656_1_399 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec81416_6656_1_438 K ec_h0 ec_h1 Q C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_6656_1_399 i) (ec81416_6656_1_438 K ec_h0 ec_h1 Q C))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_6656_1_399 i) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_6656_1_438 K ec_h0 ec_h1 Q C) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_6656_1_399 i) (ec81416_6656_1_438 K ec_h0 ec_h1 Q C))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_6656_1_399 i) → @LE.le Real Real.instLE (ec81416_6656_1_438 K ec_h0 ec_h1 Q C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_6656_1_399 i) (ec81416_6656_1_438 K ec_h0 ec_h1 Q C)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec81416_6656_1_399 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_6656_1_438 K ec_h0 ec_h1 Q C) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_6656_1_399 i) (ec81416_6656_1_438 K ec_h0 ec_h1 Q C)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec81416_6656_1_399 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec81416_6656_1_438 K ec_h0 ec_h1 Q C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_6656_1_399 i) (ec81416_6656_1_438 K ec_h0 ec_h1 Q C))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_6656_1_399 i) → @LE.le Real Real.instLE (ec81416_6656_1_399 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_6656_1_399 i) (ec81416_6656_1_438 K ec_h0 ec_h1 Q C)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_6656_1_438 K ec_h0 ec_h1 Q C) → @LE.le Real Real.instLE (ec81416_6656_1_438 K ec_h0 ec_h1 Q C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_6656_1_399 i) (ec81416_6656_1_438 K ec_h0 ec_h1 Q C)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_6656_1_399 i) (ec81416_6656_1_438 K ec_h0 ec_h1 Q C)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_6656_1_399 i) (ec81416_6656_1_438 K ec_h0 ec_h1 Q C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6656_1_399 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6656_1_438 K ec_h0 ec_h1 Q C)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_6656_1_399 i) (ec81416_6656_1_438 K ec_h0 ec_h1 Q C)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_6656_1_399 i) (ec81416_6656_1_438 K ec_h0 ec_h1 Q C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6656_1_399 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6656_1_438 K ec_h0 ec_h1 Q C)))))))))))))) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec81416_6656_1_399 i) (ec81416_6656_1_438 K ec_h0 ec_h1 Q C)

private theorem ec81416_6656_1_471 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_6656_1_399 i) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_6656_1_438 K ec_h0 ec_h1 Q C) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_6656_1_399 i) (ec81416_6656_1_438 K ec_h0 ec_h1 Q C))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_6656_1_399 i) → @LE.le Real Real.instLE (ec81416_6656_1_438 K ec_h0 ec_h1 Q C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_6656_1_399 i) (ec81416_6656_1_438 K ec_h0 ec_h1 Q C)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec81416_6656_1_399 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_6656_1_438 K ec_h0 ec_h1 Q C) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_6656_1_399 i) (ec81416_6656_1_438 K ec_h0 ec_h1 Q C)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec81416_6656_1_399 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec81416_6656_1_438 K ec_h0 ec_h1 Q C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_6656_1_399 i) (ec81416_6656_1_438 K ec_h0 ec_h1 Q C))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_6656_1_399 i) → @LE.le Real Real.instLE (ec81416_6656_1_399 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_6656_1_399 i) (ec81416_6656_1_438 K ec_h0 ec_h1 Q C)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_6656_1_438 K ec_h0 ec_h1 Q C) → @LE.le Real Real.instLE (ec81416_6656_1_438 K ec_h0 ec_h1 Q C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_6656_1_399 i) (ec81416_6656_1_438 K ec_h0 ec_h1 Q C)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_6656_1_399 i) (ec81416_6656_1_438 K ec_h0 ec_h1 Q C)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_6656_1_399 i) (ec81416_6656_1_438 K ec_h0 ec_h1 Q C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6656_1_399 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6656_1_438 K ec_h0 ec_h1 Q C)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_6656_1_399 i) (ec81416_6656_1_438 K ec_h0 ec_h1 Q C)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec81416_6656_1_399 i) (ec81416_6656_1_438 K ec_h0 ec_h1 Q C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6656_1_399 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6656_1_438 K ec_h0 ec_h1 Q C)))))))))) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ (ec81416_6656_1_464 K ec_h0 ec_h1 Q C i).2.2.2.2

private theorem ec81416_6656_1_478 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 838886920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838886920) ec81416_6656_1_101 (ec81416_6656_1_474 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 838886920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 838886920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 838886920) ec81416_6656_1_101 (ec81416_6656_1_474 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_6656_1_101 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 838886920) ec81416_6656_1_101 (ec81416_6656_1_474 i)

private theorem ec81416_6656_1_479 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838886920) ec81416_6656_1_101 (ec81416_6656_1_474 i) ec81416_6656_1_101 (ec81416_6656_1_474 i) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 838886920) ec81416_6656_1_101 (ec81416_6656_1_474 i)

private theorem ec81416_6656_1_480 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 838886920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838886920) ec81416_6656_1_101 (ec81416_6656_1_474 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 838886920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 838886920) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838886920) ec81416_6656_1_101 (ec81416_6656_1_474 i) d t :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 838886920) ec81416_6656_1_101 (ec81416_6656_1_474 i)

private theorem ec81416_6656_1_482 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 838886920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838886920) ec81416_6656_1_101 (ec81416_6656_1_474 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 838886920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 838886920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 838886920) ec81416_6656_1_101 (ec81416_6656_1_474 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_6656_1_101 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 838886920) ec81416_6656_1_101 (ec81416_6656_1_474 i)

private theorem ec81416_6656_1_483 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6656_1_477 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6656_1_477 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_6656_1_477 i)

private theorem ec81416_6656_1_484 :
    ∀ (i k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_477 i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_477 i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_477 i) (Nat.add k l) (Bool.or s t) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_6656_1_477 i)

private theorem ec81416_6656_1_485 :
    ∀ (i k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_477 i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_477 i) (Nat.mul (Nat.succ n) k) s :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_6656_1_477 i)

private theorem ec81416_6656_1_486 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6656_1_477 i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6656_1_477 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_6656_1_477 i)

private theorem ec81416_6656_1_487 :
    ∀ (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6656_1_477 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6656_1_477 i) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_477 i) (Nat.add k l) Bool.true :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_6656_1_477 i)

private theorem ec81416_6656_1_489 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_6656_1_30 (ec81416_6656_1_488 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_6656_1_30 (ec81416_6656_1_488 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_6656_1_30 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec81416_6656_1_30 (ec81416_6656_1_488 i)

private theorem ec81416_6656_1_491 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_6656_1_30 (ec81416_6656_1_488 i) ec81416_6656_1_30 (ec81416_6656_1_488 i) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec81416_6656_1_30 (ec81416_6656_1_488 i)

private theorem ec81416_6656_1_492 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_6656_1_30 (ec81416_6656_1_488 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_6656_1_30 (ec81416_6656_1_488 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_6656_1_30 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec81416_6656_1_30 (ec81416_6656_1_488 i)

private theorem ec81416_6656_1_493 :
    ∀ (i : Nat), @LE.le Real Real.instLE (ec81416_6656_1_470 i) (ec81416_6656_1_399 i) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec81416_6656_1_399 i) (ec81416_6656_1_470 i) (ec81416_6656_1_400 i)

private theorem ec81416_6656_1_495 :
    ∀ (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec81416_6656_1_212 (ec81416_6656_1_447 i)) (ec81416_6656_1_447 i) Bool.false (nat_lit 1) (nat_lit 2) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec81416_6656_1_212 (ec81416_6656_1_447 i) Bool.false (nat_lit 1) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.div ec81416_6656_1_36 ec81416_6656_1_173 Bool.false (nat_lit 1) (nat_lit 1) Bool.false (nat_lit 2) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))

private theorem ec81416_6656_1_496 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_6656_1_50 (ec81416_6656_1_490 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_6656_1_50 (ec81416_6656_1_490 i) d t :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec81416_6656_1_50 (ec81416_6656_1_490 i)

private theorem ec81416_6656_1_498 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_6656_1_50 (ec81416_6656_1_490 i) ec81416_6656_1_50 (ec81416_6656_1_490 i) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec81416_6656_1_50 (ec81416_6656_1_490 i)

private theorem ec81416_6656_1_499 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_6656_1_50 (ec81416_6656_1_490 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_6656_1_50 (ec81416_6656_1_490 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_6656_1_50 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec81416_6656_1_50 (ec81416_6656_1_490 i)

private theorem ec81416_6656_1_500 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_6656_1_50 (ec81416_6656_1_490 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_6656_1_50 (ec81416_6656_1_490 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_6656_1_50 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec81416_6656_1_50 (ec81416_6656_1_490 i)

private theorem ec81416_6656_1_504 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83886200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886200) ec81416_6656_1_95 (ec81416_6656_1_503 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83886200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83886200) ec81416_6656_1_95 (ec81416_6656_1_503 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_6656_1_95 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 83886200) ec81416_6656_1_95 (ec81416_6656_1_503 i)

private theorem ec81416_6656_1_505 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83886200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886200) ec81416_6656_1_95 (ec81416_6656_1_503 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83886200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83886200) ec81416_6656_1_95 (ec81416_6656_1_503 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_6656_1_95 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 83886200) ec81416_6656_1_95 (ec81416_6656_1_503 i)

private theorem ec81416_6656_1_506 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83886200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886200) ec81416_6656_1_95 (ec81416_6656_1_503 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83886200) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886200) ec81416_6656_1_95 (ec81416_6656_1_503 i) d t :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 83886200) ec81416_6656_1_95 (ec81416_6656_1_503 i)

private theorem ec81416_6656_1_507 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886200) ec81416_6656_1_95 (ec81416_6656_1_503 i) ec81416_6656_1_95 (ec81416_6656_1_503 i) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 83886200) ec81416_6656_1_95 (ec81416_6656_1_503 i)

private theorem ec81416_6656_1_509 :
    ∀ (i k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_508 i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_508 i) (Nat.mul (Nat.succ n) k) s :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_6656_1_508 i)

private theorem ec81416_6656_1_510 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6656_1_508 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6656_1_508 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_6656_1_508 i)

private theorem ec81416_6656_1_511 :
    ∀ (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6656_1_508 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6656_1_508 i) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_508 i) (Nat.add k l) Bool.true :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_6656_1_508 i)

private theorem ec81416_6656_1_512 :
    ∀ (i k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_508 i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_508 i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_508 i) (Nat.add k l) (Bool.or s t) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_6656_1_508 i)

private theorem ec81416_6656_1_513 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6656_1_508 i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6656_1_508 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_6656_1_508 i)

private theorem ec81416_6656_1_514 :
    ∀ (i n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6656_1_508 i) ec81416_6656_1_36 ec81416_6656_1_111 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6656_1_508 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec81416_6656_1_36) (Nat.mul n ec81416_6656_1_111) :=
  fun (i : Nat) ↦ ec81416_6656_1_513 i ec81416_6656_1_36 ec81416_6656_1_111

private theorem ec81416_6656_1_516 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6656_1_5 (ec81416_6656_1_387 K ec_h0 ec_h1 Q C) i → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec81416_6656_1_312 K ec_h0 ec_h1 Q C) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6656_1_6 i)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6656_1_5 (ec81416_6656_1_387 K ec_h0 ec_h1 Q C) i) ↦ ec81416_6656_1_435 K ec_h0 ec_h1 Q C (nat_lit 2) (ec81416_6656_1_6 i) (@id (ec81416_6656_1_323 K ec_h0 ec_h1 Q C (ec81416_6656_1_6 i)) (@OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.here Nat ec81416_6656_1_5 (ec81416_6656_1_327 K ec_h0 ec_h1 Q C) (ec81416_6656_1_334 K ec_h0 ec_h1 Q C) i genericMarker.1.2.1.1.1.1))

private theorem ec81416_6656_1_517 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838886920) ec81416_6656_1_101 (ec81416_6656_1_474 i) ec81416_6656_1_51 ec81416_6656_1_258 :=
  fun (i : Nat) ↦ ec81416_6656_1_480 i ec81416_6656_1_51 (ec81416_6656_1_463 i) ec81416_6656_1_258 (ec81416_6656_1_479 i)

private theorem ec81416_6656_1_518 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6656_1_5 (ec81416_6656_1_387 K ec_h0 ec_h1 Q C) i → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec81416_6656_1_312 K ec_h0 ec_h1 Q C) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6656_1_401 i)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6656_1_5 (ec81416_6656_1_387 K ec_h0 ec_h1 Q C) i) ↦ ec81416_6656_1_435 K ec_h0 ec_h1 Q C (nat_lit 1) (ec81416_6656_1_401 i) (ec81416_6656_1_516 K ec_h0 ec_h1 Q C i genericMarker)

private theorem ec81416_6656_1_519 :
    ∀ (i : Nat), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_6656_1_399 i) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_6656_1_470 i) (ec81416_6656_1_399 i) ((ec81416_6656_1_453 i).1 (ec81416_6656_1_416 i)) (ec81416_6656_1_493 i)

private theorem ec81416_6656_1_521 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6656_1_5 (ec81416_6656_1_387 K ec_h0 ec_h1 Q C) i → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_6656_1_401 i) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6656_1_5 (ec81416_6656_1_387 K ec_h0 ec_h1 Q C) i) ↦ ec81416_6656_1_433 K ec_h0 ec_h1 Q C (ec81416_6656_1_401 i) (ec81416_6656_1_442 K ec_h0 ec_h1 Q C) (ec81416_6656_1_426 K ec_h0 ec_h1 Q C (nat_lit 2) (ec81416_6656_1_401 i) (ec81416_6656_1_516 K ec_h0 ec_h1 Q C i genericMarker))

private theorem ec81416_6656_1_522 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_6656_1_30 (ec81416_6656_1_488 i) ec81416_6656_1_1 (ec81416_6656_1_465 i) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec81416_6656_1_30 (ec81416_6656_1_488 i) ec81416_6656_1_1 (ec81416_6656_1_447 i) (ec81416_6656_1_465 i) (ec81416_6656_1_491 i)

private theorem ec81416_6656_1_524 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838886920) ec81416_6656_1_101 (ec81416_6656_1_474 i) ec81416_6656_1_28 ec81416_6656_1_188 :=
  fun (i : Nat) ↦ ec81416_6656_1_480 i ec81416_6656_1_28 ec81416_6656_1_181 ec81416_6656_1_188 (ec81416_6656_1_517 i)

private theorem ec81416_6656_1_525 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_6656_1_50 (ec81416_6656_1_490 i) ec81416_6656_1_30 (ec81416_6656_1_475 i) :=
  fun (i : Nat) ↦ ec81416_6656_1_496 i ec81416_6656_1_30 (ec81416_6656_1_399 i) (ec81416_6656_1_475 i) (ec81416_6656_1_498 i)

private theorem ec81416_6656_1_527 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6656_1_5 (ec81416_6656_1_387 K ec_h0 ec_h1 Q C) i → @LT.lt Real Real.instLT (ec81416_6656_1_312 K ec_h0 ec_h1 Q C) (ec81416_6656_1_454 i) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6656_1_5 (ec81416_6656_1_387 K ec_h0 ec_h1 Q C) i) ↦ ec81416_6656_1_426 K ec_h0 ec_h1 Q C (nat_lit 0) (ec81416_6656_1_454 i) (ec81416_6656_1_435 K ec_h0 ec_h1 Q C (nat_lit 0) (ec81416_6656_1_429 i) (ec81416_6656_1_518 K ec_h0 ec_h1 Q C i genericMarker))

private theorem ec81416_6656_1_529 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838886920) ec81416_6656_1_101 (ec81416_6656_1_474 i) ec81416_6656_1_3 ec81416_6656_1_120 :=
  fun (i : Nat) ↦ ec81416_6656_1_480 i ec81416_6656_1_3 ec81416_6656_1_65 ec81416_6656_1_120 (ec81416_6656_1_524 i)

private theorem ec81416_6656_1_530 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886200) ec81416_6656_1_95 (ec81416_6656_1_503 i) ec81416_6656_1_59 (ec81416_6656_1_501 i) :=
  fun (i : Nat) ↦ ec81416_6656_1_506 i ec81416_6656_1_59 ec81416_6656_1_20 (ec81416_6656_1_501 i) (ec81416_6656_1_507 i)

private theorem ec81416_6656_1_532 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6656_1_5 (ec81416_6656_1_387 K ec_h0 ec_h1 Q C) i → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6656_1_447 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6656_1_429 i)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6656_1_5 (ec81416_6656_1_387 K ec_h0 ec_h1 Q C) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec81416_6656_1_447 i) (ec81416_6656_1_429 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec81416_6656_1_414 i) (ec81416_6656_1_401 i) ((ec81416_6656_1_417 i).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_6656_1_401 i) (ec81416_6656_1_521 K ec_h0 ec_h1 Q C i genericMarker))))

private theorem ec81416_6656_1_534 :
    ∀ (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 838886920) ec81416_6656_1_101 (ec81416_6656_1_474 i)) ec81416_6656_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_6656_1_101 (nat_lit 1)) :=
  fun (i : Nat) ↦ ec81416_6656_1_482 i (nat_lit 1) ec81416_6656_1_36 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 838886920)) (ec81416_6656_1_529 i)

private theorem ec81416_6656_1_535 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_6656_1_50 (ec81416_6656_1_490 i) ec81416_6656_1_1 (ec81416_6656_1_458 i) :=
  fun (i : Nat) ↦ ec81416_6656_1_496 i ec81416_6656_1_1 (ec81416_6656_1_424 i) (ec81416_6656_1_458 i) (ec81416_6656_1_525 i)

private theorem ec81416_6656_1_540 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886200) ec81416_6656_1_95 (ec81416_6656_1_503 i) ec81416_6656_1_25 (ec81416_6656_1_473 i) :=
  fun (i : Nat) ↦ ec81416_6656_1_506 i ec81416_6656_1_25 (ec81416_6656_1_457 i) (ec81416_6656_1_473 i) (ec81416_6656_1_530 i)

private theorem ec81416_6656_1_543 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6656_1_5 (ec81416_6656_1_387 K ec_h0 ec_h1 Q C) i → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_6656_1_447 i) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6656_1_5 (ec81416_6656_1_387 K ec_h0 ec_h1 Q C) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_6656_1_429 i) (ec81416_6656_1_447 i) (ec81416_6656_1_433 K ec_h0 ec_h1 Q C (ec81416_6656_1_429 i) (ec81416_6656_1_442 K ec_h0 ec_h1 Q C) (ec81416_6656_1_426 K ec_h0 ec_h1 Q C (nat_lit 1) (ec81416_6656_1_429 i) (ec81416_6656_1_518 K ec_h0 ec_h1 Q C i genericMarker))) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec81416_6656_1_401 i) (ec81416_6656_1_414 i) (ec81416_6656_1_422 i) (ec81416_6656_1_521 K ec_h0 ec_h1 Q C i genericMarker))

private theorem ec81416_6656_1_546 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886200) ec81416_6656_1_95 (ec81416_6656_1_503 i) ec81416_6656_1_0 ec81416_6656_1_130 :=
  fun (i : Nat) ↦ ec81416_6656_1_506 i ec81416_6656_1_0 (ec81416_6656_1_463 i) ec81416_6656_1_130 (ec81416_6656_1_540 i)

private theorem ec81416_6656_1_547 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973534829781264767890220646400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307674973534829781264767890220646400) ec81416_6656_1_222 (ec81416_6656_1_545 K ec_h0 ec_h1 Q C i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973534829781264767890220646400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8307674973534829781264767890220646400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8307674973534829781264767890220646400) ec81416_6656_1_222 (ec81416_6656_1_545 K ec_h0 ec_h1 Q C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_6656_1_222 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8307674973534829781264767890220646400) ec81416_6656_1_222 (ec81416_6656_1_545 K ec_h0 ec_h1 Q C i)

private theorem ec81416_6656_1_548 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307674973534829781264767890220646400) ec81416_6656_1_222 (ec81416_6656_1_545 K ec_h0 ec_h1 Q C i) ec81416_6656_1_222 (ec81416_6656_1_545 K ec_h0 ec_h1 Q C i) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8307674973534829781264767890220646400) ec81416_6656_1_222 (ec81416_6656_1_545 K ec_h0 ec_h1 Q C i)

private theorem ec81416_6656_1_549 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973534829781264767890220646400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307674973534829781264767890220646400) ec81416_6656_1_222 (ec81416_6656_1_545 K ec_h0 ec_h1 Q C i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973534829781264767890220646400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8307674973534829781264767890220646400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8307674973534829781264767890220646400) ec81416_6656_1_222 (ec81416_6656_1_545 K ec_h0 ec_h1 Q C i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_6656_1_222 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8307674973534829781264767890220646400) ec81416_6656_1_222 (ec81416_6656_1_545 K ec_h0 ec_h1 Q C i)

private theorem ec81416_6656_1_550 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973534829781264767890220646400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307674973534829781264767890220646400) ec81416_6656_1_222 (ec81416_6656_1_545 K ec_h0 ec_h1 Q C i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973534829781264767890220646400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8307674973534829781264767890220646400) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307674973534829781264767890220646400) ec81416_6656_1_222 (ec81416_6656_1_545 K ec_h0 ec_h1 Q C i) d t :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8307674973534829781264767890220646400) ec81416_6656_1_222 (ec81416_6656_1_545 K ec_h0 ec_h1 Q C i)

private theorem ec81416_6656_1_552 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (Nat.add k l) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i)

private theorem ec81416_6656_1_553 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i)

private theorem ec81416_6656_1_554 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) (x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i)

private theorem ec81416_6656_1_555 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (Nat.mul (Nat.succ n) k) s :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i)

private theorem ec81416_6656_1_556 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i)

private theorem ec81416_6656_1_557 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (Nat.add k l) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i)

private theorem ec81416_6656_1_558 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (Nat.add k l) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i)

private theorem ec81416_6656_1_559 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (Nat.add k l) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i)

private theorem ec81416_6656_1_560 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (Nat.add k l) (Bool.or s t) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i)

private theorem ec81416_6656_1_561 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i)

private theorem ec81416_6656_1_562 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) ec81416_6656_1_36 ec81416_6656_1_232 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec81416_6656_1_36) (Nat.mul n ec81416_6656_1_232) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) ec81416_6656_1_36 ec81416_6656_1_232

private theorem ec81416_6656_1_563 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6656_1_5 (ec81416_6656_1_387 K ec_h0 ec_h1 Q C) i → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6656_1_456 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6656_1_447 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 2))) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6656_1_5 (ec81416_6656_1_387 K ec_h0 ec_h1 Q C) i) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec81416_6656_1_456 i) (ec81416_6656_1_447 i) Bool.false (nat_lit 1) (nat_lit 2) (ec81416_6656_1_495 i) ((by decide +kernel))).1 (ec81416_6656_1_543 K ec_h0 ec_h1 Q C i genericMarker)

private theorem ec81416_6656_1_564 :
    ∀ (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83886200) ec81416_6656_1_95 (ec81416_6656_1_503 i)) ec81416_6656_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_6656_1_95 (nat_lit 1)) :=
  fun (i : Nat) ↦ ec81416_6656_1_504 i (nat_lit 1) ec81416_6656_1_36 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83886200)) (ec81416_6656_1_546 i)

private theorem ec81416_6656_1_565 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8307674973534829781264767890220646400) ec81416_6656_1_222 (ec81416_6656_1_545 K ec_h0 ec_h1 Q C i)) (ec81416_6656_1_456 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_6656_1_222 ec81416_6656_1_219) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ ec81416_6656_1_549 K ec_h0 ec_h1 Q C i ec81416_6656_1_219 (ec81416_6656_1_456 i) (ec81416_6656_1_544 K ec_h0 ec_h1 Q C i) (ec81416_6656_1_548 K ec_h0 ec_h1 Q C i)

private theorem ec81416_6656_1_566 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307674973534829781264767890220646400) ec81416_6656_1_222 (ec81416_6656_1_545 K ec_h0 ec_h1 Q C i) ec81416_6656_1_219 (ec81416_6656_1_544 K ec_h0 ec_h1 Q C i) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ ec81416_6656_1_550 K ec_h0 ec_h1 Q C i ec81416_6656_1_219 (ec81416_6656_1_456 i) (ec81416_6656_1_544 K ec_h0 ec_h1 Q C i) (ec81416_6656_1_548 K ec_h0 ec_h1 Q C i)

private theorem ec81416_6656_1_567 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6656_1_5 (ec81416_6656_1_387 K ec_h0 ec_h1 Q C) i → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_6656_1_456 i) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6656_1_5 (ec81416_6656_1_387 K ec_h0 ec_h1 Q C) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec81416_6656_1_30 (ec81416_6656_1_488 i) (Nat.add ec81416_6656_1_116 ec81416_6656_1_174) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_6656_1_456 i) (nat_lit 0) (ec81416_6656_1_38 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec81416_6656_1_494 i)) (ec81416_6656_1_492 i (nat_lit 1) (ec81416_6656_1_456 i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec81416_6656_1_522 i)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_6656_1_494 i) ec81416_6656_1_116 ec81416_6656_1_174 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_6656_1_494 i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_6656_1_447 i) (nat_lit 0) ec81416_6656_1_92 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_6656_1_494 i)) (ec81416_6656_1_489 i ec81416_6656_1_1 (ec81416_6656_1_447 i) (ec81416_6656_1_465 i) (ec81416_6656_1_491 i)) (ec81416_6656_1_543 K ec_h0 ec_h1 Q C i genericMarker)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_6656_1_494 i) (ec81416_6656_1_447 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec81416_6656_1_456 i)) ec81416_6656_1_90 ec81416_6656_1_99 (ec81416_6656_1_492 i ec81416_6656_1_1 (ec81416_6656_1_447 i) (ec81416_6656_1_465 i) (ec81416_6656_1_491 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_6656_1_494 i) (ec81416_6656_1_456 i) ec81416_6656_1_53 (nat_lit 2) (ec81416_6656_1_489 i (nat_lit 1) (ec81416_6656_1_456 i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec81416_6656_1_522 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec81416_6656_1_456 i) (ec81416_6656_1_447 i) Bool.false (nat_lit 1) (nat_lit 1) (ec81416_6656_1_495 i))))

private theorem ec81416_6656_1_568 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307674973534829781264767890220646400) ec81416_6656_1_222 (ec81416_6656_1_545 K ec_h0 ec_h1 Q C i) ec81416_6656_1_215 (ec81416_6656_1_542 K ec_h0 ec_h1 Q C i) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ ec81416_6656_1_550 K ec_h0 ec_h1 Q C i ec81416_6656_1_215 (ec81416_6656_1_476 i) (ec81416_6656_1_542 K ec_h0 ec_h1 Q C i) (ec81416_6656_1_566 K ec_h0 ec_h1 Q C i)

private theorem ec81416_6656_1_569 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307674973534829781264767890220646400) ec81416_6656_1_222 (ec81416_6656_1_545 K ec_h0 ec_h1 Q C i) ec81416_6656_1_211 (ec81416_6656_1_541 K ec_h0 ec_h1 Q C i) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ ec81416_6656_1_550 K ec_h0 ec_h1 Q C i ec81416_6656_1_211 ec81416_6656_1_20 (ec81416_6656_1_541 K ec_h0 ec_h1 Q C i) (ec81416_6656_1_568 K ec_h0 ec_h1 Q C i)

private theorem ec81416_6656_1_570 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307674973534829781264767890220646400) ec81416_6656_1_222 (ec81416_6656_1_545 K ec_h0 ec_h1 Q C i) ec81416_6656_1_205 (ec81416_6656_1_539 K ec_h0 ec_h1 Q C i) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ ec81416_6656_1_550 K ec_h0 ec_h1 Q C i ec81416_6656_1_205 (ec81416_6656_1_457 i) (ec81416_6656_1_539 K ec_h0 ec_h1 Q C i) (ec81416_6656_1_569 K ec_h0 ec_h1 Q C i)

private theorem ec81416_6656_1_571 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307674973534829781264767890220646400) ec81416_6656_1_222 (ec81416_6656_1_545 K ec_h0 ec_h1 Q C i) ec81416_6656_1_201 (ec81416_6656_1_538 K ec_h0 ec_h1 Q C i) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ ec81416_6656_1_550 K ec_h0 ec_h1 Q C i ec81416_6656_1_201 ec81416_6656_1_19 (ec81416_6656_1_538 K ec_h0 ec_h1 Q C i) (ec81416_6656_1_570 K ec_h0 ec_h1 Q C i)

private theorem ec81416_6656_1_572 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307674973534829781264767890220646400) ec81416_6656_1_222 (ec81416_6656_1_545 K ec_h0 ec_h1 Q C i) ec81416_6656_1_197 (ec81416_6656_1_537 K ec_h0 ec_h1 Q C i) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ ec81416_6656_1_550 K ec_h0 ec_h1 Q C i ec81416_6656_1_197 (ec81416_6656_1_463 i) (ec81416_6656_1_537 K ec_h0 ec_h1 Q C i) (ec81416_6656_1_571 K ec_h0 ec_h1 Q C i)

private theorem ec81416_6656_1_573 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307674973534829781264767890220646400) ec81416_6656_1_222 (ec81416_6656_1_545 K ec_h0 ec_h1 Q C i) ec81416_6656_1_192 (ec81416_6656_1_536 K ec_h0 ec_h1 Q C i) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ ec81416_6656_1_550 K ec_h0 ec_h1 Q C i ec81416_6656_1_192 (ec81416_6656_1_404 K ec_h0 ec_h1 Q) (ec81416_6656_1_536 K ec_h0 ec_h1 Q C i) (ec81416_6656_1_572 K ec_h0 ec_h1 Q C i)

private theorem ec81416_6656_1_574 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307674973534829781264767890220646400) ec81416_6656_1_222 (ec81416_6656_1_545 K ec_h0 ec_h1 Q C i) ec81416_6656_1_185 (ec81416_6656_1_533 K ec_h0 ec_h1 Q C i) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ ec81416_6656_1_550 K ec_h0 ec_h1 Q C i ec81416_6656_1_185 (ec81416_6656_1_466 K ec_h0 ec_h1 Q i) (ec81416_6656_1_533 K ec_h0 ec_h1 Q C i) (ec81416_6656_1_573 K ec_h0 ec_h1 Q C i)

private theorem ec81416_6656_1_575 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307674973534829781264767890220646400) ec81416_6656_1_222 (ec81416_6656_1_545 K ec_h0 ec_h1 Q C i) ec81416_6656_1_182 (ec81416_6656_1_531 K ec_h0 ec_h1 Q C i) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ ec81416_6656_1_550 K ec_h0 ec_h1 Q C i ec81416_6656_1_182 (ec81416_6656_1_444 i) (ec81416_6656_1_531 K ec_h0 ec_h1 Q C i) (ec81416_6656_1_574 K ec_h0 ec_h1 Q C i)

private theorem ec81416_6656_1_576 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307674973534829781264767890220646400) ec81416_6656_1_222 (ec81416_6656_1_545 K ec_h0 ec_h1 Q C i) ec81416_6656_1_177 (ec81416_6656_1_528 K ec_h0 ec_h1 Q C i) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ ec81416_6656_1_550 K ec_h0 ec_h1 Q C i ec81416_6656_1_177 (ec81416_6656_1_467 K ec_h0 ec_h1 Q C i) (ec81416_6656_1_528 K ec_h0 ec_h1 Q C i) (ec81416_6656_1_575 K ec_h0 ec_h1 Q C i)

private theorem ec81416_6656_1_577 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307674973534829781264767890220646400) ec81416_6656_1_222 (ec81416_6656_1_545 K ec_h0 ec_h1 Q C i) ec81416_6656_1_165 (ec81416_6656_1_526 K ec_h0 ec_h1 Q C i) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ ec81416_6656_1_550 K ec_h0 ec_h1 Q C i ec81416_6656_1_165 (ec81416_6656_1_454 i) (ec81416_6656_1_526 K ec_h0 ec_h1 Q C i) (ec81416_6656_1_576 K ec_h0 ec_h1 Q C i)

private theorem ec81416_6656_1_578 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307674973534829781264767890220646400) ec81416_6656_1_222 (ec81416_6656_1_545 K ec_h0 ec_h1 Q C i) ec81416_6656_1_156 (ec81416_6656_1_523 K ec_h0 ec_h1 Q C i) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ ec81416_6656_1_550 K ec_h0 ec_h1 Q C i ec81416_6656_1_156 (ec81416_6656_1_437 K ec_h0 ec_h1 Q C) (ec81416_6656_1_523 K ec_h0 ec_h1 Q C i) (ec81416_6656_1_577 K ec_h0 ec_h1 Q C i)

private theorem ec81416_6656_1_579 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8307674973534829781264767890220646400) ec81416_6656_1_222 (ec81416_6656_1_545 K ec_h0 ec_h1 Q C i)) (ec81416_6656_1_431 K ec_h0 ec_h1 Q C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_6656_1_222 ec81416_6656_1_136) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ ec81416_6656_1_549 K ec_h0 ec_h1 Q C i ec81416_6656_1_136 (ec81416_6656_1_431 K ec_h0 ec_h1 Q C) (ec81416_6656_1_520 K ec_h0 ec_h1 Q C i) (ec81416_6656_1_578 K ec_h0 ec_h1 Q C i)

private theorem ec81416_6656_1_580 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307674973534829781264767890220646400) ec81416_6656_1_222 (ec81416_6656_1_545 K ec_h0 ec_h1 Q C i) ec81416_6656_1_136 (ec81416_6656_1_520 K ec_h0 ec_h1 Q C i) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ ec81416_6656_1_550 K ec_h0 ec_h1 Q C i ec81416_6656_1_136 (ec81416_6656_1_431 K ec_h0 ec_h1 Q C) (ec81416_6656_1_520 K ec_h0 ec_h1 Q C i) (ec81416_6656_1_578 K ec_h0 ec_h1 Q C i)

private theorem ec81416_6656_1_581 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307674973534829781264767890220646400) ec81416_6656_1_222 (ec81416_6656_1_545 K ec_h0 ec_h1 Q C i) ec81416_6656_1_128 (ec81416_6656_1_515 K ec_h0 ec_h1 Q C i) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ ec81416_6656_1_550 K ec_h0 ec_h1 Q C i ec81416_6656_1_128 (ec81416_6656_1_481 K ec_h0 ec_h1 Q i) (ec81416_6656_1_515 K ec_h0 ec_h1 Q C i) (ec81416_6656_1_580 K ec_h0 ec_h1 Q C i)

private theorem ec81416_6656_1_582 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307674973534829781264767890220646400) ec81416_6656_1_222 (ec81416_6656_1_545 K ec_h0 ec_h1 Q C i) ec81416_6656_1_87 (ec81416_6656_1_502 K ec_h0 ec_h1 Q C i) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ ec81416_6656_1_550 K ec_h0 ec_h1 Q C i ec81416_6656_1_87 (ec81416_6656_1_430 C i) (ec81416_6656_1_502 K ec_h0 ec_h1 Q C i) (ec81416_6656_1_581 K ec_h0 ec_h1 Q C i)

private theorem ec81416_6656_1_583 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307674973534829781264767890220646400) ec81416_6656_1_222 (ec81416_6656_1_545 K ec_h0 ec_h1 Q C i) ec81416_6656_1_52 (ec81416_6656_1_472 K ec_h0 ec_h1 Q i) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ ec81416_6656_1_550 K ec_h0 ec_h1 Q C i ec81416_6656_1_52 (ec81416_6656_1_460 K ec_h0 ec_h1 Q C i) (ec81416_6656_1_472 K ec_h0 ec_h1 Q i) (ec81416_6656_1_582 K ec_h0 ec_h1 Q C i)

private theorem ec81416_6656_1_584 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307674973534829781264767890220646400) ec81416_6656_1_222 (ec81416_6656_1_545 K ec_h0 ec_h1 Q C i) ec81416_6656_1_31 ec81416_6656_1_218 :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ ec81416_6656_1_550 K ec_h0 ec_h1 Q C i ec81416_6656_1_31 (ec81416_6656_1_459 K ec_h0 ec_h1 Q i) ec81416_6656_1_218 (ec81416_6656_1_583 K ec_h0 ec_h1 Q C i)

private theorem ec81416_6656_1_585 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307674973534829781264767890220646400) ec81416_6656_1_222 (ec81416_6656_1_545 K ec_h0 ec_h1 Q C i) ec81416_6656_1_12 ec81416_6656_1_131 :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ ec81416_6656_1_550 K ec_h0 ec_h1 Q C i ec81416_6656_1_12 ec81416_6656_1_181 ec81416_6656_1_131 (ec81416_6656_1_584 K ec_h0 ec_h1 Q C i)

private theorem ec81416_6656_1_586 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8307674973534829781264767890220646400) ec81416_6656_1_222 (ec81416_6656_1_545 K ec_h0 ec_h1 Q C i)) ec81416_6656_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_6656_1_222 (nat_lit 1)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ ec81416_6656_1_549 K ec_h0 ec_h1 Q C i (nat_lit 1) ec81416_6656_1_36 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8307674973534829781264767890220646400)) (ec81416_6656_1_585 K ec_h0 ec_h1 Q C i)

private theorem ec81416_6656_1_587 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec81416_6656_1_36) (Nat.mul (nat_lit 1048576) ec81416_6656_1_232) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ ec81416_6656_1_562 K ec_h0 ec_h1 Q C i (nat_lit 1048576) (ec81416_6656_1_586 K ec_h0 ec_h1 Q C i)

private theorem ec81416_6656_1_588 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), @LT.lt Real Real.instLT (ec81416_6656_1_430 C i) (ec81416_6656_1_481 K ec_h0 ec_h1 Q i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (Nat.add ec81416_6656_1_253 ec81416_6656_1_256) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ ec81416_6656_1_558 K ec_h0 ec_h1 Q C i (ec81416_6656_1_430 C i) (ec81416_6656_1_481 K ec_h0 ec_h1 Q i) ec81416_6656_1_253 ec81416_6656_1_256 (ec81416_6656_1_547 K ec_h0 ec_h1 Q C i ec81416_6656_1_87 (ec81416_6656_1_430 C i) (ec81416_6656_1_502 K ec_h0 ec_h1 Q C i) (ec81416_6656_1_581 K ec_h0 ec_h1 Q C i)) (ec81416_6656_1_549 K ec_h0 ec_h1 Q C i ec81416_6656_1_128 (ec81416_6656_1_481 K ec_h0 ec_h1 Q i) (ec81416_6656_1_515 K ec_h0 ec_h1 Q C i) (ec81416_6656_1_580 K ec_h0 ec_h1 Q C i))

private theorem ec81416_6656_1_589 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (Nat.add ec81416_6656_1_282 ec81416_6656_1_245) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ ec81416_6656_1_557 K ec_h0 ec_h1 Q C i (ec81416_6656_1_466 K ec_h0 ec_h1 Q i) (ec81416_6656_1_459 K ec_h0 ec_h1 Q i) ec81416_6656_1_282 ec81416_6656_1_245 (ec81416_6656_1_547 K ec_h0 ec_h1 Q C i ec81416_6656_1_185 (ec81416_6656_1_466 K ec_h0 ec_h1 Q i) (ec81416_6656_1_533 K ec_h0 ec_h1 Q C i) (ec81416_6656_1_573 K ec_h0 ec_h1 Q C i)) (ec81416_6656_1_549 K ec_h0 ec_h1 Q C i ec81416_6656_1_31 (ec81416_6656_1_459 K ec_h0 ec_h1 Q i) ec81416_6656_1_218 (ec81416_6656_1_583 K ec_h0 ec_h1 Q C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Project.posLe (ec81416_6656_1_408 K ec_h0 ec_h1 Q) (ec81416_6656_1_421 i) (ec81416_6656_1_399 i) (ec81416_6656_1_466 K ec_h0 ec_h1 Q i) (ec81416_6656_1_459 K ec_h0 ec_h1 Q i) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec81416_6656_1_403 K ec_h0 ec_h1 Q (ec81416_6656_1_421 i)) (ec81416_6656_1_466 K ec_h0 ec_h1 Q i) (ec81416_6656_1_468 K ec_h0 ec_h1 Q i) (ec81416_6656_1_411 K ec_h0 ec_h1 Q (ec81416_6656_1_421 i) (ec81416_6656_1_405 K ec_h0 ec_h1 Q) (ec81416_6656_1_452 i) (ec81416_6656_1_468 K ec_h0 ec_h1 Q i) (ec81416_6656_1_406 K ec_h0 ec_h1 Q) (ec81416_6656_1_450 i) (ec81416_6656_1_410 K ec_h0 ec_h1 Q (ec81416_6656_1_452 i) (ec81416_6656_1_452 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec81416_6656_1_452 i)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec81416_6656_1_421 i) (ec81416_6656_1_408 K ec_h0 ec_h1 Q) (ec81416_6656_1_452 i) (ec81416_6656_1_405 K ec_h0 ec_h1 Q) (ec81416_6656_1_468 K ec_h0 ec_h1 Q i) (ec81416_6656_1_450 i) (ec81416_6656_1_406 K ec_h0 ec_h1 Q) (ec81416_6656_1_407 K ec_h0 ec_h1 Q (ec81416_6656_1_452 i) ec81416_6656_1_36 (ec81416_6656_1_452 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec81416_6656_1_452 i))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec81416_6656_1_403 K ec_h0 ec_h1 Q (ec81416_6656_1_399 i)) (ec81416_6656_1_459 K ec_h0 ec_h1 Q i) (ec81416_6656_1_462 K ec_h0 ec_h1 Q i) (ec81416_6656_1_411 K ec_h0 ec_h1 Q (ec81416_6656_1_399 i) (ec81416_6656_1_405 K ec_h0 ec_h1 Q) (ec81416_6656_1_418 i) (ec81416_6656_1_462 K ec_h0 ec_h1 Q i) (ec81416_6656_1_406 K ec_h0 ec_h1 Q) (ec81416_6656_1_415 i) (ec81416_6656_1_410 K ec_h0 ec_h1 Q (ec81416_6656_1_418 i) (ec81416_6656_1_418 i) (ec81416_6656_1_446 i))) (ec81416_6656_1_402 i (ec81416_6656_1_408 K ec_h0 ec_h1 Q) (ec81416_6656_1_418 i) (ec81416_6656_1_405 K ec_h0 ec_h1 Q) (ec81416_6656_1_462 K ec_h0 ec_h1 Q i) (ec81416_6656_1_415 i) (ec81416_6656_1_406 K ec_h0 ec_h1 Q) (ec81416_6656_1_407 K ec_h0 ec_h1 Q (ec81416_6656_1_418 i) ec81416_6656_1_36 (ec81416_6656_1_418 i) (ec81416_6656_1_448 i)))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c_pos K ec_h0 ec_h1 Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12) ec81416_6656_1_50 (ec81416_6656_1_490 i) (Nat.add ec81416_6656_1_193 ec81416_6656_1_180) (ec81416_6656_1_421 i) (ec81416_6656_1_399 i) (ec81416_6656_1_74 (nat_lit 1)) (ec81416_6656_1_62 ec81416_6656_1_30) (ec81416_6656_1_500 i (nat_lit 1) (ec81416_6656_1_421 i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec81416_6656_1_535 i)) (ec81416_6656_1_499 i ec81416_6656_1_30 (ec81416_6656_1_399 i) (ec81416_6656_1_475 i) (ec81416_6656_1_498 i)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_6656_1_497 i) ec81416_6656_1_193 ec81416_6656_1_180 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec81416_6656_1_497 i) (ec81416_6656_1_424 i) (ec81416_6656_1_399 i) ec81416_6656_1_109 ec81416_6656_1_141 (ec81416_6656_1_499 i ec81416_6656_1_1 (ec81416_6656_1_424 i) (ec81416_6656_1_458 i) (ec81416_6656_1_525 i)) (ec81416_6656_1_500 i ec81416_6656_1_30 (ec81416_6656_1_399 i) (ec81416_6656_1_475 i) (ec81416_6656_1_498 i)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.max_rules (ec81416_6656_1_399 i) ec81416_6656_1_37).2.2.2 (ec81416_6656_1_519 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_6656_1_497 i) (ec81416_6656_1_421 i) (ec81416_6656_1_424 i) ec81416_6656_1_86 ec81416_6656_1_123 (ec81416_6656_1_499 i (nat_lit 1) (ec81416_6656_1_421 i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec81416_6656_1_535 i)) (ec81416_6656_1_500 i ec81416_6656_1_1 (ec81416_6656_1_424 i) (ec81416_6656_1_458 i) (ec81416_6656_1_525 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_floor (ec81416_6656_1_399 i)).1))))

private theorem ec81416_6656_1_590 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (Nat.mul (Nat.succ (nat_lit 1717986918399)) ec81416_6656_1_309) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ ec81416_6656_1_555 K ec_h0 ec_h1 Q C i ec81416_6656_1_309 Bool.false (nat_lit 1717986918399) (ec81416_6656_1_589 K ec_h0 ec_h1 Q C i)

private theorem ec81416_6656_1_591 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) ec81416_6656_1_248 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (Nat.add ec81416_6656_1_314 ec81416_6656_1_248) (Bool.or Bool.false Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ ec81416_6656_1_560 K ec_h0 ec_h1 Q C i ec81416_6656_1_314 ec81416_6656_1_248 Bool.false Bool.true (ec81416_6656_1_590 K ec_h0 ec_h1 Q C i)

private theorem ec81416_6656_1_592 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6656_1_5 (ec81416_6656_1_387 K ec_h0 ec_h1 Q C) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (Nat.add ec81416_6656_1_291 ec81416_6656_1_330) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6656_1_5 (ec81416_6656_1_387 K ec_h0 ec_h1 Q C) i) ↦ ec81416_6656_1_558 K ec_h0 ec_h1 Q C i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec81416_6656_1_463 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_6656_1_456 i) ec81416_6656_1_76) ec81416_6656_1_291 ec81416_6656_1_330 (ec81416_6656_1_553 K ec_h0 ec_h1 Q C i (ec81416_6656_1_463 i) ec81416_6656_1_288 (nat_lit 65536) (ec81416_6656_1_547 K ec_h0 ec_h1 Q C i ec81416_6656_1_197 (ec81416_6656_1_463 i) (ec81416_6656_1_537 K ec_h0 ec_h1 Q C i) (ec81416_6656_1_571 K ec_h0 ec_h1 Q C i))) (ec81416_6656_1_556 K ec_h0 ec_h1 Q C i (ec81416_6656_1_456 i) ec81416_6656_1_76 ec81416_6656_1_299 ec81416_6656_1_236 (ec81416_6656_1_565 K ec_h0 ec_h1 Q C i) (ec81416_6656_1_587 K ec_h0 ec_h1 Q C i)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec81416_6656_1_456 i)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_6656_1_456 i) (ec81416_6656_1_567 K ec_h0 ec_h1 Q C i genericMarker)))

private theorem ec81416_6656_1_593 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6656_1_5 (ec81416_6656_1_387 K ec_h0 ec_h1 Q C) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (Nat.mul (Nat.succ (nat_lit 1638424)) ec81416_6656_1_369) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6656_1_5 (ec81416_6656_1_387 K ec_h0 ec_h1 Q C) i) ↦ ec81416_6656_1_555 K ec_h0 ec_h1 Q C i ec81416_6656_1_369 Bool.true (nat_lit 1638424) (ec81416_6656_1_592 K ec_h0 ec_h1 Q C i genericMarker)

private theorem ec81416_6656_1_594 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_6656_1_459 K ec_h0 ec_h1 Q i) (ec81416_6656_1_460 K ec_h0 ec_h1 Q C i))) (Nat.add ec81416_6656_1_244 ec81416_6656_1_251) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ ec81416_6656_1_561 K ec_h0 ec_h1 Q C i (ec81416_6656_1_459 K ec_h0 ec_h1 Q i) (ec81416_6656_1_460 K ec_h0 ec_h1 Q C i) ec81416_6656_1_244 ec81416_6656_1_251 (ec81416_6656_1_547 K ec_h0 ec_h1 Q C i ec81416_6656_1_31 (ec81416_6656_1_459 K ec_h0 ec_h1 Q i) ec81416_6656_1_218 (ec81416_6656_1_583 K ec_h0 ec_h1 Q C i)) (ec81416_6656_1_547 K ec_h0 ec_h1 Q C i ec81416_6656_1_52 (ec81416_6656_1_460 K ec_h0 ec_h1 Q C i) (ec81416_6656_1_472 K ec_h0 ec_h1 Q i) (ec81416_6656_1_582 K ec_h0 ec_h1 Q C i))

private theorem ec81416_6656_1_595 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6656_1_5 (ec81416_6656_1_387 K ec_h0 ec_h1 Q C) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) ec81416_6656_1_332 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (Nat.add ec81416_6656_1_370 ec81416_6656_1_332) (Bool.or Bool.true Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6656_1_5 (ec81416_6656_1_387 K ec_h0 ec_h1 Q C) i) ↦ ec81416_6656_1_560 K ec_h0 ec_h1 Q C i ec81416_6656_1_370 ec81416_6656_1_332 Bool.true Bool.true (ec81416_6656_1_593 K ec_h0 ec_h1 Q C i genericMarker)

private theorem ec81416_6656_1_596 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), @Eq Real (ec81416_6656_1_481 K ec_h0 ec_h1 Q i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_6656_1_466 K ec_h0 ec_h1 Q i) (ec81416_6656_1_404 K ec_h0 ec_h1 Q)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (Nat.add ec81416_6656_1_257 ec81416_6656_1_336) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ ec81416_6656_1_552 K ec_h0 ec_h1 Q C i (ec81416_6656_1_481 K ec_h0 ec_h1 Q i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_6656_1_466 K ec_h0 ec_h1 Q i) (ec81416_6656_1_404 K ec_h0 ec_h1 Q)) ec81416_6656_1_257 ec81416_6656_1_336 (ec81416_6656_1_547 K ec_h0 ec_h1 Q C i ec81416_6656_1_128 (ec81416_6656_1_481 K ec_h0 ec_h1 Q i) (ec81416_6656_1_515 K ec_h0 ec_h1 Q C i) (ec81416_6656_1_580 K ec_h0 ec_h1 Q C i)) (ec81416_6656_1_556 K ec_h0 ec_h1 Q C i (ec81416_6656_1_466 K ec_h0 ec_h1 Q i) (ec81416_6656_1_404 K ec_h0 ec_h1 Q) ec81416_6656_1_283 ec81416_6656_1_284 (ec81416_6656_1_549 K ec_h0 ec_h1 Q C i ec81416_6656_1_185 (ec81416_6656_1_466 K ec_h0 ec_h1 Q i) (ec81416_6656_1_533 K ec_h0 ec_h1 Q C i) (ec81416_6656_1_573 K ec_h0 ec_h1 Q C i)) (ec81416_6656_1_549 K ec_h0 ec_h1 Q C i ec81416_6656_1_192 (ec81416_6656_1_404 K ec_h0 ec_h1 Q) (ec81416_6656_1_536 K ec_h0 ec_h1 Q C i) (ec81416_6656_1_572 K ec_h0 ec_h1 Q C i)))

private theorem ec81416_6656_1_597 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (Nat.add ec81416_6656_1_257 ec81416_6656_1_336) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ ec81416_6656_1_596 K ec_h0 ec_h1 Q C i (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec81416_6656_1_466 K ec_h0 ec_h1 Q i) (ec81416_6656_1_404 K ec_h0 ec_h1 Q))

private theorem ec81416_6656_1_598 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (ec81416_6656_1_430 C i) ec81416_6656_1_254 → @Eq Real (ec81416_6656_1_430 C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_6656_1_459 K ec_h0 ec_h1 Q i) (ec81416_6656_1_460 K ec_h0 ec_h1 Q C i)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (Nat.add ec81416_6656_1_305 ec81416_6656_1_254) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ ec81416_6656_1_559 K ec_h0 ec_h1 Q C i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_6656_1_459 K ec_h0 ec_h1 Q i) (ec81416_6656_1_460 K ec_h0 ec_h1 Q C i)) (ec81416_6656_1_430 C i) ec81416_6656_1_305 ec81416_6656_1_254 (ec81416_6656_1_594 K ec_h0 ec_h1 Q C i)

private theorem ec81416_6656_1_599 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (Nat.mul (Nat.succ (nat_lit 1717986918399)) ec81416_6656_1_367) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ ec81416_6656_1_555 K ec_h0 ec_h1 Q C i ec81416_6656_1_367 Bool.false (nat_lit 1717986918399) (ec81416_6656_1_597 K ec_h0 ec_h1 Q C i)

private theorem ec81416_6656_1_600 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_6656_1_460 K ec_h0 ec_h1 Q C i) ec81416_6656_1_76) (Nat.add ec81416_6656_1_249 ec81416_6656_1_236) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ ec81416_6656_1_556 K ec_h0 ec_h1 Q C i (ec81416_6656_1_460 K ec_h0 ec_h1 Q C i) ec81416_6656_1_76 ec81416_6656_1_249 ec81416_6656_1_236 (ec81416_6656_1_549 K ec_h0 ec_h1 Q C i ec81416_6656_1_52 (ec81416_6656_1_460 K ec_h0 ec_h1 Q C i) (ec81416_6656_1_472 K ec_h0 ec_h1 Q i) (ec81416_6656_1_582 K ec_h0 ec_h1 Q C i)) (ec81416_6656_1_587 K ec_h0 ec_h1 Q C i)

private theorem ec81416_6656_1_601 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), @Eq Real (ec81416_6656_1_467 K ec_h0 ec_h1 Q C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_6656_1_444 i) (ec81416_6656_1_437 K ec_h0 ec_h1 Q C)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (Nat.add ec81416_6656_1_326 ec81416_6656_1_276) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ ec81416_6656_1_559 K ec_h0 ec_h1 Q C i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_6656_1_444 i) (ec81416_6656_1_437 K ec_h0 ec_h1 Q C)) (ec81416_6656_1_467 K ec_h0 ec_h1 Q C i) ec81416_6656_1_326 ec81416_6656_1_276 (ec81416_6656_1_561 K ec_h0 ec_h1 Q C i (ec81416_6656_1_444 i) (ec81416_6656_1_437 K ec_h0 ec_h1 Q C) ec81416_6656_1_278 ec81416_6656_1_264 (ec81416_6656_1_547 K ec_h0 ec_h1 Q C i ec81416_6656_1_182 (ec81416_6656_1_444 i) (ec81416_6656_1_531 K ec_h0 ec_h1 Q C i) (ec81416_6656_1_574 K ec_h0 ec_h1 Q C i)) (ec81416_6656_1_547 K ec_h0 ec_h1 Q C i ec81416_6656_1_156 (ec81416_6656_1_437 K ec_h0 ec_h1 Q C) (ec81416_6656_1_523 K ec_h0 ec_h1 Q C i) (ec81416_6656_1_577 K ec_h0 ec_h1 Q C i))) (ec81416_6656_1_549 K ec_h0 ec_h1 Q C i ec81416_6656_1_177 (ec81416_6656_1_467 K ec_h0 ec_h1 Q C i) (ec81416_6656_1_528 K ec_h0 ec_h1 Q C i) (ec81416_6656_1_575 K ec_h0 ec_h1 Q C i))

private theorem ec81416_6656_1_602 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real), @LT.lt Real Real.instLT (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) C → ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6656_1_5 (ec81416_6656_1_387 K ec_h0 ec_h1 Q C) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (Nat.add ec81416_6656_1_326 ec81416_6656_1_276) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (h : @LT.lt Real Real.instLT (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) C) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6656_1_5 (ec81416_6656_1_387 K ec_h0 ec_h1 Q C) i) ↦ ec81416_6656_1_601 K ec_h0 ec_h1 Q C i ((ec81416_6656_1_471 K ec_h0 ec_h1 Q C i).2.2.2.2.2.2.1 ((ec81416_6656_1_464 K ec_h0 ec_h1 Q C i).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_6656_1_470 i) (ec81416_6656_1_399 i) ((ec81416_6656_1_455 i).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_6656_1_401 i) (ec81416_6656_1_414 i) (ec81416_6656_1_521 K ec_h0 ec_h1 Q C i genericMarker) (ec81416_6656_1_422 i))) (ec81416_6656_1_493 i)) (ec81416_6656_1_449 K ec_h0 ec_h1 Q C h)))

private theorem ec81416_6656_1_603 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6656_1_5 (ec81416_6656_1_387 K ec_h0 ec_h1 Q C) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (Nat.add ec81416_6656_1_233 ec81416_6656_1_299) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6656_1_5 (ec81416_6656_1_387 K ec_h0 ec_h1 Q C) i) ↦ ec81416_6656_1_558 K ec_h0 ec_h1 Q C i ec81416_6656_1_77 (ec81416_6656_1_456 i) ec81416_6656_1_233 ec81416_6656_1_299 (ec81416_6656_1_553 K ec_h0 ec_h1 Q C i ec81416_6656_1_36 ec81416_6656_1_230 (nat_lit 18446744073709551616) (ec81416_6656_1_547 K ec_h0 ec_h1 Q C i (nat_lit 1) ec81416_6656_1_36 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8307674973534829781264767890220646400)) (ec81416_6656_1_585 K ec_h0 ec_h1 Q C i))) (ec81416_6656_1_565 K ec_h0 ec_h1 Q C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec81416_6656_1_456 i) ec81416_6656_1_77 (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec81416_6656_1_456 i) ec81416_6656_1_77) (ec81416_6656_1_463 i) ec81416_6656_1_206 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0) (nat_lit 64) (ec81416_6656_1_456 i) ec81416_6656_1_36 (ec81416_6656_1_567 K ec_h0 ec_h1 Q C i genericMarker)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 838886920) ec81416_6656_1_101 (ec81416_6656_1_474 i) (Nat.add ec81416_6656_1_261 ec81416_6656_1_259) ec81416_6656_1_206 (ec81416_6656_1_463 i) (Nat.add ec81416_6656_1_144 ec81416_6656_1_163) (ec81416_6656_1_106 ec81416_6656_1_51) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec81416_6656_1_477 i) ec81416_6656_1_65 ec81416_6656_1_186 ec81416_6656_1_144 ec81416_6656_1_163 (ec81416_6656_1_482 i ec81416_6656_1_3 ec81416_6656_1_65 ec81416_6656_1_120 (ec81416_6656_1_524 i)) (ec81416_6656_1_486 i ec81416_6656_1_181 ec81416_6656_1_160 (nat_lit 64) (ec81416_6656_1_482 i ec81416_6656_1_28 ec81416_6656_1_181 ec81416_6656_1_188 (ec81416_6656_1_517 i)))) (ec81416_6656_1_478 i ec81416_6656_1_51 (ec81416_6656_1_463 i) ec81416_6656_1_258 (ec81416_6656_1_479 i)) (nat_lit 99) ((by decide +kernel)) (ec81416_6656_1_484 i ec81416_6656_1_261 ec81416_6656_1_259 Bool.true Bool.true (ec81416_6656_1_484 i ec81416_6656_1_170 ec81416_6656_1_213 Bool.false Bool.true (ec81416_6656_1_485 i ec81416_6656_1_155 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_6656_1_477 i) ec81416_6656_1_65 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_6656_1_145 (nat_lit 0) (ec81416_6656_1_478 i ec81416_6656_1_3 ec81416_6656_1_65 ec81416_6656_1_120 (ec81416_6656_1_524 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec81416_6656_1_477 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec81416_6656_1_65 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))) (ec81416_6656_1_485 i ec81416_6656_1_204 Bool.true (nat_lit 639) (ec81416_6656_1_487 i ec81416_6656_1_184 ec81416_6656_1_69 ec81416_6656_1_169 ec81416_6656_1_151 (ec81416_6656_1_483 i ec81416_6656_1_181 ec81416_6656_1_159 (nat_lit 10) (ec81416_6656_1_478 i ec81416_6656_1_28 ec81416_6656_1_181 ec81416_6656_1_188 (ec81416_6656_1_517 i))) (ec81416_6656_1_486 i ec81416_6656_1_36 ec81416_6656_1_125 (nat_lit 7) (ec81416_6656_1_534 i)) ec81416_6656_1_395))) (ec81416_6656_1_484 i ec81416_6656_1_217 ec81416_6656_1_162 Bool.true Bool.true (ec81416_6656_1_485 i ec81416_6656_1_208 Bool.true (nat_lit 9) (ec81416_6656_1_487 i ec81416_6656_1_67 (ec81416_6656_1_469 i) ec81416_6656_1_139 ec81416_6656_1_172 (ec81416_6656_1_483 i ec81416_6656_1_36 ec81416_6656_1_127 (nat_lit 20971513) (ec81416_6656_1_478 i (nat_lit 1) ec81416_6656_1_36 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 838886920)) (ec81416_6656_1_529 i))) (ec81416_6656_1_486 i (ec81416_6656_1_463 i) ec81416_6656_1_166 (nat_lit 10) (ec81416_6656_1_482 i ec81416_6656_1_51 (ec81416_6656_1_463 i) ec81416_6656_1_258 (ec81416_6656_1_479 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 83886200) ec81416_6656_1_95 (ec81416_6656_1_503 i) (Nat.add ec81416_6656_1_207 ec81416_6656_1_301) ec81416_6656_1_67 (ec81416_6656_1_469 i) (Nat.mul (nat_lit 20971513) ec81416_6656_1_111) (Nat.mul (nat_lit 10) ec81416_6656_1_140) (ec81416_6656_1_514 i (nat_lit 20971513) (ec81416_6656_1_564 i)) (ec81416_6656_1_510 i (ec81416_6656_1_463 i) ec81416_6656_1_140 (nat_lit 10) (ec81416_6656_1_505 i ec81416_6656_1_0 (ec81416_6656_1_463 i) ec81416_6656_1_130 (ec81416_6656_1_540 i))) (nat_lit 0) ((by decide +kernel)) (ec81416_6656_1_512 i ec81416_6656_1_207 ec81416_6656_1_301 Bool.true Bool.true (ec81416_6656_1_509 i ec81416_6656_1_200 Bool.true (nat_lit 9) (ec81416_6656_1_511 i ec81416_6656_1_73 (ec81416_6656_1_457 i) ec81416_6656_1_137 ec81416_6656_1_154 (ec81416_6656_1_510 i ec81416_6656_1_36 ec81416_6656_1_110 (nat_lit 2097152) (ec81416_6656_1_505 i (nat_lit 1) ec81416_6656_1_36 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83886200)) (ec81416_6656_1_546 i))) (ec81416_6656_1_504 i ec81416_6656_1_25 (ec81416_6656_1_457 i) (ec81416_6656_1_473 i) (ec81416_6656_1_530 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec81416_6656_1_73 (ec81416_6656_1_454 i) (ec81416_6656_1_457 i) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS ec81416_6656_1_73 (ec81416_6656_1_431 K ec_h0 ec_h1 Q C) (ec81416_6656_1_454 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12582916) ec81416_6656_1_55 (ec81416_6656_1_352 K ec_h0 ec_h1 Q C) (Nat.add ec81416_6656_1_194 ec81416_6656_1_196) ec81416_6656_1_73 (ec81416_6656_1_431 K ec_h0 ec_h1 Q C) (Nat.mul (nat_lit 2097152) ec81416_6656_1_89) (ec81416_6656_1_61 ec81416_6656_1_26) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_6656_1_425 K ec_h0 ec_h1 Q C) ec81416_6656_1_36 ec81416_6656_1_89 (nat_lit 2097152) (ec81416_6656_1_420 K ec_h0 ec_h1 Q C (nat_lit 1) ec81416_6656_1_36 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) (ec81416_6656_1_419 K ec_h0 ec_h1 Q C))) (ec81416_6656_1_432 K ec_h0 ec_h1 Q C ec81416_6656_1_26 (ec81416_6656_1_431 K ec_h0 ec_h1 Q C) ec81416_6656_1_216 (ec81416_6656_1_434 K ec_h0 ec_h1 Q C)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_6656_1_425 K ec_h0 ec_h1 Q C) ec81416_6656_1_194 ec81416_6656_1_196 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_6656_1_425 K ec_h0 ec_h1 Q C) ec81416_6656_1_183 Bool.false (nat_lit 1048575) (ec81416_6656_1_436 K ec_h0 ec_h1 Q C ec81416_6656_1_68 ec81416_6656_1_173 ec81416_6656_1_121 ec81416_6656_1_118 (ec81416_6656_1_439 K ec_h0 ec_h1 Q C ec81416_6656_1_36 ec81416_6656_1_81 (nat_lit 2) (ec81416_6656_1_432 K ec_h0 ec_h1 Q C (nat_lit 1) ec81416_6656_1_36 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) (ec81416_6656_1_419 K ec_h0 ec_h1 Q C))) (ec81416_6656_1_420 K ec_h0 ec_h1 Q C ec81416_6656_1_18 ec81416_6656_1_173 ec81416_6656_1_112 (ec81416_6656_1_443 K ec_h0 ec_h1 Q C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec81416_6656_1_173 ec81416_6656_1_68 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec81416_6656_1_173 ec81416_6656_1_36 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))) (ec81416_6656_1_436 K ec_h0 ec_h1 Q C (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec81416_6656_1_173) (ec81416_6656_1_431 K ec_h0 ec_h1 Q C) ec81416_6656_1_146 ec81416_6656_1_138 (ec81416_6656_1_439 K ec_h0 ec_h1 Q C ec81416_6656_1_173 ec81416_6656_1_115 (nat_lit 1048576) (ec81416_6656_1_432 K ec_h0 ec_h1 Q C ec81416_6656_1_18 ec81416_6656_1_173 ec81416_6656_1_112 (ec81416_6656_1_443 K ec_h0 ec_h1 Q C))) (ec81416_6656_1_420 K ec_h0 ec_h1 Q C ec81416_6656_1_26 (ec81416_6656_1_431 K ec_h0 ec_h1 Q C) ec81416_6656_1_216 (ec81416_6656_1_434 K ec_h0 ec_h1 Q C)) (ec81416_6656_1_441 K ec_h0 ec_h1 Q C ec81416_6656_1_173 (ec81416_6656_1_427 K ec_h0 ec_h1 Q C ec81416_6656_1_63 ec81416_6656_1_179 (ec81416_6656_1_381 K ec_h0 ec_h1 Q C))).1))) (ec81416_6656_1_527 K ec_h0 ec_h1 Q C i genericMarker)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec81416_6656_1_457 i) (ec81416_6656_1_454 i) (ec81416_6656_1_532 K ec_h0 ec_h1 Q C i genericMarker))))) (ec81416_6656_1_512 i ec81416_6656_1_210 ec81416_6656_1_255 Bool.true Bool.false (ec81416_6656_1_511 i ec81416_6656_1_78 ec81416_6656_1_43 ec81416_6656_1_150 ec81416_6656_1_175 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec81416_6656_1_508 i) ec81416_6656_1_69 ec81416_6656_1_150 (ec81416_6656_1_514 i (nat_lit 7) (ec81416_6656_1_564 i))) (ec81416_6656_1_513 i ec81416_6656_1_20 ec81416_6656_1_167 (nat_lit 10) (ec81416_6656_1_504 i ec81416_6656_1_59 ec81416_6656_1_20 (ec81416_6656_1_501 i) (ec81416_6656_1_507 i))) (ec81416_6656_1_98 ec81416_6656_1_203 (ec81416_6656_1_195 ec81416_6656_1_198) ec81416_6656_1_78 ec81416_6656_1_43 ec81416_6656_1_122 (Nat.mul (nat_lit 10) ec81416_6656_1_135) (ec81416_6656_1_231 ec81416_6656_1_36 ec81416_6656_1_82 (nat_lit 7) (ec81416_6656_1_223 (nat_lit 1) ec81416_6656_1_36 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108)) ec81416_6656_1_364)) (ec81416_6656_1_231 ec81416_6656_1_20 ec81416_6656_1_135 (nat_lit 10) (ec81416_6656_1_223 ec81416_6656_1_29 ec81416_6656_1_20 ec81416_6656_1_178 ec81416_6656_1_227)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec81416_6656_1_225 ec81416_6656_1_190 ec81416_6656_1_198 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec81416_6656_1_225 ec81416_6656_1_47 ec81416_6656_1_69 ec81416_6656_1_149 ec81416_6656_1_129 (ec81416_6656_1_231 ec81416_6656_1_19 ec81416_6656_1_124 (nat_lit 10) (ec81416_6656_1_223 ec81416_6656_1_7 ec81416_6656_1_19 ec81416_6656_1_114 ec81416_6656_1_308)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec81416_6656_1_225 ec81416_6656_1_36 ec81416_6656_1_83 (nat_lit 7) (ec81416_6656_1_228 (nat_lit 1) ec81416_6656_1_36 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108)) ec81416_6656_1_364)) (ec81416_6656_1_98 ec81416_6656_1_252 (ec81416_6656_1_195 ec81416_6656_1_199) ec81416_6656_1_47 ec81416_6656_1_69 (Nat.mul (nat_lit 10) ec81416_6656_1_143) ec81416_6656_1_122 (ec81416_6656_1_273 ec81416_6656_1_19 ec81416_6656_1_143 (nat_lit 10) (ec81416_6656_1_265 ec81416_6656_1_29 ec81416_6656_1_19 ec81416_6656_1_221 ec81416_6656_1_272)) (ec81416_6656_1_274 ec81416_6656_1_36 ec81416_6656_1_82 (nat_lit 7) (ec81416_6656_1_267 (nat_lit 1) ec81416_6656_1_36 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108)) ec81416_6656_1_374)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec81416_6656_1_266 ec81416_6656_1_190 ec81416_6656_1_199 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec81416_6656_1_266 ec81416_6656_1_184 ec81416_6656_1_69 ec81416_6656_1_149 ec81416_6656_1_129 (ec81416_6656_1_274 ec81416_6656_1_181 ec81416_6656_1_124 (nat_lit 10) (ec81416_6656_1_267 ec81416_6656_1_7 ec81416_6656_1_181 ec81416_6656_1_114 ec81416_6656_1_356)) (ec81416_6656_1_273 ec81416_6656_1_36 ec81416_6656_1_83 (nat_lit 7) (ec81416_6656_1_265 (nat_lit 1) ec81416_6656_1_36 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108)) ec81416_6656_1_374)) ec81416_6656_1_395) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec81416_6656_1_266 ec81416_6656_1_189 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq ec81416_6656_1_266 ec81416_6656_1_19 ec81416_6656_1_181 ec81416_6656_1_135 ec81416_6656_1_119 (ec81416_6656_1_267 ec81416_6656_1_29 ec81416_6656_1_19 ec81416_6656_1_221 ec81416_6656_1_272) (ec81416_6656_1_265 ec81416_6656_1_7 ec81416_6656_1_181 ec81416_6656_1_114 ec81416_6656_1_356) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec81416_6656_1_225 ec81416_6656_1_191 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec81416_6656_1_225 ec81416_6656_1_24 ec81416_6656_1_20 ec81416_6656_1_119 ec81416_6656_1_143 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM ec81416_6656_1_225 ec81416_6656_1_19 ec81416_6656_1_119 (ec81416_6656_1_228 ec81416_6656_1_7 ec81416_6656_1_19 ec81416_6656_1_114 ec81416_6656_1_308)) (ec81416_6656_1_228 ec81416_6656_1_29 ec81416_6656_1_20 ec81416_6656_1_178 ec81416_6656_1_227) ec81416_6656_1_2))))) (ec81416_6656_1_509 i ec81416_6656_1_250 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_6656_1_508 i) (ec81416_6656_1_461 i) (ec81416_6656_1_463 i) ec81416_6656_1_209 ec81416_6656_1_148 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec81416_6656_1_508 i) (ec81416_6656_1_457 i) ec81416_6656_1_20 ec81416_6656_1_158 ec81416_6656_1_168 (ec81416_6656_1_505 i ec81416_6656_1_25 (ec81416_6656_1_457 i) (ec81416_6656_1_473 i) (ec81416_6656_1_530 i)) (ec81416_6656_1_505 i ec81416_6656_1_59 ec81416_6656_1_20 (ec81416_6656_1_501 i) (ec81416_6656_1_507 i))) (ec81416_6656_1_504 i ec81416_6656_1_0 (ec81416_6656_1_463 i) ec81416_6656_1_130 (ec81416_6656_1_540 i)) (ec81416_6656_1_563 K ec_h0 ec_h1 Q C i genericMarker)))))))) (ec81416_6656_1_485 i ec81416_6656_1_142 Bool.true (nat_lit 209710649) (ec81416_6656_1_487 i OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_6656_1_36 (nat_lit 0) ec81416_6656_1_125 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_6656_1_477 i)) (ec81416_6656_1_534 i) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))))))

private theorem ec81416_6656_1_604 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), @LT.lt Real Real.instLT ec81416_6656_1_187 ec81416_6656_1_70 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (Nat.add ec81416_6656_1_246 ec81416_6656_1_235) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ ec81416_6656_1_558 K ec_h0 ec_h1 Q C i ec81416_6656_1_187 ec81416_6656_1_70 ec81416_6656_1_246 ec81416_6656_1_235 (ec81416_6656_1_553 K ec_h0 ec_h1 Q C i ec81416_6656_1_181 ec81416_6656_1_238 (nat_lit 100) (ec81416_6656_1_547 K ec_h0 ec_h1 Q C i ec81416_6656_1_12 ec81416_6656_1_181 ec81416_6656_1_131 (ec81416_6656_1_584 K ec_h0 ec_h1 Q C i))) (ec81416_6656_1_562 K ec_h0 ec_h1 Q C i (nat_lit 70) (ec81416_6656_1_586 K ec_h0 ec_h1 Q C i))

private theorem ec81416_6656_1_605 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (Nat.add ec81416_6656_1_246 ec81416_6656_1_235) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ ec81416_6656_1_604 K ec_h0 ec_h1 Q C i OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec81416_6656_1_606 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real), @LT.lt Real Real.instLT (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) C → ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6656_1_5 (ec81416_6656_1_387 K ec_h0 ec_h1 Q C) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (Nat.mul (Nat.succ (nat_lit 112589990684262399)) ec81416_6656_1_365) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (h : @LT.lt Real Real.instLT (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) C) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6656_1_5 (ec81416_6656_1_387 K ec_h0 ec_h1 Q C) i) ↦ ec81416_6656_1_555 K ec_h0 ec_h1 Q C i ec81416_6656_1_365 Bool.false (nat_lit 112589990684262399) (ec81416_6656_1_602 K ec_h0 ec_h1 Q C h i genericMarker)

private theorem ec81416_6656_1_607 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (Nat.add ec81416_6656_1_349 ec81416_6656_1_333) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ ec81416_6656_1_560 K ec_h0 ec_h1 Q C i ec81416_6656_1_349 ec81416_6656_1_333 Bool.false Bool.false (ec81416_6656_1_555 K ec_h0 ec_h1 Q C i ec81416_6656_1_345 Bool.false (nat_lit 107375820799) (ec81416_6656_1_559 K ec_h0 ec_h1 Q C i ec81416_6656_1_24 ec81416_6656_1_20 ec81416_6656_1_289 ec81416_6656_1_294 (ec81416_6656_1_554 K ec_h0 ec_h1 Q C i ec81416_6656_1_19 ec81416_6656_1_289 (ec81416_6656_1_549 K ec_h0 ec_h1 Q C i ec81416_6656_1_201 ec81416_6656_1_19 (ec81416_6656_1_538 K ec_h0 ec_h1 Q C i) (ec81416_6656_1_570 K ec_h0 ec_h1 Q C i))) (ec81416_6656_1_549 K ec_h0 ec_h1 Q C i ec81416_6656_1_211 ec81416_6656_1_20 (ec81416_6656_1_541 K ec_h0 ec_h1 Q C i) (ec81416_6656_1_568 K ec_h0 ec_h1 Q C i)) ec81416_6656_1_2)) (ec81416_6656_1_555 K ec_h0 ec_h1 Q C i ec81416_6656_1_329 Bool.false (nat_lit 1638399) (ec81416_6656_1_557 K ec_h0 ec_h1 Q C i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec81416_6656_1_404 K ec_h0 ec_h1 Q)) (ec81416_6656_1_431 K ec_h0 ec_h1 Q C) ec81416_6656_1_287 ec81416_6656_1_260 (ec81416_6656_1_553 K ec_h0 ec_h1 Q C i (ec81416_6656_1_404 K ec_h0 ec_h1 Q) ec81416_6656_1_285 (nat_lit 1048576) (ec81416_6656_1_547 K ec_h0 ec_h1 Q C i ec81416_6656_1_192 (ec81416_6656_1_404 K ec_h0 ec_h1 Q) (ec81416_6656_1_536 K ec_h0 ec_h1 Q C i) (ec81416_6656_1_572 K ec_h0 ec_h1 Q C i))) (ec81416_6656_1_579 K ec_h0 ec_h1 Q C i) (ec81416_6656_1_441 K ec_h0 ec_h1 Q C (ec81416_6656_1_404 K ec_h0 ec_h1 Q) (ec81416_6656_1_313 K ec_h0 ec_h1 Q C (ec81416_6656_1_413 K ec_h0 ec_h1 Q) (ec81416_6656_1_428 K ec_h0 ec_h1 Q C) (ec81416_6656_1_440 K ec_h0 ec_h1 Q C))).1))

private theorem ec81416_6656_1_608 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6656_1_5 (ec81416_6656_1_387 K ec_h0 ec_h1 Q C) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (Nat.mul (Nat.succ (nat_lit 112589990682623974)) ec81416_6656_1_328) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6656_1_5 (ec81416_6656_1_387 K ec_h0 ec_h1 Q C) i) ↦ ec81416_6656_1_555 K ec_h0 ec_h1 Q C i ec81416_6656_1_328 Bool.true (nat_lit 112589990682623974) (ec81416_6656_1_603 K ec_h0 ec_h1 Q C i genericMarker)

private theorem ec81416_6656_1_609 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (Nat.mul (Nat.succ (nat_lit 1073758207)) ec81416_6656_1_302) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ ec81416_6656_1_555 K ec_h0 ec_h1 Q C i ec81416_6656_1_302 Bool.true (nat_lit 1073758207) (ec81416_6656_1_605 K ec_h0 ec_h1 Q C i)

private theorem ec81416_6656_1_610 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) ec81416_6656_1_386 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (Nat.add ec81416_6656_1_376 ec81416_6656_1_386) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ ec81416_6656_1_560 K ec_h0 ec_h1 Q C i ec81416_6656_1_376 ec81416_6656_1_386 Bool.false Bool.false (ec81416_6656_1_607 K ec_h0 ec_h1 Q C i)

private theorem ec81416_6656_1_611 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) ec81416_6656_1_307 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (Nat.add ec81416_6656_1_304 ec81416_6656_1_307) (Bool.or Bool.true Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ ec81416_6656_1_560 K ec_h0 ec_h1 Q C i ec81416_6656_1_304 ec81416_6656_1_307 Bool.true Bool.true (ec81416_6656_1_609 K ec_h0 ec_h1 Q C i)

private theorem ec81416_6656_1_612 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec81416_6656_1_467 K ec_h0 ec_h1 Q C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_6656_1_460 K ec_h0 ec_h1 Q C i) ec81416_6656_1_76) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (Nat.add ec81416_6656_1_280 ec81416_6656_1_303) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ ec81416_6656_1_558 K ec_h0 ec_h1 Q C i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec81416_6656_1_467 K ec_h0 ec_h1 Q C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_6656_1_460 K ec_h0 ec_h1 Q C i) ec81416_6656_1_76) ec81416_6656_1_280 ec81416_6656_1_303 (ec81416_6656_1_553 K ec_h0 ec_h1 Q C i (ec81416_6656_1_467 K ec_h0 ec_h1 Q C i) ec81416_6656_1_275 (nat_lit 65536) (ec81416_6656_1_547 K ec_h0 ec_h1 Q C i ec81416_6656_1_177 (ec81416_6656_1_467 K ec_h0 ec_h1 Q C i) (ec81416_6656_1_528 K ec_h0 ec_h1 Q C i) (ec81416_6656_1_575 K ec_h0 ec_h1 Q C i))) (ec81416_6656_1_600 K ec_h0 ec_h1 Q C i)

private theorem ec81416_6656_1_613 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real), @LT.lt Real Real.instLT (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) C → ∀ (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (Nat.add ec81416_6656_1_280 ec81416_6656_1_303) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (h : @LT.lt Real Real.instLT (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) C) (i : Nat) ↦ ec81416_6656_1_612 K ec_h0 ec_h1 Q C i ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec81416_6656_1_460 K ec_h0 ec_h1 Q C i)).2.1 ((ec81416_6656_1_471 K ec_h0 ec_h1 Q C i).1 (ec81416_6656_1_519 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_6656_1_438 K ec_h0 ec_h1 Q C) (ec81416_6656_1_449 K ec_h0 ec_h1 Q C h))))

private theorem ec81416_6656_1_614 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real), @LT.lt Real Real.instLT (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) C → ∀ (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (Nat.mul (Nat.succ (nat_lit 1717986918399)) ec81416_6656_1_351) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (h : @LT.lt Real Real.instLT (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) C) (i : Nat) ↦ ec81416_6656_1_555 K ec_h0 ec_h1 Q C i ec81416_6656_1_351 Bool.true (nat_lit 1717986918399) (ec81416_6656_1_613 K ec_h0 ec_h1 Q C h i)

private theorem ec81416_6656_1_615 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), @Eq Real (ec81416_6656_1_430 C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_6656_1_459 K ec_h0 ec_h1 Q i) (ec81416_6656_1_460 K ec_h0 ec_h1 Q C i)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (Nat.add ec81416_6656_1_305 ec81416_6656_1_254) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ ec81416_6656_1_598 K ec_h0 ec_h1 Q C i (ec81416_6656_1_549 K ec_h0 ec_h1 Q C i ec81416_6656_1_87 (ec81416_6656_1_430 C i) (ec81416_6656_1_502 K ec_h0 ec_h1 Q C i) (ec81416_6656_1_581 K ec_h0 ec_h1 Q C i))

private theorem ec81416_6656_1_616 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real), @LT.lt Real Real.instLT (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) C → ∀ (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) ec81416_6656_1_379 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (Nat.add ec81416_6656_1_353 ec81416_6656_1_379) (Bool.or Bool.true Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (h : @LT.lt Real Real.instLT (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) C) (i : Nat) ↦ ec81416_6656_1_560 K ec_h0 ec_h1 Q C i ec81416_6656_1_353 ec81416_6656_1_379 Bool.true Bool.true (ec81416_6656_1_614 K ec_h0 ec_h1 Q C h i)

private theorem ec81416_6656_1_617 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (Nat.add ec81416_6656_1_305 ec81416_6656_1_254) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ ec81416_6656_1_615 K ec_h0 ec_h1 Q C i (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.gapR (ec81416_6656_1_399 i) (ec81416_6656_1_408 K ec_h0 ec_h1 Q) C (ec81416_6656_1_459 K ec_h0 ec_h1 Q i) (ec81416_6656_1_430 C i) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec81416_6656_1_459 K ec_h0 ec_h1 Q i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec81416_6656_1_412 i C) (ec81416_6656_1_430 C i) (ec81416_6656_1_451 C i) (ec81416_6656_1_402 i C (ec81416_6656_1_418 i) (ec81416_6656_1_152 C) (ec81416_6656_1_451 C i) (ec81416_6656_1_415 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single C) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR C (ec81416_6656_1_418 i) ec81416_6656_1_36 (ec81416_6656_1_418 i) (ec81416_6656_1_448 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge C (ec81416_6656_1_399 i) (ec81416_6656_1_152 C) (ec81416_6656_1_418 i) (ec81416_6656_1_451 C i) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single C) (ec81416_6656_1_415 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL C ec81416_6656_1_36 (ec81416_6656_1_418 i) (ec81416_6656_1_418 i) (ec81416_6656_1_446 i)))))

private theorem ec81416_6656_1_618 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (Nat.mul (Nat.succ (nat_lit 1717986918399)) ec81416_6656_1_346) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ ec81416_6656_1_555 K ec_h0 ec_h1 Q C i ec81416_6656_1_346 Bool.false (nat_lit 1717986918399) (ec81416_6656_1_617 K ec_h0 ec_h1 Q C i)

private theorem ec81416_6656_1_619 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) ec81416_6656_1_325 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (Nat.add ec81416_6656_1_348 ec81416_6656_1_325) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ ec81416_6656_1_560 K ec_h0 ec_h1 Q C i ec81416_6656_1_348 ec81416_6656_1_325 Bool.false Bool.false (ec81416_6656_1_618 K ec_h0 ec_h1 Q C i)

private theorem ec81416_6656_1_620 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (Nat.add ec81416_6656_1_314 ec81416_6656_1_248) (Bool.or Bool.false Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ ec81416_6656_1_591 K ec_h0 ec_h1 Q C i (ec81416_6656_1_555 K ec_h0 ec_h1 Q C i ec81416_6656_1_237 Bool.true (nat_lit 2076918743383707442951789315457187839) (ec81416_6656_1_558 K ec_h0 ec_h1 Q C i OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_6656_1_36 (nat_lit 0) ec81416_6656_1_232 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i)) (ec81416_6656_1_586 K ec_h0 ec_h1 Q C i) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec81416_6656_1_621 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) ec81416_6656_1_371 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (Nat.add ec81416_6656_1_355 ec81416_6656_1_371) (Bool.or Bool.true Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ ec81416_6656_1_560 K ec_h0 ec_h1 Q C i ec81416_6656_1_355 ec81416_6656_1_371 Bool.true Bool.true (ec81416_6656_1_620 K ec_h0 ec_h1 Q C i)

private theorem ec81416_6656_1_622 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6656_1_5 (ec81416_6656_1_387 K ec_h0 ec_h1 Q C) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (Nat.add ec81416_6656_1_322 ec81416_6656_1_377) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6656_1_5 (ec81416_6656_1_387 K ec_h0 ec_h1 Q C) i) ↦ ec81416_6656_1_560 K ec_h0 ec_h1 Q C i ec81416_6656_1_322 ec81416_6656_1_377 Bool.false Bool.false (ec81416_6656_1_555 K ec_h0 ec_h1 Q C i ec81416_6656_1_310 Bool.false (nat_lit 107374182399) (ec81416_6656_1_557 K ec_h0 ec_h1 Q C i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec81416_6656_1_423 K ec_h0 ec_h1 Q C)) (ec81416_6656_1_431 K ec_h0 ec_h1 Q C) ec81416_6656_1_270 ec81416_6656_1_260 (ec81416_6656_1_553 K ec_h0 ec_h1 Q C i (ec81416_6656_1_423 K ec_h0 ec_h1 Q C) ec81416_6656_1_263 (nat_lit 1048576) (ec81416_6656_1_554 K ec_h0 ec_h1 Q C i (ec81416_6656_1_437 K ec_h0 ec_h1 Q C) ec81416_6656_1_263 (ec81416_6656_1_549 K ec_h0 ec_h1 Q C i ec81416_6656_1_156 (ec81416_6656_1_437 K ec_h0 ec_h1 Q C) (ec81416_6656_1_523 K ec_h0 ec_h1 Q C i) (ec81416_6656_1_577 K ec_h0 ec_h1 Q C i)))) (ec81416_6656_1_579 K ec_h0 ec_h1 Q C i) (ec81416_6656_1_441 K ec_h0 ec_h1 Q C (ec81416_6656_1_437 K ec_h0 ec_h1 Q C) (ec81416_6656_1_427 K ec_h0 ec_h1 Q C (ec81416_6656_1_413 K ec_h0 ec_h1 Q) (ec81416_6656_1_428 K ec_h0 ec_h1 Q C) (ec81416_6656_1_440 K ec_h0 ec_h1 Q C))).2)) (ec81416_6656_1_560 K ec_h0 ec_h1 Q C i ec81416_6656_1_354 ec81416_6656_1_338 Bool.false Bool.false (ec81416_6656_1_555 K ec_h0 ec_h1 Q C i ec81416_6656_1_350 Bool.false (nat_lit 112589990684262399) (ec81416_6656_1_559 K ec_h0 ec_h1 Q C i (ec81416_6656_1_456 i) (ec81416_6656_1_476 i) ec81416_6656_1_298 ec81416_6656_1_296 (ec81416_6656_1_547 K ec_h0 ec_h1 Q C i ec81416_6656_1_219 (ec81416_6656_1_456 i) (ec81416_6656_1_544 K ec_h0 ec_h1 Q C i) (ec81416_6656_1_548 K ec_h0 ec_h1 Q C i)) (ec81416_6656_1_549 K ec_h0 ec_h1 Q C i ec81416_6656_1_215 (ec81416_6656_1_476 i) (ec81416_6656_1_542 K ec_h0 ec_h1 Q C i) (ec81416_6656_1_566 K ec_h0 ec_h1 Q C i)) ((ec81416_6656_1_455 i).2.1 (ec81416_6656_1_416 i)))) (ec81416_6656_1_555 K ec_h0 ec_h1 Q C i ec81416_6656_1_337 Bool.false (nat_lit 107375820799) (ec81416_6656_1_559 K ec_h0 ec_h1 Q C i (ec81416_6656_1_454 i) (ec81416_6656_1_457 i) ec81416_6656_1_268 ec81416_6656_1_292 (ec81416_6656_1_547 K ec_h0 ec_h1 Q C i ec81416_6656_1_165 (ec81416_6656_1_454 i) (ec81416_6656_1_526 K ec_h0 ec_h1 Q C i) (ec81416_6656_1_576 K ec_h0 ec_h1 Q C i)) (ec81416_6656_1_549 K ec_h0 ec_h1 Q C i ec81416_6656_1_205 (ec81416_6656_1_457 i) (ec81416_6656_1_539 K ec_h0 ec_h1 Q C i) (ec81416_6656_1_569 K ec_h0 ec_h1 Q C i)) (ec81416_6656_1_532 K ec_h0 ec_h1 Q C i genericMarker))))

private theorem ec81416_6656_1_623 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real), @LT.lt Real Real.instLT (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) C → ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6656_1_5 (ec81416_6656_1_387 K ec_h0 ec_h1 Q C) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (Nat.add ec81416_6656_1_373 ec81416_6656_1_366) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (h : @LT.lt Real Real.instLT (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) C) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6656_1_5 (ec81416_6656_1_387 K ec_h0 ec_h1 Q C) i) ↦ ec81416_6656_1_560 K ec_h0 ec_h1 Q C i ec81416_6656_1_373 ec81416_6656_1_366 Bool.false Bool.false (ec81416_6656_1_555 K ec_h0 ec_h1 Q C i ec81416_6656_1_372 Bool.false (nat_lit 107375820799) (ec81416_6656_1_559 K ec_h0 ec_h1 Q C i (ec81416_6656_1_461 i) (ec81416_6656_1_463 i) ec81416_6656_1_347 ec81416_6656_1_286 (ec81416_6656_1_561 K ec_h0 ec_h1 Q C i (ec81416_6656_1_457 i) ec81416_6656_1_20 ec81416_6656_1_293 ec81416_6656_1_295 (ec81416_6656_1_547 K ec_h0 ec_h1 Q C i ec81416_6656_1_205 (ec81416_6656_1_457 i) (ec81416_6656_1_539 K ec_h0 ec_h1 Q C i) (ec81416_6656_1_569 K ec_h0 ec_h1 Q C i)) (ec81416_6656_1_547 K ec_h0 ec_h1 Q C i ec81416_6656_1_211 ec81416_6656_1_20 (ec81416_6656_1_541 K ec_h0 ec_h1 Q C i) (ec81416_6656_1_568 K ec_h0 ec_h1 Q C i))) (ec81416_6656_1_549 K ec_h0 ec_h1 Q C i ec81416_6656_1_197 (ec81416_6656_1_463 i) (ec81416_6656_1_537 K ec_h0 ec_h1 Q C i) (ec81416_6656_1_571 K ec_h0 ec_h1 Q C i)) (ec81416_6656_1_563 K ec_h0 ec_h1 Q C i genericMarker))) (ec81416_6656_1_606 K ec_h0 ec_h1 Q C h i genericMarker)

private theorem ec81416_6656_1_624 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real), @LT.lt Real Real.instLT (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) C → ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6656_1_5 (ec81416_6656_1_387 K ec_h0 ec_h1 Q C) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) ec81416_6656_1_389 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (Nat.add ec81416_6656_1_384 ec81416_6656_1_389) (Bool.or Bool.false Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (h : @LT.lt Real Real.instLT (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) C) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6656_1_5 (ec81416_6656_1_387 K ec_h0 ec_h1 Q C) i) ↦ ec81416_6656_1_560 K ec_h0 ec_h1 Q C i ec81416_6656_1_384 ec81416_6656_1_389 Bool.false Bool.true (ec81416_6656_1_623 K ec_h0 ec_h1 Q C h i genericMarker)

private theorem ec81416_6656_1_625 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6656_1_5 (ec81416_6656_1_387 K ec_h0 ec_h1 Q C) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (Nat.add ec81416_6656_1_324 ec81416_6656_1_368) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6656_1_5 (ec81416_6656_1_387 K ec_h0 ec_h1 Q C) i) ↦ ec81416_6656_1_560 K ec_h0 ec_h1 Q C i ec81416_6656_1_324 ec81416_6656_1_368 Bool.true Bool.false (ec81416_6656_1_555 K ec_h0 ec_h1 Q C i ec81416_6656_1_311 Bool.true (nat_lit 107375820799) (ec81416_6656_1_558 K ec_h0 ec_h1 Q C i (ec81416_6656_1_431 K ec_h0 ec_h1 Q C) (ec81416_6656_1_454 i) ec81416_6656_1_262 ec81416_6656_1_271 (ec81416_6656_1_547 K ec_h0 ec_h1 Q C i ec81416_6656_1_136 (ec81416_6656_1_431 K ec_h0 ec_h1 Q C) (ec81416_6656_1_520 K ec_h0 ec_h1 Q C i) (ec81416_6656_1_578 K ec_h0 ec_h1 Q C i)) (ec81416_6656_1_549 K ec_h0 ec_h1 Q C i ec81416_6656_1_165 (ec81416_6656_1_454 i) (ec81416_6656_1_526 K ec_h0 ec_h1 Q C i) (ec81416_6656_1_576 K ec_h0 ec_h1 Q C i)) (ec81416_6656_1_527 K ec_h0 ec_h1 Q C i genericMarker))) (ec81416_6656_1_599 K ec_h0 ec_h1 Q C i)

private theorem ec81416_6656_1_626 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6656_1_5 (ec81416_6656_1_387 K ec_h0 ec_h1 Q C) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) ec81416_6656_1_385 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (Nat.add ec81416_6656_1_378 ec81416_6656_1_385) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6656_1_5 (ec81416_6656_1_387 K ec_h0 ec_h1 Q C) i) ↦ ec81416_6656_1_560 K ec_h0 ec_h1 Q C i ec81416_6656_1_378 ec81416_6656_1_385 Bool.true Bool.false (ec81416_6656_1_625 K ec_h0 ec_h1 Q C i genericMarker)

private theorem ec81416_6656_1_627 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6656_1_5 (ec81416_6656_1_387 K ec_h0 ec_h1 Q C) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (Nat.add ec81416_6656_1_370 ec81416_6656_1_332) (Bool.or Bool.true Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6656_1_5 (ec81416_6656_1_387 K ec_h0 ec_h1 Q C) i) ↦ ec81416_6656_1_595 K ec_h0 ec_h1 Q C i genericMarker (ec81416_6656_1_608 K ec_h0 ec_h1 Q C i genericMarker)

private theorem ec81416_6656_1_628 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (Nat.add ec81416_6656_1_348 ec81416_6656_1_325) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ ec81416_6656_1_619 K ec_h0 ec_h1 Q C i (ec81416_6656_1_555 K ec_h0 ec_h1 Q C i ec81416_6656_1_317 Bool.false (nat_lit 107375820799) (ec81416_6656_1_552 K ec_h0 ec_h1 Q C i ec81416_6656_1_19 ec81416_6656_1_181 ec81416_6656_1_290 ec81416_6656_1_234 (ec81416_6656_1_547 K ec_h0 ec_h1 Q C i ec81416_6656_1_201 ec81416_6656_1_19 (ec81416_6656_1_538 K ec_h0 ec_h1 Q C i) (ec81416_6656_1_570 K ec_h0 ec_h1 Q C i)) (ec81416_6656_1_549 K ec_h0 ec_h1 Q C i ec81416_6656_1_12 ec81416_6656_1_181 ec81416_6656_1_131 (ec81416_6656_1_584 K ec_h0 ec_h1 Q C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)))

private theorem ec81416_6656_1_629 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (Nat.add ec81416_6656_1_344 ec81416_6656_1_375) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ ec81416_6656_1_560 K ec_h0 ec_h1 Q C i ec81416_6656_1_344 ec81416_6656_1_375 Bool.false Bool.false (ec81416_6656_1_555 K ec_h0 ec_h1 Q C i ec81416_6656_1_343 Bool.false (nat_lit 112589990684262399) (ec81416_6656_1_559 K ec_h0 ec_h1 Q C i (ec81416_6656_1_476 i) (ec81416_6656_1_444 i) ec81416_6656_1_297 ec81416_6656_1_279 (ec81416_6656_1_547 K ec_h0 ec_h1 Q C i ec81416_6656_1_215 (ec81416_6656_1_476 i) (ec81416_6656_1_542 K ec_h0 ec_h1 Q C i) (ec81416_6656_1_566 K ec_h0 ec_h1 Q C i)) (ec81416_6656_1_549 K ec_h0 ec_h1 Q C i ec81416_6656_1_182 (ec81416_6656_1_444 i) (ec81416_6656_1_531 K ec_h0 ec_h1 Q C i) (ec81416_6656_1_574 K ec_h0 ec_h1 Q C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec81416_6656_1_399 i) (ec81416_6656_1_470 i) (ec81416_6656_1_400 i)))) (ec81416_6656_1_628 K ec_h0 ec_h1 Q C i)

private theorem ec81416_6656_1_630 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6656_1_5 (ec81416_6656_1_387 K ec_h0 ec_h1 Q C) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (Nat.add ec81416_6656_1_376 ec81416_6656_1_386) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6656_1_5 (ec81416_6656_1_387 K ec_h0 ec_h1 Q C) i) ↦ ec81416_6656_1_610 K ec_h0 ec_h1 Q C i (ec81416_6656_1_622 K ec_h0 ec_h1 Q C i genericMarker)

private theorem ec81416_6656_1_631 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6656_1_5 (ec81416_6656_1_387 K ec_h0 ec_h1 Q C) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) ec81416_6656_1_393 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (Nat.add ec81416_6656_1_391 ec81416_6656_1_393) (Bool.or Bool.false Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6656_1_5 (ec81416_6656_1_387 K ec_h0 ec_h1 Q C) i) ↦ ec81416_6656_1_560 K ec_h0 ec_h1 Q C i ec81416_6656_1_391 ec81416_6656_1_393 Bool.false Bool.true (ec81416_6656_1_630 K ec_h0 ec_h1 Q C i genericMarker)

private theorem ec81416_6656_1_632 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real), @LT.lt Real Real.instLT (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) C → ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6656_1_5 (ec81416_6656_1_387 K ec_h0 ec_h1 Q C) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (Nat.add ec81416_6656_1_353 ec81416_6656_1_379) (Bool.or Bool.true Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (h : @LT.lt Real Real.instLT (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) C) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6656_1_5 (ec81416_6656_1_387 K ec_h0 ec_h1 Q C) i) ↦ ec81416_6656_1_616 K ec_h0 ec_h1 Q C h i (ec81416_6656_1_627 K ec_h0 ec_h1 Q C i genericMarker)

private theorem ec81416_6656_1_633 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6656_1_5 (ec81416_6656_1_387 K ec_h0 ec_h1 Q C) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (Nat.add ec81416_6656_1_378 ec81416_6656_1_385) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6656_1_5 (ec81416_6656_1_387 K ec_h0 ec_h1 Q C) i) ↦ ec81416_6656_1_626 K ec_h0 ec_h1 Q C i genericMarker (ec81416_6656_1_629 K ec_h0 ec_h1 Q C i)

private theorem ec81416_6656_1_634 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real), @LT.lt Real Real.instLT (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) C → ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6656_1_5 (ec81416_6656_1_387 K ec_h0 ec_h1 Q C) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (Nat.add ec81416_6656_1_384 ec81416_6656_1_389) (Bool.or Bool.false Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (h : @LT.lt Real Real.instLT (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) C) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6656_1_5 (ec81416_6656_1_387 K ec_h0 ec_h1 Q C) i) ↦ ec81416_6656_1_624 K ec_h0 ec_h1 Q C h i genericMarker (ec81416_6656_1_632 K ec_h0 ec_h1 Q C h i genericMarker)

private theorem ec81416_6656_1_635 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real), @LT.lt Real Real.instLT (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) C → ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6656_1_5 (ec81416_6656_1_387 K ec_h0 ec_h1 Q C) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (Nat.add ec81416_6656_1_391 ec81416_6656_1_393) (Bool.or Bool.false Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (h : @LT.lt Real Real.instLT (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) C) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6656_1_5 (ec81416_6656_1_387 K ec_h0 ec_h1 Q C) i) ↦ ec81416_6656_1_631 K ec_h0 ec_h1 Q C i genericMarker (ec81416_6656_1_634 K ec_h0 ec_h1 Q C h i genericMarker)

private theorem ec81416_6656_1_636 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6656_1_551 K ec_h0 ec_h1 Q C i) (Nat.add k l) (Bool.or s t) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (i : Nat) ↦ ec81416_6656_1_560 K ec_h0 ec_h1 Q C i

private theorem ec81416_6656_1_637 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real), @LT.lt Real Real.instLT (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) C → ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6656_1_5 (ec81416_6656_1_387 K ec_h0 ec_h1 Q C) i → Not (ec81416_6656_1_11 (ec81416_6656_1_481 K ec_h0 ec_h1 Q i) (ec81416_6656_1_430 C i)) → False :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (h : @LT.lt Real Real.instLT (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) C) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6656_1_5 (ec81416_6656_1_387 K ec_h0 ec_h1 Q C) i) (h_1 : Not (ec81416_6656_1_11 (ec81416_6656_1_481 K ec_h0 ec_h1 Q i) (ec81416_6656_1_430 C i))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 8307674973534829781264767890220646400) ec81416_6656_1_222 (ec81416_6656_1_545 K ec_h0 ec_h1 Q C i) (Nat.add ec81416_6656_1_394 ec81416_6656_1_396) (ec81416_6656_1_636 K ec_h0 ec_h1 Q C i ec81416_6656_1_394 ec81416_6656_1_396 Bool.true Bool.true (ec81416_6656_1_636 K ec_h0 ec_h1 Q C i ec81416_6656_1_382 ec81416_6656_1_392 Bool.true Bool.true (ec81416_6656_1_621 K ec_h0 ec_h1 Q C i (ec81416_6656_1_611 K ec_h0 ec_h1 Q C i (ec81416_6656_1_555 K ec_h0 ec_h1 Q C i ec81416_6656_1_306 Bool.true (nat_lit 1717986918399) (ec81416_6656_1_588 K ec_h0 ec_h1 Q C i (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec81416_6656_1_481 K ec_h0 ec_h1 Q i) (ec81416_6656_1_430 C i) h_1))))) (ec81416_6656_1_633 K ec_h0 ec_h1 Q C i genericMarker)) (ec81416_6656_1_635 K ec_h0 ec_h1 Q C h i genericMarker)) ((by decide +kernel))

private theorem ec81416_6656_1_638 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real), @LT.lt Real Real.instLT (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) C → ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6656_1_5 (ec81416_6656_1_387 K ec_h0 ec_h1 Q C) i → ec81416_6656_1_11 (ec81416_6656_1_481 K ec_h0 ec_h1 Q i) (ec81416_6656_1_430 C i) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C : Real) (h : @LT.lt Real Real.instLT (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) C) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6656_1_5 (ec81416_6656_1_387 K ec_h0 ec_h1 Q C) i) ↦ @Classical.byContradiction (ec81416_6656_1_11 (ec81416_6656_1_481 K ec_h0 ec_h1 Q i) (ec81416_6656_1_430 C i)) (ec81416_6656_1_637 K ec_h0 ec_h1 Q C h i genericMarker)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma eventually_outputWidth_le {C : ℝ} (h : Q.c < C) :
    ∀ᶠ m : ℕ in atTop, outputWidth Q m ≤ m * Q.c + C * √(log m) := by
  simp only [outputWidth, add_mul, add_assoc, add_le_add_iff_left]
  exact (by rename_i ec_h0 ec_h1; exact (@OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.enter Nat ec81416_6656_1_5 (fun (m : Nat) ↦ ec81416_6656_1_11 (ec81416_6656_1_102 (ec81416_6656_1_60 (ec81416_6656_1_6 (ec81416_6656_1_103 (ec81416_6656_1_639 m))) (ec81416_6656_1_32 K ec_h0 ec_h1 Q)) (ec81416_6656_1_277 K ec_h0 ec_h1 Q)) (ec81416_6656_1_64 C (ec81416_6656_1_639 m))) (ec81416_6656_1_387 K ec_h0 ec_h1 Q C) (ec81416_6656_1_638 K ec_h0 ec_h1 Q C h)))

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Label_Read
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.instContinuousMapClassPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instContinuousMapClassPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite additive reads

A read on a list of
polytopes replaces each label (indexing the summation giving the
tensor) with labels including shares of the signal; the share `i` is
copied to the `i`th polytope.

Here the finite nonempty list is indexed by an arbitrary finite
nonempty type and each polytope represented by a finite list of
sites (adjoin 0 and take convex hull). We also allow vector signals
via direct product groups.
-/

section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

variable {ι E G K : Type}

namespace View

section
variable [Finite ι] [AddCommGroup G] (V : View Plane E) (x : E → G)
    (s : ι → Finset Plane)

lemma comap_le_read : V.comap Shares.base ≤ V.read x s :=
  le_sup_left

lemma has_read_part (i : ι) (t : Plane) (ht : t ∈ s i) :
    (V.read x s).Has t (fun z => z.part i) :=
  fun _ _ h => h.2.2 i ht

end

end View

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_DigitSum_Invariant
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Digit sum invariant

We build up a tensor with low signals, outputs `y`, and a running
signal `w`, initially `y`. After accumulation, `w` will be shared.

In `Progress`, the tag, width and budget conditions do not depend
on any sharing of `w`. But the price estimate includes the hypothetical cost
of reading `w` to the current precision.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum

open NumberField Primes Real
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}
variable (Q : DigitPrime K)

variable {Q}

variable (Q)

lemma log_q_pos : 0 < log Q.q :=
  log_pos (by exact_mod_cast Q.q_one_lt)

lemma penalty_nonneg (D : ℕ) : 0 ≤ penalty Q D :=
  add_nonneg (by positivity) (log_q_pos Q).le

lemma log_card_fin_fun (n : ℕ) (A : Type) :
    log (Nat.card (Fin n → A)) = n * log (Nat.card A) := by
  rw [Nat.card_fun, Nat.card_fin, Nat.cast_pow, log_pow]

lemma log_card_vec (q j n : ℕ) :
    log (Nat.card (Fin n → ZMod (q ^ j))) = n * (j * log q) := by
  rw [log_card_fin_fun, Nat.card_zmod, Nat.cast_pow, log_pow]

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_IResAPI
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integral restrictions

Analogous to unrestricted `Layout.Res`. Adapting in particular
the transitivity proof of `OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions`.
-/

section

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

variable {S X Y Z K : Type} [CommRing K] {R : Subring K}
  {L : Layout S X} {M : Layout S Y} {N : Layout S Z}
  {T : X → K} {U : Y → K} {V : Z → K}

theorem IRes.trans [Finite X] [Finite Y]
    (h : L.IRes R T M U) (k : M.IRes R U N V) : L.IRes R T N V := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [ires_iff] at h k ⊢
  obtain ⟨f, hf, e⟩ := h
  obtain ⟨g, hg, e'⟩ := k
  let a (p : (X × Z) × Y) := (p.1.1, p.2)
  let b (p : (X × Z) × Y) := (p.2, p.1.2)
  have ha : ((L.prod N).prod M).Local (L.prod M) a := fun _ _ _ h => ⟨h.1.1, h.2⟩
  have hb : ((L.prod N).prod M).Local (M.prod N) b := fun _ _ _ h => ⟨h.2, h.1.2⟩
  refine ⟨_, ((hf.pull ha).mul (hg.pull hb)).contract, ?_⟩
  intro z
  simp only [e', e, a, b, Finset.sum_mul, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

end OAI.NumberTheory.Transcendence.Tensor.Layout
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_View_Basic
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.expand_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_layout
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

section
variable [Zero S]

theorem atom_le_center (V : View S X) : atom 0 X ≤ V.center := le_sup_right

@[simp]
theorem has_center_zero (V : View S X) (f : X → A) : V.center.Has 0 f :=
  (has_atom 0 f).mono V.atom_le_center

@[simp]
theorem center_center (V : View S X) : V.center.center = V.center :=
  sup_eq_left.mpr V.atom_le_center

theorem center_prod (V : View S X) (W : View S Y) :
    (V.prod W).center = V.center.prod W.center :=
  ext fun _ _ _ =>
    ⟨fun ⟨⟨l, r⟩, h⟩ =>
      ⟨⟨l, fun e => congrArg Prod.fst (h e)⟩, ⟨r, fun e => congrArg Prod.snd (h e)⟩⟩,
     fun ⟨⟨l, hl⟩, ⟨r, hr⟩⟩ => ⟨⟨l, r⟩, fun e => Prod.ext (hl e) (hr e)⟩⟩

end

/-! ## Separation -/

theorem Separates.mono (h : V.Separates) (he : V ≤ W) : W.Separates :=
  fun _ _ k => h fun s => he (k s)

@[simp]
theorem separates_center [Zero S] (V : View S X) : V.center.Separates :=
  (separates_atom _ _).mono V.atom_le_center

end OAI.NumberTheory.ExtendedRiemannHypothesis.View

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

/-! ## Support -/

variable {S S' X Y : Type} {A : Type*}

theorem supp_copies (t : Finset S) (f : X → A) :
    (copies t f).supp ⊆ t := by
  rintro s ⟨x, y, hn⟩
  exact (Classical.not_imp.mp hn).1

end OAI.NumberTheory.ExtendedRiemannHypothesis.View

/-! ## Compatibility with layout operations -/

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

open OAI.NumberTheory.ExtendedRiemannHypothesis
variable {S S' X Y : Type} [Finite X] [Finite Y]

theorem view_atom (s : S) (X : Type) [Finite X] :
    (atom s X).view = View.atom s X := rfl

end OAI.NumberTheory.Transcendence.Tensor.Layout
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

theorem Has.pure {s : S} (h : V.Has s T) : V.Pure T := by
  classical
  refine ⟨{s}, 1, fun i x => if i = s then T x else 1, ?_, by simp⟩
  intro i x y e
  dsimp only
  split
  · subst i; exact h e
  · rfl

theorem Pure.mul (h : V.Pure T) (k : V.Pure U) :
    V.Pure (fun x => T x * U x) := by
  classical
  obtain ⟨s, c, f, hf, he⟩ := h
  obtain ⟨t, d, g, hg, he'⟩ := k
  refine ⟨s ∪ t, c * d, fun i x =>
    (if i ∈ s then f i x else 1) * (if i ∈ t then g i x else 1), ?_, ?_⟩
  · intro i x y e
    dsimp only
    rw [hf i e, hg i e]
  · intro x
    dsimp only
    rw [he, he', mul_mul_mul_comm, Finset.prod_mul_distrib,
      Finset.prod_ite_mem, Finset.prod_ite_mem]
    simp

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
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

theorem push_prod_left [Finite X] [Finite Y] (f : X → X') (T : X × Y → K)
    (p : X' × Y) :
    push (Prod.map f id) T p = push f (fun x => T (x, p.2)) p.1 := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  obtain ⟨a, b⟩ := p
  simp [push_apply, Fintype.sum_prod_type, ite_and]

end

section
variable [CommSemiring K]

theorem sum_push_mul [Fintype X] [Fintype Y] (f : X → Y) (T : X → K) (g : Y → K) :
    ∑ y, push f T y * g y = ∑ x, T x * g (f x) := by
  classical
  simp_rw [push_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

theorem push_tmul [Finite X] [Finite Y] (f : X → X') (g : Y → Y')
    (T : X → K) (U : Y → K) :
    push (Prod.map f g) (tmul T U) = tmul (push f T) (push g U) := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  ext ⟨x, y⟩
  rw [push_apply, tmul_apply, push_apply, push_apply, Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x' _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y' _
  by_cases hx : f x' = x <;> by_cases hy : g y' = y <;> simp [hx, hy]

end


/-! ## Expansion -/

variable {S : Type}

theorem Separates.injective {V : View S X} (h : V.Separates) : Function.Injective V.encode :=
  fun x y he => h fun s => (V.rel_layout_encode s x y).mp (congrFun he s)

section
variable [AddCommMonoid K]

theorem Separates.expand_encode {V : View S X} (h : V.Separates) (T : X → K) (x : X) :
    V.expand T (V.encode x) = T x :=
  push_injective _ h.injective T x

theorem Separates.expand_eq_zero {V : View S X} (h : V.Separates) (T : X → K) :
    V.expand T = 0 ↔ T = 0 := by
  constructor
  · intro he
    funext x
    rw [← h.expand_encode T x, he]
    rfl
  · rintro rfl
    exact V.expand_zero

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.View
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_View_Restrictions
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Copy.lot_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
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

theorem IRes.trans {T : X → K} {U : Y → K} {P : View S Z} {u : Z → K}
    (h : V.IRes R T W U) (k : W.IRes R U P u) : V.IRes R T P u :=
  Layout.IRes.trans h k

/-- Forget information. -/
theorem ires_mono (R : Subring K) (T : X → K) {V' : View S X} (h : V' ≤ V) :
    V.IRes R T V' T :=
  ires_of_expand R T V'.layout V'.encode (by rwa [comap_encode])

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

/-- Extend each summand by local outputs indexed in layout L, retaining
the original view. The kernel must be pure (over the subring). -/
theorem ires_append [Finite X] [Finite Y] {R : Subring K} {V : View S X}
    (T : X → K) {L : Layout S Y} {k : X × Y → R}
    (hk : (V.prod L.view).Pure k) :
    V.IRes R T (V.prod L.view) (fun p => T p.1 * k p) := by
  classical
  let := Fintype.ofFinite X
  let M := V.layout.prod L
  let g := Prod.map V.encode (id : Y → Y)
  have hg : M.view.comap g = V.prod L.view := by
    ext
    simp [M, g]
  refine Layout.IRes.trans ?_ (ires_to_expand R _ M g hg.ge)
  apply Layout.ires_push_kernel
    (k := fun p => k (p.1, p.2.2) * if V.encode p.1 = p.2.1 then 1 else 0)
  · rw [comap_encode]
    apply Pure.mul
    · exact hk.pull (fun _ _ _ h => ⟨h.1, h.2.2⟩)
    · exact pure_eq V.layout.separates_view
        (fun s _ _ h => (V.rel_layout_encode s _ _).mpr h.1)
        (fun _ _ _ h => h.2.1)
  · rintro ⟨x, y⟩
    rw [push_prod_left, push_apply]
    exact Finset.sum_congr rfl fun a _ => by by_cases ha : V.encode a = x <;> simp [ha]

/-- A kernel as in `ires_append`, followed by a deterministic
change of label. -/
theorem ires_kernel_image [Fintype X] [Finite Y] [Finite Z] {R : Subring K}
    {V : View S X} {W : View S Y} {L : Layout S Z} {f : X → Y} [DecidableEq Y]
    {T : X → K} {U : Y × Z → K} {k : X × Z → R}
    (hf : W.comap f ≤ V) (hk : (V.prod L.view).Pure k)
    (h : ∀ y z, U (y, z) = ∑ x with f x = y, T x * k (x, z)) :
    V.IRes R T (W.prod L.view) U := by
  have e : U = push (Prod.map f id) (fun p => T p.1 * k p) := by
    funext ⟨y, z⟩
    rw [push_prod_left, push_apply_filter]
    exact h y z
  rw [e]
  exact (ires_append T hk).trans (ires_push R _ _ (prod_mono hf le_rfl))

/-- At a center, pull back the coefficients nondeterministically
along *any* map of labels, summing unrestrictedly over the preimages.
(For genuine holds outside the center, local data may only be forgotten.) -/
theorem ires_center_comap [Zero S] [Finite X] [Finite Y] (R : Subring K)
    (V : View S X) (f : Y → X) (T : X → K) :
    V.center.IRes R T (V.comap f).center (T ∘ f) := by
  classical
  let := Fintype.ofFinite Y
  let k (p : X × Y) : R := if f p.2 = p.1 then 1 else 0
  have hk : (V.center.prod (Layout.atom 0 Y).view).Pure k := by
    apply Has.pure (s := 0)
    intro p q h
    exact congrArg k (Prod.ext (h.1.2 rfl) (h.2 rfl))
  apply (ires_append T hk).trans
  have e : (fun p => T p.1 * k p) = push (fun y => (f y, y)) (T ∘ f) := by
    funext ⟨x, y⟩
    rw [push_apply, Finset.sum_eq_single y]
    · by_cases h : f y = x <;> simp [k, h]
    · intro b _ hb; simp [hb]
    · simp
  rw [e]
  exact ires_of_push R _ _ fun _ _ _ h => ⟨h.1.1, h.2⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.View

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

open OAI.NumberTheory.ExtendedRiemannHypothesis View

variable {S X Y K : Type} [CommRing K] [Finite X] [Finite Y] {R : Subring K}

theorem ires_expand (R : Subring K) (L : Layout S X) (T : X → K) :
    L.IRes R T L.view.layout (L.view.expand T) := by
  simpa only [push_id] using ires_to_expand R T L id (V := L.view) le_rfl

theorem ires_of_expansion (R : Subring K) (L : Layout S X) (T : X → K) :
    L.view.layout.IRes R (L.view.expand T) L T := by
  simpa only [push_id] using ires_of_expand R T L id (V := L.view) le_rfl

end OAI.NumberTheory.Transcendence.Tensor.Layout
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_View_API
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instT2Space _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instTopologicalSpace _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Copy.lot_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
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

@[gcongr]
theorem cost_mono {V' : View S X} (h : V ≤ V') (T : X → K) :
    p.cost V T ≤ p.cost V' T :=
  p.cost_le_of_ires p.toFlexPrice.integral_bot (ires_mono _ T h)

theorem cost_push (T : X → K) (f : X → Y) (h : V'.comap f ≤ V) :
    p.cost V' (push f T) ≤ p.cost V T :=
  p.cost_le_of_ires p.toFlexPrice.integral_bot (ires_push _ T f h)

theorem cost_comap (V : View S Y) (f : X → Y) (T : X → K) :
    p.cost (V.comap f) T = p.cost V (push f T) :=
  le_antisymm
    (p.cost_le_of_ires p.toFlexPrice.integral_bot (ires_of_push _ T f le_rfl))
    (p.cost_push T f le_rfl)

theorem cost_center_comap [Zero S] (V : View S X) (f : Y → X) (T : X → K) :
    p.cost (V.comap f).center (T ∘ f) ≤ p.cost V.center T :=
  p.cost_le_of_ires p.toFlexPrice.integral_bot (ires_center_comap _ V f T)

end

/-! ## Realizations and placement -/

section
variable [Finite X] [Finite Y]

theorem cost_view (L : Layout S X) (T : X → K) :
    p.cost L.view T = p.val L T :=
  le_antisymm
    (p.val_le_of_ires p.toFlexPrice.integral_bot (Layout.ires_expand _ L T))
    (p.val_le_of_ires p.toFlexPrice.integral_bot (Layout.ires_of_expansion _ L T))

theorem cost_realize (L : Layout S Y) (f : X → Y) {V : View S X}
    (h : L.view.comap f = V) (T : X → K) :
    p.cost V T = p.val L (push f T) := by
  rw [← h, cost_comap, cost_view]

end

/-! ## Kernels -/

/-! ## Basic values -/

section
variable [Finite X] {V : View S X}

theorem cost_eq_bot {T : X → K} : p.cost V T = ⊥ ↔ V.expand T = 0 :=
  p.val_eq_bot

theorem cost_eq_bot_of_separates (h : V.Separates) {T : X → K} :
    p.cost V T = ⊥ ↔ T = 0 :=
  p.cost_eq_bot.trans (h.expand_eq_zero T)

@[simp]
theorem cost_zero (V : View S X) : p.cost V 0 = ⊥ :=
  p.cost_eq_bot.mpr V.expand_zero

theorem cost_atom_one (s : S) (X : Type) [Finite X] [Nonempty X] :
    p.cost (atom s X) 1 = 0 := by
  rw [← Layout.view_atom, cost_view]
  exact p.val_one _

end

/-! ## Products -/

theorem cost_tmul [Finite X] [Finite Y] (V : View S X) (V' : View S Y)
    (T : X → K) (U : Y → K) :
    p.cost (V.prod V') (tmul T U) = p.cost V T + p.cost V' U := by
  have h : (V.layout.prod V'.layout).view.comap (Prod.map V.encode V'.encode) =
      V.prod V' := by ext; simp
  rw [cost_realize _ _ _ h, push_tmul, p.val_tmul]
  rfl

theorem cost_prod_one [Finite X] [Finite Y] (V : View S X) (V' : View S Y) :
    p.cost (V.prod V') 1 = p.cost V 1 + p.cost V' 1 := by
  simpa only [show tmul (1 : X → K) (1 : Y → K) = 1 from
    funext fun _ => one_mul _] using p.cost_tmul V V' 1 1

end Price
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_View_Sum
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instT2Space _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Copy.lot_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Folding and shared labels on views
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

open View

variable {S K X I : Type} [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}
    [Finite X] [Fintype I] (p : Price W v) {V : View S X} {s : Finset S}

/-- Price of a shared label, written as a view. -/
theorem cost_copies (hs : s.Nonempty) (X : Type) [Finite X] [Nonempty X] :
    p.cost (copies s (id : X → X)) 1 = ↑(W s * Real.log (Nat.card X)) := by
  classical
  let := Fintype.ofFinite X
  let V := copies s (id : X → X)
  have e : V.expand 1 = ∑ x, fun y => if y = V.encode x then 1 else (0 : K) := by
    funext y
    simp [expand, push_apply, eq_comm]
  change p.cost V 1 = _
  rw [cost, e, p.val_label_soft hs, soft_const, zero_add, Nat.card_eq_fintype_card]
  · rw [supp_layout]
    exact supp_copies ..
  · intro a ha i j h
    exact (V.rel_layout_encode a i j).mp h ha

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Label_CenteredPrice
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pricing centered label tensors

Specialize the cost API to a tensor presented as a sum of basis terms,
coefficient one, including a copy of the full label of the term at the
origin (so no cancellation). For any finite nonempty collection of
labels this yields a finite, nonnegative price `Price.center`.

Here we work at the generality of abstract site sets, leaving plane
geometry to later modules.
-/

section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

lemma lift_unbotD {x : WithBot ℝ} (hx : x ≠ ⊥) : (↑(x.unbotD 0) : WithBot ℝ) = x := by
  lift x to ℝ using hx; rfl

namespace Price

variable {S E F K : Type} [Zero S] [Field K] {w : Finset S → ℝ}
  {v : AbsoluteValue K ℝ} (p : Price w v) [Finite E] [Finite F]

lemma cost_center_ne_bot [Nonempty E] (V : View S E) : p.cost V.center 1 ≠ ⊥ :=
  (p.cost_eq_bot_of_separates V.separates_center).not.mpr one_ne_zero

lemma coe_center [Nonempty E] (V : View S E) :
    (↑(p.center V) : WithBot ℝ) = p.cost V.center 1 :=
  lift_unbotD (p.cost_center_ne_bot V)

@[simp]
lemma center_center (V : View S E) : p.center V.center = p.center V := by
  simp [center]

lemma center_isEmpty [IsEmpty E] (V : View S E) : p.center V = 0 := by
  rw [center, show (1 : E → K) = 0 from Subsingleton.elim .., cost_zero, WithBot.unbotD_bot]

@[simp]
lemma center_bot : p.center (⊥ : View S E) = 0 := by
  cases isEmpty_or_nonempty E
  · exact p.center_isEmpty ⊥
  · simp [center, cost_atom_one]

@[gcongr]
lemma center_mono {V W : View S E} (h : V ≤ W) :
    p.center V ≤ p.center W := by
  cases isEmpty_or_nonempty E
  · simp [center_isEmpty]
  exact WithBot.unbotD_mono (p.cost_center_ne_bot V) (p.cost_mono (View.center_mono h) 1)

lemma center_nonneg (V : View S E) : 0 ≤ p.center V :=
  p.center_bot.symm.trans_le (p.center_mono bot_le)

/-- Restrict or even repeat terms as desired, thanks to their labels
at the center. -/
lemma center_comap_le (V : View S E) (f : F → E) :
    p.center (V.comap f) ≤ p.center V := by
  cases isEmpty_or_nonempty F
  · rw [center_isEmpty]; exact p.center_nonneg V
  exact WithBot.unbotD_mono (p.cost_center_ne_bot _) (p.cost_center_comap V f 1)

/-- Equality of price on repeating labels (if surjective). -/
lemma center_comap (V : View S E) (f : F → E) (hf : Function.Surjective f) :
    p.center (V.comap f) = p.center V := by
  refine le_antisymm (p.center_comap_le ..) ?_
  obtain ⟨g, hg⟩ := hf.hasRightInverse
  simpa only [View.comap_comap, show f ∘ g = id from funext hg, View.comap_id]
    using p.center_comap_le (V.comap f) g

lemma center_comap_equiv (V : View S E) (f : F ≃ E) :
    p.center (V.comap f) = p.center V :=
  p.center_comap V f f.surjective

lemma center_prod [Nonempty E] [Nonempty F] (V : View S E) (W : View S F) :
    p.center (V.prod W) = p.center V + p.center W := by
  rw [← WithBot.coe_eq_coe, WithBot.coe_add,
    coe_center, coe_center, coe_center, View.center_prod, cost_prod_one]

/-- Contexts with coupled labels do not cost more than independent ones. -/
lemma center_sup_le (V W : View S E) :
    p.center (V ⊔ W) ≤ p.center V + p.center W := by
  cases isEmpty_or_nonempty E
  · simp [center_isEmpty]
  rw [← center_prod]
  exact p.center_comap_le (V.prod W) (fun e => (e, e))

variable [DecidableEq S]

lemma center_copies (E : Type) [Finite E] (s : Finset S) :
    p.center (View.copies s (id : E → E)) = w (insert 0 s) * Real.log (Nat.card E) := by
  cases isEmpty_or_nonempty E
  · simp [center_isEmpty]
  have e : (View.copies s (id : E → E)).center = View.copies (insert 0 s) id := by
    ext; simp only [View.rel_center, View.rel_copies, id_eq,
      Finset.mem_insert, or_imp]; exact and_comm
  rw [← WithBot.coe_eq_coe, coe_center, e, cost_copies p (Finset.insert_nonempty ..)]

lemma center_copies_le (s : Finset S) (x : E → F) :
    p.center (View.copies s x) ≤ w (insert 0 s) * Real.log (Nat.card F) := by
  rw [← p.center_copies]
  exact p.center_comap_le (View.copies s id) x

lemma center_copy_le (s : S) (x : E → F) :
    p.center (View.copy s x) ≤ w {0, s} * Real.log (Nat.card F) := by
  simpa only [View.copies_singleton] using p.center_copies_le {s} x

end Price
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Primes_Digit_Box
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Counting by width; injectivity of reduction on width boxes

If a norm is large enough that a difference cannot fit in the ideal,
the box injects into the quotient.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open NumberField Module

variable {K : Type*} [Field K] [NumberField K] {x y : 𝓞 K} {h : ℝ}

lemma absNorm_span_eq_prod (x : 𝓞 K) :
    (Ideal.absNorm (Ideal.span {x}) : ℝ) =
      ∏ v : InfinitePlace K, v x ^ v.mult := by
  rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int, Ideal.absNorm_span_singleton,
    Nat.cast_natAbs]
  norm_cast

lemma WidthLE.absNorm_span_le (hx : WidthLE x h) :
    Ideal.absNorm (Ideal.span {x}) ≤ Real.exp (finrank ℚ K * h) := by
  rw [absNorm_span_eq_prod, Real.exp_nat_mul, ← InfinitePlace.sum_mult_eq,
    ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod (fun v _ => pow_nonneg (apply_nonneg v _) _)
    (fun v _ => pow_le_pow_left₀ (apply_nonneg v _) (hx.place v) _)

/-- Reduction modulo an ideal with sufficiently large norm is injective on a width box. -/
lemma WidthLE.eq_of_sub_mem (hx : WidthLE x h) (hy : WidthLE y h) {I : Ideal (𝓞 K)}
    (hi : Real.exp (finrank ℚ K * (h + Real.log 2)) < Ideal.absNorm I) (he : x - y ∈ I) :
    x = y := by
  by_contra hne
  have hp : 0 < Ideal.absNorm (Ideal.span {x - y}) := by
    rwa [Nat.pos_iff_ne_zero, Ne, Ideal.absNorm_eq_zero_iff,
      Ideal.span_singleton_eq_bot, sub_eq_zero]
  have hle := Nat.le_of_dvd hp (Ideal.absNorm_dvd_absNorm_of_le
    ((Ideal.span_singleton_le_iff_mem I).mpr he))
  exact not_le_of_gt hi ((Nat.cast_le.mpr hle).trans (hx.sub_same hy).absNorm_span_le)

private lemma box_bound (K : Type*) [Field K] [NumberField K] (h : ℝ) :
    Finite (WidthBox K h) ∧
    Nat.card (WidthBox K h) ≤ (2 * Real.exp h + 1) ^ finrank ℚ K := by
  let m := ⌊2 * Real.exp h⌋₊ + 1
  have hm : 2 * Real.exp h < m := by
    simpa [m] using Nat.lt_floor_add_one (2 * Real.exp h)
  let I : Ideal (𝓞 K) := Ideal.span {(m : 𝓞 K)}
  have e : Ideal.absNorm I = m ^ finrank ℚ K := by
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank]
  have hi : Real.exp (finrank ℚ K * (h + Real.log 2)) < Ideal.absNorm I := by
    rw [e, Nat.cast_pow, Real.exp_nat_mul, Real.exp_add, Real.exp_log (by norm_num), mul_comm]
    exact pow_lt_pow_left₀ hm (by positivity) Module.finrank_pos.ne'
  have : Finite (𝓞 K ⧸ I) := Nat.card_pos_iff.mp (show 0 < Ideal.absNorm I from
    Nat.cast_pos.mp ((Real.exp_pos _).trans hi)) |>.2
  let f : WidthBox K h → 𝓞 K ⧸ I := fun x => Ideal.Quotient.mk I x.val
  have hinj : Function.Injective f := fun x y he =>
    Subtype.ext (x.prop.eq_of_sub_mem y.prop hi (Ideal.Quotient.eq.mp he))
  refine ⟨Finite.of_injective f hinj, ?_⟩
  have hc : Nat.card (WidthBox K h) ≤ Ideal.absNorm I :=
    show _ ≤ Nat.card (𝓞 K ⧸ I) from Nat.card_le_card_of_injective f hinj
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [e, Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity)
    (by simpa [m] using Nat.floor_le (by positivity : 0 ≤ 2 * Real.exp h)) _

instance instFiniteWidthBox : Finite (WidthBox K h) := (box_bound K h).1

instance instNonemptyWidthBox : Nonempty (WidthBox K h) := ⟨0, WidthLE.zero⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Primes_Digit_Residue
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.S_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.budget_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.cell_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.charge_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.h_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.res_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.s_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.v_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.x_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.TagTest.project_l _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.TagTest.project_toCoreTest _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.charge_comap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Digit reductions

* The residue field is `ZMod P.q`.
* Reduction at one precision can be truncated to any earlier precision.
* Each new layer is an additive copy of the residue field by multiplication
  by the corresponding `β`.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime

open NumberField

variable {K : Type} [Field K] [NumberField K] (P : DigitPrime K)

lemma surjective_red (j) : Function.Surjective (P.red j) :=
  fun x => ⟨_, P.red_rep j x⟩

/-! ### The residue field -/

/-! ### Truncation -/

lemma trunc_surjective {j n} (hj : j ≤ n) : Function.Surjective (P.trunc hj) :=
  ZMod.ringHom_surjective _

@[simp] lemma trunc_red {j n} (hj : j ≤ n) (x) :
    P.trunc hj (P.red n x) = P.red j x := by
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective (P.red n x)
  have d : P.β n ∣ k - x := P.red_eq_zero.mp (by rw [map_sub, map_intCast, hk, sub_self])
  have := P.red_eq_zero.mpr ((P.β_dvd_β hj).trans d)
  rw [map_sub, map_intCast] at this
  rw [← hk, map_intCast]
  exact sub_eq_zero.mp this

@[simp] lemma trunc_trunc {i j n} (hi : i ≤ j) (hj : j ≤ n) (x) :
    P.trunc hi (P.trunc hj x) = P.trunc (hi.trans hj) x := by
  obtain ⟨x, rfl⟩ := P.surjective_red n x
  simp

/-! ### Layers -/

lemma layer_res (j x) : P.layer j (P.res x) = P.red (j + 1) (P.β j * x) :=
  P.red_β_mul_eq.mpr (P.res_repOne _)

lemma layer_injective (j) : Function.Injective (P.layer j) := by
  intro x y h
  have := P.red_β_mul_eq.mp h
  rwa [P.res_repOne, P.res_repOne] at this

lemma layer_exact (j) : Function.Exact (P.layer j) (P.trunc (Nat.le_succ j)) := by
  intro y
  constructor
  · obtain ⟨y, rfl⟩ := P.surjective_red _ y
    rw [P.trunc_red, P.red_eq_zero]
    rintro ⟨x, rfl⟩
    exact ⟨P.res x, P.layer_res j x⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨x, rfl⟩ := P.surjective_res x
    rw [P.layer_res, P.trunc_red, map_mul, P.red_β, zero_mul]

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Read_FiniteRead
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.width_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Price.center_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Price.center_center _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Price.cost_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.center_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.center_center _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_id _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_empty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copy_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copy_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.expand_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.has_center_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.has_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.join_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.join_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.map_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.map_id _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_finset_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.separates_center _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.separates_map_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_layout _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_map _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite-read API

We isolate the core finite-read conclusions for centered tensors. All prices are
cold, and the context label type is finite nonempty at each evaluation.

Only one read has to be evaluated at a time here. In particular we only state
convexity in the single scale. A simultaneous read of many signals on a common
profile is a single read in a product alphabet.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

namespace ColdPrice

export FiniteRead (baseline_eq readCost_mask readCost_nonneg readCost_zero readCost_sub_le
  convexOn_readCost readCost_diag readCost_prod_fst readCost_prod_snd readCost_swap le_cost_read)

variable [FiniteRead]
variable {K E G : Type} [Field K] (p : ColdPrice K)
variable [Finite E] [Nonempty E] [AddCommGroup G] [Finite G]
variable (V : View Plane E) (x : E → G)

theorem readCost_mono : Monotone (p.readCost V x) := by
  intro f g h
  apply sub_nonpos.mp
  simpa only [sup_eq_right.mpr h, sub_self, mul_zero] using p.readCost_sub_le V x f g

theorem readCost_le (f : Profile) :
    p.readCost V x f ≤ Real.log (Nat.card G) * f.mass := by
  simpa [sup_eq_left.mpr f.zero_le, p.readCost_zero] using p.readCost_sub_le V x f 0

end ColdPrice

namespace ColdPrice.Valid

export ReadKnowledge (holds const of_read map add biadd sup)

variable {K E G : Type} [Field K] {p : ColdPrice K}
variable [AddCommGroup G] [Finite G]
variable {V : View Plane E} {x y : E → G} {f g : Profile}

theorem eq_zero [Finite E] [Nonempty E] (hx : p.Valid V x f) : p.readCost V x f = 0 :=
  hx V id le_sup_left

/-- Knowledge passes to any extension. -/
theorem pull {D : Type} {W : View Plane D} {j : D → E}
    (hx : p.Valid V x f) (hj : V.comap j ≤ W.center) :
    p.Valid W (x ∘ j) f := by
  intro _ _ _ U i hi
  exact hx U (j ∘ i) fun _ _ _ h => hj ⟨hi h, fun hs => congrArg i (h.2 hs)⟩

theorem read {ι H : Type} [Finite ι] [AddCommGroup H] (hx : p.Valid V x f)
    (y : E → H) (t : ι → Finset Plane) :
    p.Valid (V.read y t) (x ∘ Shares.base) f :=
  hx.pull ((V.comap_le_read y t).trans le_sup_left)

theorem mono [FiniteRead] (hx : p.Valid V x g) (h : f ≤ g) :
    p.Valid V x f := by
  intro _ _ _ W j hj
  exact le_antisymm ((p.readCost_mono W _ h).trans (hx W j hj).le) (p.readCost_nonneg ..)

variable [ReadKnowledge]

theorem neg (hx : p.Valid V x f) : p.Valid V (-x) f :=
  hx.map (-AddMonoidHom.id G)

end ColdPrice.Valid

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_DigitSum_Carry
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_neg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_pair _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_smul _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Shares.mapBase_base _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Shares.mapBase_part _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The carry at full precision

We convert progress all the way to depth `N` into a winning admissible
instance. This is where we actually share the accumulator, thus collecting
the read cost that has been counted hypothetically in the ledger. To also
verify the tag condition, we need to encode the full accumulator, not just
its reduction. So a carry gets sent too. It's cheap to send — this is what
the tight accumulator width schedule was for.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum

open NumberField Primes Real
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K}
variable {sa : ScaleParams} {s : Scale Q.q sa}
variable {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
variable {D n : ℕ} {r : ReadFrame}
variable {E ι : Type}

noncomputable section

variable {y w : Fin n → E → 𝓞 K}

/-- A carry fits in the box and completes the residue read
into an integer decomposition. -/
private lemma exists_carry (hw : ∀ i t, WidthLE (w i t) (accWidth Q s s.N)) :
    ∃ c : Extended Q s w → Fin n → Box Q s, Decomposition c := by
  suffices hc : ∀ (z : Extended Q s w) (i), ∃ b : Box Q s,
      w i z.base = (∑ j, liftPart i j z) + Q.β s.N * b.val by
    choose c hc using hc
    refine ⟨c, fun i => funext fun z => ?_⟩
    rw [Pi.add_apply, Finset.sum_apply]
    exact hc z i
  intro z i
  let x := w i z.base - ∑ j, liftPart i j z
  have hd : Q.β s.N ∣ x := by
    rw [← Q.red_eq_zero]
    unfold x
    rw [map_sub, map_sum]
    simp_rw [liftPart, Q.red_rep]
    rw [← Finset.sum_apply, ← finsum_eq_sum_of_fintype, z.sum_part, residue, sub_self]
  have hu : WidthLE (∑ j, liftPart i j z) (s.N * Q.c + Q.C + log 3) := by
    simpa using WidthLE.sum (f := fun j => liftPart i j z) (s := Finset.univ)
      (fun _ _ => Q.width_rep _ _)
  have ht : WidthLE (Q.div s.N x) (carryWidth Q s.m) := by
    apply (Q.width_div s.N ((hw i z.base).sub hu)).mono
    rw [accWidth, credit_end, carryWidth, carryOverhead]
    rcases max_choice (s.N * Q.c + slack s.m + 2)
      (s.N * Q.c + Q.C + log 3) with h | h <;>
      rw [h] <;> linarith [Q.C_pos, slack_nonneg s.m,
        log_nonneg (by norm_num : (1 : ℝ) ≤ 3)]
  refine ⟨⟨Q.div s.N x, ht⟩, ?_⟩
  change _ = _ + Q.β s.N * Q.div s.N x
  rw [Q.mul_div hd]
  exact (add_sub_cancel ..).symm

section
variable [Finite E] [Fintype ι] {V : View Plane E} {a : ι → Low Q E}
variable {c : Extended Q s w → Fin n → Box Q s}

private lemma admissible (prog : Progress s H J D r s.N V a y w)
    (hr : r.Good) (hc : Decomposition c)
    (C : ℕ) (hC : D + 3 ≤ C)
    (hy : outputWidth Q s.m ≤ s.m * Q.c + C * √(log s.m)) :
    Admissible Q s C (close V r c) (fun i => (a i).comap Shares.base)
      (fun i => y i ∘ Shares.base) := by
  have hclose : V.comap Shares.base ≤ (close V r c).center :=
    (V.comap_le_read _ _).trans (le_sup_left.trans le_sup_left)
  refine ⟨(prog.low.pull hclose).mono ?_ ?_, fun i z => (prog.output i z.base).mono hy, ?_⟩
  · rw [Scale.N, Nat.cast_mul, Nat.cast_pow, mul_mul_mul_comm, ← pow_two, ← pow_add]
    have : (1 : ℝ) ≤ s.b := by exact_mod_cast s.b_pos
    gcongr
    norm_num
  · calc
      _ ≤ (s.m : ℝ) ^ 3 * (s.m : ℝ) ^ D := by gcongr; exact s.N_le
      _ ≤ _ := by
        rw [mul_comm, ← pow_add]
        exact pow_le_pow_right₀ (by exact_mod_cast s.m_pos) hC
  intro k _ A t ht i P hP
  rcases hr.placement P hP with ⟨u, hu, hg⟩ | ⟨x, hx, rfl, hs, hj⟩
  · -- An anchor suffices.
    exact ht.available.pass (View.Has.holds fun _ _ h => prog.has i u hu (hclose h)) hg
  -- Otherwise, combine tag on `w−y` from ledger with availability
  -- of every term in the decomposition of `w`.
  have hdiff : A.Pass s.m (t.eval ((w i - y i) ∘ Shares.base)) (.of x) :=
    prog.tag (t.project _) (ht.project hclose) i x hx hs
  suffices hw : A.Pass s.m (t.eval (w i ∘ Shares.base)) (.of x) by
    have h := hw.sub hdiff
    rw [← map_sub] at h
    convert h using 2
    all_goals try with_reducible_and_instances rfl
    exact funext fun _ => (sub_sub_cancel ..).symm
  rw [hc i, map_add, map_sum]
  apply SpectralAlgebra.Pass.add
  · refine A.pass_sum fun j _ => ?_
    obtain ⟨u, hu, hg⟩ := hj j
    refine ht.available.pass (View.Has.holds fun z z' h => ?_) hg
    have ez : z.part j = z'.part j := V.has_read_part _ _ j u hu h.1.1
    rw [liftPart, liftPart, ez]
  · have haxis : ((3 / 4 : ℝ) : EReal) < (Momentum.of x).coord axis := by
      rw [Momentum.of_coord, axis_inner, hs, EReal.coe_lt_coe_iff]
      norm_num
    refine ht.available.pass (View.Has.holds fun z z' h => ?_) haxis
    rw [h.1.2 rfl]

private lemma gain_bound [Nonempty E] [NeZero n] [FiniteRead]
    (prog : Progress s H J D r s.N V a y w) (c : Extended Q s w → Fin n → Box Q s) :
    quota Q s D s.N - s.N * log Q.q * r.F.mass - log (Nat.card (Box Q s)) ≤
      gain H J (close V r c) (fun i => (a i).comap Shares.base) (fun i => y i ∘ Shares.base) := by
  -- Bound H, paying to send the carry.
  have hH := (H.center_sup_le (V.read (residue Q s.N w) r.shares) _).trans
    (add_le_add le_rfl (H.center_copy_le axis c))
  rw [OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.width_pair, dist_zero_left, norm_axis, one_mul,
    log_card_fin_fun] at hH
  have hread := H.readCost_le V (residue Q s.N w) r.F
  rw [log_card_vec] at hread
  -- Bound J from below by discarding the carry.
  have hJ :
      J.center ((V.withFinal a y).read (residue Q s.N w) r.shares) ≤
        J.center ((close V r c).withFinal (fun i => (a i).comap Shares.base)
          (fun i => y i ∘ Shares.base)) := by
    apply J.center_mono
    rintro _ _ _ ⟨⟨⟨⟨hV, hshare⟩, _⟩, hl⟩, hy⟩
    exact ⟨⟨⟨hV, hl⟩, hy⟩, hshare⟩
  -- Both bounds include a read; as planned, their baselines cancel.
  have base : ∀ G : Type, [AddCommGroup G] → [Finite G] →
      H.baseline G r.shares = J.baseline G r.shares := by
    intro G _ _
    rw [H.baseline_eq, J.baseline_eq]
  have hp := prog.price
  rw [ReadFrame.F, H.readCost_mask, Price.maskCost, base] at hread
  rw [ReadFrame.F, J.readCost_mask, Price.maskCost] at hp
  rw [gain, le_div_iff₀ (by exact_mod_cast NeZero.pos n), charge_comap, ReadFrame.F]
  unfold close at hJ ⊢
  linear_combination hH + hread + hJ + hp

end

/-- Convert a ledger that reached depth `N` into a winning construction. -/
lemma unboundedGain_of_full_precision [FiniteRead] (D : ℕ)
    (h : ∀ᶠ s in Scale.large Q.q sa, ∀ r : ReadFrame, r.Good →
      ∃ (n : ℕ) (_ : NeZero n), Attainable Q s H J D r n s.N) :
    UnboundedGain Q sa H J := by
  obtain ⟨C, hC⟩ := exists_nat_gt (max Q.c (D + 3 : ℝ))
  rw [max_lt_iff] at hC
  refine ⟨C, fun R => ?_⟩
  filter_upwards [h, eventually_margin_q846 Q D R,
    Scale.tendsto_m.eventually (eventually_outputWidth_le Q hC.1)]
    with s hs ⟨r, hr, hm⟩ hy
  obtain ⟨n, _, E, _, _, ι, _, V, a, y, w, prog⟩ := hs r hr
  obtain ⟨c, hc⟩ := exists_carry prog.width
  exact ⟨_, inferInstance, inferInstance, ι, inferInstance, n, inferInstance,
    close V r c, _, _, admissible prog hr hc C (by exact_mod_cast hC.2.le) hy,
    hm.trans (gain_bound prog c)⟩

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_Geometry_Decompose
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Support representations

Every nonnegative positively homogeneous PL function is
* the support of a cell, if convex (`PL.Cvx`, i.e., represented as a finite
  maximum of affine functions);
* in general, a finite minimum of supports;
* convertible into a support by adding a support (DC).

The DC correction can be taken in common for a finite family.
This is the step needed for common Minkowski addition in the finite-read costs proof.
-/

section
noncomputable section
open scoped Classical RealInnerProductSpace
open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
namespace PL

variable {f : PL}

/-- Every finite-read profile has a list representation. -/
lemma Homog.exists_cell_inf' (hf : f.Homog) (hn : 0 ≤ f) :
    ∃ (s : Finset Cell) (hs : s.Nonempty), f = s.inf' hs Cell.support := by
  obtain ⟨s, hs, h, rfl⟩ := hf.exists_inf'_cvx
  have each (g) (hg : g ∈ s) : ∃ K : Cell, K.support = g :=
    (h g hg).1.exists_cell (h g hg).2 (hn.trans (Finset.inf'_le id hg))
  choose! K hK using each
  refine ⟨s.image K, hs.image _, ?_⟩
  rw [Finset.inf'_image]
  exact (Finset.inf'_congr hs rfl hK).symm

end PL

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Read_Representation
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFiniteWidthBox _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.width_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.width_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.cell_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_neg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_smul _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Representing profiles by masks

Every profile (nonnegative homogeneous PL function) has a finite mask
representation as in the definition of a finite read. Rather than the
cone-wise Lipschitz argument we use the convex decomposition theory in
`Pressure.PL`, as our definition of PL directly generates by lattice
operations from affine functions.

We also give calculus with the profile mass and mask constructions.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Profile

open MeasureTheory OAI.NumberTheory.Transcendence.Tensor
open scoped Pointwise

section mass
variable (f g : Profile)

lemma integrable : Integrable f angular := f.continuous.integrable_angular

theorem mass_mono : Monotone mass :=
  fun f g => integral_mono f.integrable g.integrable

theorem mass_scale {a : ℝ} (ha : 0 ≤ a) : (f.scale a).mass = a * f.mass := by
  simp_rw [mass, scale_apply _ ha]
  exact integral_const_mul ..

end mass

section span

@[simp]
theorem span_insert_zero (s : Finset Plane) : span (insert 0 s) = span s := by
  rw [span, Cell.hull_insert, Cell.seg_zero, sup_eq_right.mpr (Cell.zero_le _)]
  rfl

end span

/-- Every profile can be implemented by a finite, nonempty mask family. -/
theorem exists_mask (f : Profile) :
    ∃ (ι : Type) (_ : Finite ι) (_ : Nonempty ι) (s : ι → Finset Plane), mask s = f := by
  obtain ⟨t, ht, eq⟩ := f.homog.exists_cell_inf' f.nonneg
  have : Nonempty t := ht.coe_sort
  refine ⟨t, inferInstance, inferInstance, fun K => K.1.vertices, eq_of_forall_le_iff ?_⟩
  intro g
  rw [le_mask]
  simp_rw [span_vertices]
  change (∀ K : t, g.toPL ≤ K.1.support) ↔ g.toPL ≤ f.toPL
  rw [eq]
  simp

end OAI.NumberTheory.ExtendedRiemannHypothesis.Profile
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_DigitSum_Diagonal
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFiniteWidthBox _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instNonemptyWidthBox _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_neg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_pair _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_smul _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Band.card_div _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Band.card_single _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Initializing with output labels

We set the outputs `y` by concatenating two blocks: the first `m` digits
and a box of `extra m` further digits. The alphabet is the product of the
two blocks (over all lanes), and we hold the pair at each anchor.

For the hypothetical read appearing in the ledger, initially we just read
the first block. The price can be evaluated directly on this diagonal,
with the extra block as an independent factor. We keep all the final
copies present (in the manuscript's assembly estimate, one keeps just
the extra block). As `y` is a faithful encoding, this just means holding
the two blocks at the final site as well.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum

open NumberField Primes Real
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {K : Type} [Field K] [NumberField K] (Q : DigitPrime K)

section label

variable (m n : ℕ)

variable {n}

private lemma red_output (t : Label Q m n) (i : Fin n) :
    Q.red m (output Q m i t) = t.1 i := by
  rw [output, map_add, Q.red_rep, map_mul, Q.red_β, zero_mul, add_zero]

private lemma output_injective : Function.Injective
    (fun t : Label Q m n => fun i => output Q m i t) := by
  intro t u h
  have h₀ : t.1 = u.1 := by
    funext i
    rw [← red_output, ← red_output, show output Q m i t = output Q m i u from congrFun h i]
  refine Prod.ext h₀ ?_
  funext i
  have e : output Q m i t = output Q m i u := congrFun h i
  rw [output, output, h₀] at e
  have h₁ := mul_left_cancel₀ (Q.β_ne_zero m) (add_left_cancel e)
  simpa using congrArg (Q.red (extra m)) h₁

private lemma output_width (i : Fin n) (t : Label Q m n) :
    WidthLE (output Q m i t) (outputWidth Q m) := by
  apply (WidthLE.add (Q.width_rep _ _) ((Q.width_β m).mul (Q.width_rep _ _))).mono
  have h := mul_nonneg (Nat.cast_nonneg (extra m)) Q.c_pos.le
  rw [outputWidth, add_le_add_iff_right]
  exact max_le (by linarith [Q.C_pos]) (by linarith)

variable (n)

variable (a : Finset Plane)

private lemma rel_diagonal (u : Plane) (x y : Label Q m n) :
    (diagonal Q m n a).rel u x y ↔ (u ∈ a → x = y) := by
  simp only [diagonal, View.rel_prod, View.rel_copies, id_eq, Prod.ext_iff, imp_and]

private lemma final_diagonal :
    (diagonal Q m n a).withFinal (emptyLows Q m n) (output Q m) =
      diagonal Q m n (insert finalSite a) := by
  ext
  simp only [View.withFinal, View.rel_sup, View.rel_withLows, rel_diagonal,
    IsEmpty.forall_iff, and_true, View.rel_copy, (output_injective Q m).eq_iff,
    Finset.mem_insert, or_imp]
  exact and_comm

private lemma price_diagonal {k : Type} [Field k] (p : ColdPrice k) :
    p.center (diagonal Q m n a) =
      (Cell.hull a).width * (n * (m * log Q.q)) +
        (Cell.hull a).width * (n * (extra m * log Q.q)) := by
  rw [diagonal, p.center_prod, p.center_copies, p.center_copies, Cell.width_hull,
    log_card_vec, log_card_vec]

private lemma price_read {k : Type} [Field k] (p : ColdPrice k) [FiniteRead] (f : Profile) :
    p.readCost (diagonal Q m n a) (residue Q m (output Q m)) f =
      n * (m * log Q.q) * ((f ⊔ Profile.span a).mass - (Profile.span a).mass) := by
  have e : residue (n := n) Q m (output Q m) = id ∘ Prod.fst :=
    funext fun _ => funext fun _ => red_output ..
  rw [e, diagonal, p.readCost_prod_fst, p.readCost_diag, log_card_vec]

end label

private lemma span_mass (a : Finset Plane) :
    (Profile.span a).mass = (Cell.hull a).width :=
  (Cell.width_eq_angular _).symm

variable {Q} {sa : ScaleParams} {s : Scale Q.q sa}
variable {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)} {D n : ℕ} {r : ReadFrame}

/-- Initialize with two blocks, held on the same set of anchors. -/
lemma attainable_initial [FiniteRead] (fit : Fits Q D s) (hr : r.Good) :
    Attainable Q s H J D r n s.m := by
  refine ⟨Label Q s.m n, inferInstance, inferInstance, Empty, inferInstance,
    diagonal Q s.m n r.anchors, emptyLows Q s.m n, output Q s.m, output Q s.m, {
      low := ?_
      has i u hu := fun _ _ h => congrArg _ ((rel_diagonal ..).mp h hu)
      output := output_width Q s.m
      width i e := (output_width Q s.m i e).mono fit.initial
      tag _ _ _ _ _ _ := by simp
      price := ?_
    }⟩
  · constructor
    · exact fun i => i.elim
    · rw [Fintype.sum_empty]; positivity
    · rw [Fintype.card_empty, Nat.cast_zero]; positivity
    all_goals exact fun i => i.elim
  rw [final_diagonal, price_diagonal, price_diagonal, price_read, span_mass, charge,
    Fintype.sum_empty, sub_zero]
  -- Initial block: the gain from holding at the final site, plus
  -- the cost of reading afterwards, together collect at least one aperture.
  have block :
      apertureMass ≤
        (r.F ⊔ Profile.span (insert finalSite r.anchors)).mass - (Cell.hull r.anchors).width := by
    rw [← span_mass]
    exact hr.integral.trans <| sub_le_sub (Profile.mass_mono
      (sup_le_sup le_rfl (Profile.span_mono (Finset.subset_insert _ _)))) le_rfl
  -- Extra digits: only the holding gain.
  have extraBlock :
      (Cell.hull r.anchors).width + apertureMass / 100 ≤
        (Cell.hull (insert finalSite r.anchors)).width := by
    rw [Cell.hull_insert, sup_comm]
    exact hr.width
  unfold quota
  have := log_q_pos Q
  have loss := mul_nonneg (credit_nonneg s.m_le_N) (penalty_nonneg Q D)
  linear_combination (n : ℝ) * s.m * log Q.q * block +
    (n : ℝ) * extra s.m * log Q.q * extraBlock + (n : ℝ) * loss

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_DigitSum_ExactSequence
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFiniteWidthBox _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instNonemptyWidthBox _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Successive sharing along a short exact sequence

Let `A ↪ B ↠ C` be a short exact sequence of finite abelian groups. We
compare sharing a sum `x+y` in `B` (where `y` lives in the subgroup
`A`) against sharing `x` truncated to the quotient `C`, then sharing
`u+y` where `u` is a carry depending only on `x` and the first set of
shares. Crucially, if `y` started in a separate context, it's still
separate just before the second sharing.

This formalizes the "successive congruences" in the assembly estimate,
for the case of peeling off a single top digit at a time.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum

open Function
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
variable {f : A →+ B} {g : B →+ C}
variable (hf : Injective f) (hg : Surjective g) (h : Exact f g)
include hf hg h

variable {ι : Type} [Finite ι] {E F : Type}
variable (V : View Plane E) (W : View Plane F)
variable (x : E → B) (y : F → A) (s : ι → Finset Plane)

/-- Supply `B` shares by packing two layers of shares (separately
at each share, and losing no information). -/
private lemma pack :
    ∃ u : Shares ι (g ∘ x) → A,
      ∃ zip : Shares ι (fun ab => u ab.1 + y ab.2) → Shares ι (fun ab => x ab.1 + f (y ab.2)),
        ((V.read (g ∘ x) s).prod W).read _ s ≤
          ((V.prod W).read _ s).comap zip := by
  obtain ⟨lift, hlift⟩ := hg.hasRightInverse
  -- Choose carries.
  have (z : Shares ι (g ∘ x)) : ∃ a, f a = x z.base - ∑ᶠ i, lift (z.part i) := by
    apply (h _).mp
    rw [map_sub, map_finsum g (Set.toFinite _),
      finsum_congr (fun i => hlift (z.part i)), z.sum_part, comp_apply, sub_self]
  choose u hu using this
  -- Pack by `(c,a) ↦ lift c + f a`.
  have decode {c d : C} {a b : A} (eq : lift c + f a = lift d + f b) :
      c = d ∧ a = b := by
    have e := congrArg g eq
    simp only [map_add, hlift c, hlift d, h.apply_apply_eq_zero, add_zero] at e
    subst e
    exact ⟨rfl, hf (add_left_cancel eq)⟩
  refine ⟨u, fun z => {
    base := (z.base.1.base, z.base.2)
    part i := lift (z.base.1.part i) + f (z.part i)
    sum_part := by
      rw [finsum_add_distrib (Set.toFinite _) (Set.toFinite _),
        ← map_finsum f (Set.toFinite _), z.sum_part, map_add, hu, ← add_assoc, add_sub_cancel]
  }, ?_⟩
  -- Packed shares determine the two components at each site
  -- (see `View.rel_read`); at 0 we have all of them.
  rintro _ z z' ⟨⟨hv, hw⟩, h0, hz⟩
  refine ⟨⟨⟨hv, ?_, ?_⟩, hw⟩, ?_, ?_⟩
  · exact fun e => funext fun i => (decode (congrFun (h0 e) i)).1
  · exact fun i hi => (decode (hz i hi)).1
  · exact fun e => funext fun i => (decode (congrFun (h0 e) i)).2
  · exact fun i hi => (decode (hz i hi)).2

variable [FiniteRead] {K : Type} [Field K] (p : ColdPrice K)
variable [Finite A] [Finite B] [Finite C] [Nonempty ι]

private lemma baseline_add :
    p.baseline B s = p.baseline A s + p.baseline C s := by
  have card : Nat.card B = Nat.card A * Nat.card C := by
    have hA : Nat.card f.range = Nat.card A := Nat.card_range_of_injective hf
    rw [← g.ker.card_mul_index, AddSubgroup.index_ker,
      AddMonoidHom.range_eq_top.mpr hg, AddSubgroup.card_top, h.addMonoidHom_ker_eq, hA]
  rw [p.baseline_eq, p.baseline_eq, p.baseline_eq, card, Nat.cast_mul,
    Real.log_mul (Nat.cast_pos.mpr Nat.card_pos).ne' (Nat.cast_pos.mpr Nat.card_pos).ne', add_mul]

/-- Lower bound the read cost by two successive reads. The second has
a carry, but the two summands come from independent contexts. -/
lemma exists_carry_readCost_le [Finite E] [Nonempty E] [Finite F] [Nonempty F] :
    ∃ u : Shares ι (g ∘ x) → A,
      p.readCost V (g ∘ x) (Profile.mask s) +
          p.readCost ((V.read (g ∘ x) s).prod W) (fun ab => u ab.1 + y ab.2) (Profile.mask s) ≤
        p.readCost (V.prod W) (fun ab => x ab.1 + f (y ab.2)) (Profile.mask s) := by
  obtain ⟨u, zip, hzip⟩ := pack hf hg h V W x y s
  -- Thus the two-read context costs no more than the packed one.
  have hcenter := (p.center_mono hzip).trans (p.center_comap_le ..)
  refine ⟨u, ?_⟩
  rw [p.readCost_mask, p.readCost_mask, p.readCost_mask]
  unfold Price.maskCost
  rw [p.center_prod, p.center_prod, baseline_add hf hg h]
  linear_combination hcenter

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Read_Certificates
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.instContinuousMapClassPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instContinuousMapClassPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

lemma sum {ι : Type*} {x : ι → E → G} {s : Finset ι}
    (hx : ∀ i ∈ s, V.Knows q (x i) f) :
    V.Knows q (∑ i ∈ s, x i) f :=
  s.sum_induction x (fun y => V.Knows q y f) (fun _ _ => Knows.add) zero hx

lemma sum_apply {ι : Type*} {x : ι → E → G} {s : Finset ι}
    (hx : ∀ i ∈ s, V.Knows q (x i) f) :
    V.Knows q (fun e => ∑ i ∈ s, x i e) f :=
  (sum hx).congr (fun _ => Finset.sum_apply ..)

lemma pi {ι : Type} [Finite ι] {G : ι → Type} [∀ i, AddCommGroup (G i)]
    [∀ i, Finite (G i)] {x : E → ∀ i, G i}
    (hx : ∀ i, V.Knows q (fun e => x e i) f) : V.Knows q x f := by
  classical
  let := Fintype.ofFinite ι
  refine (sum_apply (s := Finset.univ)
    (fun i _ => (hx i).map (AddMonoidHom.single G i))).congr ?_
  intro e
  exact Finset.univ_sum_single _

end Knows
end OAI.NumberTheory.ExtendedRiemannHypothesis.View
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Label_ReadEquiv
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.instContinuousMapClassPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instContinuousMapClassPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Changes of labels for reads

Pulling back a signal, swapping two reads, adding an independent
context, and subtracting an available share decomposition.
-/

section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

namespace Shares

variable {E F G H : Type} [AddCommGroup G] [AddCommGroup H]

lemma mapBase_surjective {ι : Type} {f : F → E} (hf : Function.Surjective f) (x : E → G) :
    Function.Surjective (mapBase f : _ → Shares ι x) := by
  rintro ⟨e, p, hp⟩
  obtain ⟨a, rfl⟩ := hf e
  exact ⟨⟨a, p, hp⟩, rfl⟩

end Shares

namespace View

variable {ι κ E F G H : Type} [Finite ι] [Finite κ] [AddCommGroup G] [AddCommGroup H]

lemma read_comap (f : F → E) (V : View Plane E) (x : E → G) (s : ι → Finset Plane) :
    (V.comap f).read (x ∘ f) s = (V.read x s).comap (Shares.mapBase f) := rfl

lemma read_prod (V : View Plane E) (W : View Plane F) (x : E → G)
    (s : ι → Finset Plane) :
    (V.prod W).read (fun a => x a.1) s =
      ((V.read x s).prod W).comap (Shares.prod ι x F) := by
  ext
  simp only [rel_read, rel_prod, rel_comap]
  exact ⟨fun ⟨⟨h, w⟩, hx⟩ => ⟨⟨h, hx⟩, w⟩, fun ⟨⟨h, hx⟩, w⟩ => ⟨⟨h, w⟩, hx⟩⟩

end View
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Label_MaskCost
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.instContinuousMapClassPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instContinuousMapClassPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFiniteWidthBox _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Price identities for finite additive reads

Invariance under label changes, swapping the order of two reads,
independence under tensor product with another context.

Also a raw-price lemma: if the signal can be written as a sum of
parts that are already available at their respective sites
(and at the origin), the cost of reading is exactly the baseline.
-/

section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

namespace Price

variable {ι κ E F G H K : Type}
  [Finite ι] [Finite κ] [Finite E] [Finite F] [Finite G] [Finite H]
  [AddCommGroup G] [AddCommGroup H]
  [Field K] {v : AbsoluteValue K ℝ}

variable (p : PlanePrice v)

lemma maskCost_comap (V : View Plane E) (x : E → G) (s : ι → Finset Plane)
    (f : F → E) (hf : Function.Surjective f) :
    p.maskCost (V.comap f) (x ∘ f) s = p.maskCost V x s := by
  rw [maskCost, maskCost, View.read_comap,
    center_comap _ _ _ (Shares.mapBase_surjective hf x), center_comap _ _ _ hf]

lemma maskCost_prod_fst [Nonempty ι] [Nonempty E] [Nonempty F]
    (V : View Plane E) (W : View Plane F) (x : E → G) (s : ι → Finset Plane) :
    p.maskCost (V.prod W) (fun a => x a.1) s = p.maskCost V x s := by
  rw [maskCost, maskCost, V.read_prod, center_comap_equiv, center_prod, center_prod]
  abel

lemma maskCost_prod_snd [Nonempty ι] [Nonempty E] [Nonempty F]
    (V : View Plane E) (W : View Plane F) (x : F → G) (s : ι → Finset Plane) :
    p.maskCost (V.prod W) (fun a => x a.2) s = p.maskCost W x s := by
  rw [← maskCost_comap _ _ _ _ _ (Equiv.prodComm F E).surjective,
    show (V.prod W).comap (Equiv.prodComm F E) = W.prod V from View.ext fun _ _ _ => and_comm]
  exact p.maskCost_prod_fst W V x s

end Price
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Read_CostComparison
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFiniteWidthBox _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instNonemptyWidthBox _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Comparing read costs

A read of a known value is free even after the other reads. By swapping,
performing such a read doesn't change later read costs.

Also a read's cost is unchanged if the value is translated by a known
value (in the same alphabet).
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice

open OAI.NumberTheory.Transcendence.Tensor

variable {K E G H : Type} [Field K] [Finite E] [Nonempty E]
variable [AddCommGroup G] [Finite G] [AddCommGroup H] [Finite H]

section
variable [FiniteRead] {ι : Type} [Finite ι] [Nonempty ι]

/-- Compared to doing the second read alone, total cost can't decrease. -/
lemma readCost_le_add_after (p : ColdPrice K) (V : View Plane E)
    (x : E → G) (s : ι → Finset Plane) (y : E → H) (g : Profile) :
    p.readCost V y g ≤
      p.readCost V x (Profile.mask s) + p.readCost (V.read x s) (y ∘ Shares.base) g := by
  obtain ⟨_, _, _, t, rfl⟩ := g.exists_mask
  rw [p.readCost_swap]
  exact le_add_of_nonneg_right (p.readCost_nonneg ..)

end

variable [ReadKnowledge] (p : ColdPrice K)
variable {V : View Plane E} {x y : E → G} {f : Profile}

private lemma readCost_le_of_sub_valid (h : p.Valid V (x - y) f) :
    p.readCost V x f ≤ p.readCost V y f := by
  obtain ⟨_, _, _, s, rfl⟩ := f.exists_mask
  refine (p.readCost_le_add_after V y s x _).trans (add_le_of_nonpos_right ?_)
  have hy := Valid.of_read p V y s
  have hxy : p.Valid (V.read y s)
      (x ∘ Shares.base - y ∘ Shares.base) (Profile.mask s) := h.read y s
  have hx := hxy.add hy
  rw [sub_add_cancel] at hx
  exact hx.eq_zero.le

/-- A known translation preserves read cost. -/
theorem readCost_eq_of_sub_valid (h : p.Valid V (x - y) f) :
    p.readCost V x f = p.readCost V y f :=
  le_antisymm (p.readCost_le_of_sub_valid h)
    (p.readCost_le_of_sub_valid (neg_sub x y ▸ h.neg))

end OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_DigitSum_Triangular
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFiniteWidthBox _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instNonemptyWidthBox _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.width_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Triangularity estimate

Adding a carry in an independent context to a saturated signal preserves
saturation up to controlled losses, when moving to full depth. This is
the triangularity estimate, here with the sign convention that we read `x+y`,
where `x` is the carry and `y` has standalone saturation. The lemma
compares read costs. The induction step uses the estimate to track saturation.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum

open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {K : Type} [Field K] (p : ColdPrice K)
variable {E F G : Type} [Finite E] [Nonempty E] [Finite F] [Nonempty F]
variable [AddCommGroup G] [Finite G]
variable {ι : Type} [Finite ι] [Nonempty ι]

section
variable [FiniteRead]

private lemma shallow (V : View Plane E) (x : E → G) (f : Profile)
    {τ : ℝ} (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) :
    p.readCost V x (f.scale τ) ≤ τ * p.readCost V x f := by
  simpa [p.readCost_zero] using
    (p.convexOn_readCost V x f).2 (Set.mem_Ici.mpr zero_le_one) Set.self_mem_Ici
      hτ (sub_nonneg.mpr hτ') (add_sub_cancel ..)

/-- Bound a read cost after an auxiliary read. -/
private lemma after_aux (V : View Plane E) (x : E → G) (s : ι → Finset Plane)
    (y : E → G) (f : Profile) :
    p.readCost (V.read x s) (y ∘ Shares.base) f ≤
      p.readCost V y f + Real.log (Nat.card G) * (Profile.mask s).mass := by
  obtain ⟨_, _, _, t, rfl⟩ := f.exists_mask
  refine le_trans (le_add_of_nonneg_left (p.readCost_nonneg V x (Profile.mask s))) ?_
  rw [p.readCost_swap]
  exact add_le_add le_rfl (p.readCost_le ..)

end

variable [ReadKnowledge] (V : View Plane E) (W : View Plane F) (x : E → G) (y : F → G)

/-- After providing the auxiliary read, a read at the same depth
costs as though we hadn't added any carry. -/
private lemma same_depth (s : ι → Finset Plane) :
    p.readCost ((V.prod W).read (fun a => x a.1) s)
        ((fun a => x a.1 + y a.2) ∘ Shares.base) (Profile.mask s) =
      p.readCost W y (Profile.mask s) := by
  -- First remove the carry by knowledge; then cancel an independent factor.
  trans p.readCost ((V.prod W).read (fun a => x a.1) s) (fun z => y z.base.2) (Profile.mask s)
  · apply p.readCost_eq_of_sub_valid
    convert ReadKnowledge.of_read p (V.prod W) (fun a => x a.1) s using 1
    all_goals try with_reducible_and_instances rfl
    exact funext fun _ => add_sub_cancel_right _ _
  rw [V.read_prod, p.readCost_mask, p.readCost_mask]
  exact (p.maskCost_comap _ (y ∘ Prod.snd) _ _ (Shares.prod ι x F).surjective).trans
    (p.maskCost_prod_snd _ _ _ _)

/-- Use an auxiliary read (of the carry at depth `τ`) and extrapolate. -/
lemma readCost_add_lower_bound (f : Profile) {τ : ℝ} (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) :
    p.readCost W y (f.scale τ) ≤
      τ * (p.readCost (V.prod W) (fun a => x a.1 + y a.2) f +
        Real.log (Nat.card G) * (τ * f.mass)) := by
  obtain ⟨_, _, _, s, hs⟩ := (f.scale τ).exists_mask
  rw [← hs, ← same_depth p V W x y s, hs]
  refine (shallow p _ _ f hτ hτ').trans (mul_le_mul_of_nonneg_left ?_ hτ)
  rw [← f.mass_scale hτ, ← hs]
  exact after_aux ..

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Read_Soundness
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.width_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_neg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_smul _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Price.center_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Price.center_center _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Price.cost_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.span_insert_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.center_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.center_center _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_id _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_empty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copy_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copy_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.expand_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.has_center_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.has_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.join_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.join_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.map_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.map_id _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_finset_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.separates_center _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.separates_map_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_layout _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_map _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Soundness of free knowledge

Assuming the read/knowledge API, we justify reading
at every certified profile with zero cost. We work in the
centered-label setting with the `Valid` notion of
extension (in particular, labels for each price evaluation are nonempty and finite)
for a cold price in characteristic `q`. Momenta in free-knowledge
profiles always range over the ordinary plane, not its compactification.

Each derivation actually gives validity at a genuine profile
majorizing the one claimed, except that for a zero signal we
may have no majorant (and still have validity at every profile).
This convention simplifies the syntax e.g. for sums and products
where there is no a priori growth bound on the profiles.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View.Knows

open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable [ReadKnowledge] {E : Type} {V : View Plane E}
  {q : ℕ} [Fact (Nat.Prime q)] {K : Type} [Field K] [CharP K q]
  {G : Type} [AddCommGroup G] [fG : Finite G]
  {x : E → G} {f : Plane → ℝ}

/-- If `x` is nonzero, we are really justified up to
a genuine profile dominating the claimed one. -/
theorem valid_majorant (hx : V.Knows q x f) (J : ColdPrice K) :
    x = 0 ∨ ∃ g : Profile, J.Valid V x g ∧ ∀ P, f P ≤ g P := by
  induction hx generalizing fG with
  | zero => exact .inl rfl
  | of_holds s hx hf =>
    have h := HoldsOn.convexHull (HoldsOn.insert_zero (S := ↑s) hx)
    refine .inr ⟨Profile.span s, ReadKnowledge.holds J (Cell.hull s) h, fun P => ?_⟩
    rcases hf P with h | ⟨a, ha, h⟩
    · exact h.trans ((Profile.span s).apply_nonneg P)
    · exact h.trans ((Cell.hull s).inner_le_support (Cell.mem_hull ha) P)
  | weaken_homogeneous _ hg ih =>
    rcases ih with h | ⟨f, hf, d⟩
    · exact .inl h
    refine .inr ⟨f, hf, fun P => ?_⟩
    rcases hg P with h | ⟨t, ht, h⟩
    · exact h.trans (f.apply_nonneg P)
    · rw [← mul_le_mul_iff_right₀ ht, ← f.apply_smul ht.le]
      exact h.trans (d _)
  | add _ _ ih ig =>
    rcases ih with rfl | ⟨f, hf, d⟩
    · rw [zero_add]
      exact ig
    rcases ig with rfl | ⟨g, hg, e⟩
    · rw [add_zero]
      exact .inr ⟨f, hf, d⟩
    exact .inr ⟨f ⊓ g, ReadKnowledge.add (hf.mono inf_le_left) (hg.mono inf_le_right),
      fun P => le_min (d P) (e P)⟩
  | neg _ ih =>
    rcases ih with rfl | ⟨f, hf, d⟩
    · exact .inl neg_zero
    exact .inr ⟨f, hf.neg, d⟩
  | map _ u ih =>
    rcases ih with rfl | ⟨f, hf, d⟩
    · exact .inl (funext fun _ => map_zero u)
    exact .inr ⟨f, hf.map u, d⟩
  | bilinear _ _ u hh ih ig =>
    rcases ih with rfl | ⟨f, hf, d⟩
    · exact .inl (by ext; simp)
    rcases ig with rfl | ⟨g, hg, e⟩
    · exact .inl (by ext; simp)
    obtain ⟨k, hk, hk'⟩ := hf.biadd hg u
    refine .inr ⟨k, hk, fun P => ?_⟩
    obtain ⟨Q, R, rfl, h⟩ := hk' P
    exact (hh Q R).trans ((add_le_add (d Q) (e R)).trans h)
  | sup _ _ ih ig =>
    rcases ih with h | ⟨f, hf, d⟩
    · exact .inl h
    rcases ig with h | ⟨g, hg, e⟩
    · exact .inl h
    exact .inr ⟨f ⊔ g, hf.sup hg, fun P => max_le_max (d P) (e P)⟩

/-- Soundness of free knowledge on a genuine profile.

If you only know on a larger profile, use `(hx.weaken ...).valid J`. -/
theorem valid {g : Profile} (hx : V.Knows q x g) (J : ColdPrice K) :
    J.Valid V x g := by
  rcases hx.valid_majorant J with rfl | ⟨f, hf, d⟩
  · exact ReadKnowledge.const J V 0 _
  exact hf.mono d

end OAI.NumberTheory.ExtendedRiemannHypothesis.View.Knows
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_DigitSum_Successor
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFiniteWidthBox _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instNonemptyWidthBox _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Adding a digit

The main result here is `Attainable.step`. We can update the accumulator by
multiplying in a digit tensor and adding its `z` signal to `w`.

For the ledger estimate we'd like to profit from the `o` signal, the one
with standalone saturation. Peel lets us replace `z` with `o` (scaled by
`β_j`) when estimating the new read cost. Now the short exact sequence
for a digit lets us split off the shallower read, already accounted for
at the previous step. And we can afford the interference of that shallower
read with our new digit, thanks to the triangularity estimate.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum

open NumberField Primes Real
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K}
variable {sa : ScaleParams} {s : Scale Q.q sa}
variable {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
variable {D : ℕ} {d : Digit s} {r : ReadFrame}

/-- We're on schedule if we receive the due amount and pay the birth loss. -/
private lemma on_schedule (Q : DigitPrime K) (D : ℕ) {s : Scale Q.q sa} (d : Digit s) :
    quota Q s D (d.j + 1) + D / d.R ≤ quota Q s D d.j + due Q D d := by
  have hloss : D / d.R ≤ d.τ * D := by
    rw [div_eq_mul_inv, ← d.τ_sq, mul_comm d.τ]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_of_le_one d.τ_pos.le d.τ_le_one (by decide)
  have hcredit := mul_le_mul_of_nonneg_right (credit_step_τ d) (penalty_nonneg Q D)
  unfold penalty at hcredit
  unfold quota penalty due
  push_cast
  linear_combination hcredit + hloss

variable {E F : Type} {n : ℕ}

section read_step

variable [ReadKnowledge] [Finite E] [Nonempty E] [Finite F] [Nonempty F]
variable {W : View Plane F}
variable {o z : Fin n → F → 𝓞 K}

/-- Standalone saturation is enough to collect the due amount,
even after perturbing by a carry generated in a separate context. -/
private lemma collect (hr : r.Good) (hs : Saturation Q J D d r.F W o)
    (V : View Plane E) (u : E → Fin n → ZMod Q.q) :
    n * due Q D d ≤
      J.readCost (V.prod W) (fun t => u t.1 + fun i => Q.res (o i t.2)) r.F := by
  have h := readCost_add_lower_bound J V W u (fun t i => Q.res (o i t)) r.F d.τ_pos.le d.τ_le_one
  rw [log_card_fin_fun, Nat.card_zmod] at h
  have hm : r.F.mass ≤ 1 := hr.aperture_profile.integral_le_one r.F.integrable
  have h₁ := le_trans hs h
  rw [div_eq_mul_inv, ← d.τ_sq] at h₁
  unfold due
  have := log_q_pos Q
  apply le_of_mul_le_mul_left _ d.τ_pos
  linear_combination h₁ + n * log Q.q * d.τ ^ 2 * hm

/-- Read with Peel already applied: the top digit in this read is just `o`,
up to carry. -/
private lemma collect_layer (hr : r.Good) (hs : Saturation Q J D d r.F W o)
    (V : View Plane E) (w : Fin n → E → 𝓞 K) :
    J.readCost V (residue Q d.j w) r.F + n * due Q D d ≤
      J.readCost (V.prod W)
        (residue Q (d.j + 1) (fun i t => w i t.1 + Q.β d.j * o i t.2)) r.F := by
  -- Exact sequence on vectors
  let f := (Q.layer d.j).compLeft (Fin n)
  let g := (Q.trunc (Nat.le_succ d.j)).toAddMonoidHom.compLeft (Fin n)
  have hf : Function.Injective f := (Q.layer_injective _).comp_left
  have hg : Function.Surjective g := (Q.trunc_surjective (Nat.le_succ d.j)).comp_left
  have hex : Function.Exact f g := by
    intro x
    constructor
    · intro hx
      choose a ha using fun i => (Q.layer_exact d.j (x i)).mp (congrFun hx i)
      exact ⟨a, funext ha⟩
    · rintro ⟨a, rfl⟩
      exact funext fun i => (Q.layer_exact d.j).apply_apply_eq_zero (a i)
  -- Express the reads in this language.
  let x := residue Q (d.j + 1) w
  let y t i := Q.res (o i t)
  have shallow : residue Q d.j w = g ∘ x :=
    funext fun _ => funext fun _ => (Q.trunc_red (Nat.le_succ d.j) _).symm
  have deep : residue Q (d.j + 1) (fun i (t : E × F) => w i t.1 + Q.β d.j * o i t.2) =
      fun t => x t.1 + f (y t.2) := by
    funext t i
    rw [residue, map_add, ← Q.layer_res]
    rfl
  rw [shallow, deep]
  obtain ⟨u, hu⟩ := exists_carry_readCost_le hf hg hex V W x y r.shares J
  exact le_trans (add_le_add le_rfl (collect hr hs _ u)) hu

/-- Lower bound at the next depth. -/
private lemma read_step (hr : r.Good) (hs : Saturation Q J D d r.F W o)
    (hp : ∀ i, W.Knows Q.q (fun t => Q.red s.N (z i t - Q.β d.j * o i t)) r.F)
    (V : View Plane E) (w : Fin n → E → 𝓞 K) :
    J.readCost V (residue Q d.j w) r.F + n * due Q D d ≤
      J.readCost (V.prod W)
        (residue Q (d.j + 1) (fun i t => w i t.1 + z i t.2)) r.F := by
  refine (collect_layer hr hs V w).trans (J.readCost_eq_of_sub_valid ?_).ge
  -- Peel projected to our shallower precision and grouped into a vector
  -- certifies knowledge of the difference of these reads' signals.
  apply View.Knows.valid (q := Q.q)
  apply View.Knows.pi
  intro i
  have hi := (hp i).map (Q.trunc (show d.j + 1 ≤ s.N from d.lt)).toAddMonoidHom
  have hprod : W.comap Prod.snd ≤ (V.prod W).center :=
    le_sup_right.trans le_sup_left
  apply (hi.comap_of_le _ hprod).congr
  intro t
  simp only [Function.comp_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe,
    Q.trunc_red, Pi.sub_apply, residue, ← map_sub, add_sub_add_left_eq_sub]

end read_step

section sum

variable {ι κ : Type} [Fintype ι] [Fintype κ]

private lemma charge_sum (a : ι → Low Q E) (b : κ → Low Q E) :
    charge (Sum.elim a b) = charge a + charge b :=
  Fintype.sum_sum_type _

variable {a : ι → Low Q E} {b : κ → Low Q E}

/-- Combining two batches, with added budgets. -/
private lemma low_sum {V : View Plane E} {M B M' B' : ℝ}
    (ha : LowOK V n a M B) (hb : LowOK V n b M' B')
    (hB : 0 ≤ B) (hB' : 0 ≤ B') :
    LowOK V n (Sum.elim a b) (M + M') (B + B') := by
  have ha' := ha.mono le_rfl (le_add_of_nonneg_right hB')
  have hb' := hb.mono le_rfl (le_add_of_nonneg_left hB)
  exact {
    holds := Sum.forall.mpr ⟨ha.holds, hb.holds⟩
    budget := by rw [Fintype.sum_sum_type, mul_add]; exact add_le_add ha.budget hb.budget
    card := by rw [Fintype.card_sum, Nat.cast_add, mul_add]; exact add_le_add ha.card hb.card
    v_le := Sum.forall.mpr ⟨ha'.v_le, hb'.v_le⟩
    inv_s_le := Sum.forall.mpr ⟨ha'.inv_s_le, hb'.inv_s_le⟩
    card_S_le := Sum.forall.mpr ⟨ha'.card_S_le, hb'.card_S_le⟩
  }

end sum

/-- Multiply in one digit tensor, advancing the ledger. -/
lemma Attainable.step [ReadKnowledge]
    [Finite F] [Nonempty F] {W : View Plane F}
    {κ : Type} [Fintype κ] {b : κ → Low Q F} {o z : Fin n → F → 𝓞 K}
    (reach : Attainable Q s H J D r n d.j)
    (fit : Fits Q D s) (hr : r.Good)
    (digit : FullDigit Q H J D d r.F W b o z) :
    Attainable Q s H J D r n (d.j + 1) := by
  obtain ⟨E, _, _, ι, _, V, a, y, w, prog⟩ := reach
  let lows : ι ⊕ κ → Low Q (E × F) :=
    Sum.elim (fun i => (a i).comap Prod.fst) (fun j => (b j).comap Prod.snd)
  have hfst : V.comap Prod.fst ≤ (V.prod W).center := le_sup_left.trans le_sup_left
  have hsnd : W.comap Prod.snd ≤ (V.prod W).center := le_sup_right.trans le_sup_left
  refine ⟨E × F, inferInstance, inferInstance, ι ⊕ κ, inferInstance,
    V.prod W, lows, fun i => y i ∘ Prod.fst, fun i t => w i t.1 + z i t.2, {
      low := ?_
      has i u hu := fun _ _ h => prog.has i u hu h.1
      output i t := prog.output i t.1
      width i t := (prog.width i t.1).add_of_le (digit.height i t.2) (fit.step d)
      tag := ?_
      price := ?_
    }⟩
  · rw [Nat.cast_add, Nat.cast_one, add_mul, add_mul, one_mul, one_mul]
    exact low_sum (prog.low.pull hfst) (digit.low.pull hsnd) (by positivity) (by positivity)
  · -- Tag on `(w+z)-y` by separate tests on the two factors.
    intro k _ A t ht i P hP hs
    change A.Pass _ (t.eval (w i ∘ Prod.fst + z i ∘ Prod.snd - _)) _
    rw [add_sub_right_comm, map_add]
    apply SpectralAlgebra.Pass.add
    · exact prog.tag (t.project _) (ht.project_of_mem hfst fun j => ⟨.inl j, rfl⟩) i P hP hs
    · exact digit.tag (t.project _) (ht.project_of_mem hsnd fun j => ⟨.inr j, rfl⟩) i P hP hs
  · -- The context with all final copies is a product by design.
    have hp :
        (V.prod W).withFinal lows (fun i => y i ∘ Prod.fst) =
        (V.withFinal a y).prod (W.withLows b) := by
      ext
      constructor
      · rintro ⟨⟨⟨hv, hw⟩, hab⟩, hy⟩
        exact ⟨⟨⟨hv, fun i => hab (.inl i)⟩, hy⟩, hw, fun j => hab (.inr j)⟩
      · rintro ⟨⟨⟨hv, ha⟩, hy⟩, hw, hb⟩
        exact ⟨⟨⟨hv, hw⟩, Sum.forall.mpr ⟨ha, hb⟩⟩, hy⟩
    rw [hp, J.center_prod, H.center_prod]
    unfold lows
    rw [charge_sum, charge_comap, charge_comap]
    have hrw := read_step hr digit.standalone digit.peel (V.withFinal a y) w
    linear_combination prog.price + digit.birth + hrw + (n : ℝ) * on_schedule Q D d

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_DigitSum_UnboundedGain
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The geometric construction from the digit theorem

Choose a common lane count and induct on the precision. The terms for the
hypothetical read at successive depths telescope.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum

open Filter Primes

/-- Assemble digit circuits to achieve arbitrarily large gain. -/
theorem unboundedGain_of_digitCircuits_q846_oai [ReadKnowledge]
    {K : Type} [Field K] [NumberField K] {Q : DigitPrime K}
    {sa : ScaleParams} {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
    (hdigit : HasDigitCircuits Q sa H J) :
    UnboundedGain Q sa H J := by
  obtain ⟨D, hd⟩ := hdigit
  apply unboundedGain_of_full_precision D
  filter_upwards [hd, eventually_fits Q D] with s hs fit r hr
  -- Common lane count; there are finitely many digits.
  obtain ⟨n, hn, h⟩ := ((eventually_gt_atTop 0).and
    (eventually_all.mpr fun d => hs d _ hr.aperture_profile)).exists
  refine ⟨n, ⟨hn.ne'⟩, ?_⟩
  suffices ∀ j, s.m ≤ j → j ≤ s.N → Attainable Q s H J D r n j from this _ s.m_le_N le_rfl
  intro j hlo
  induction j, hlo using Nat.le_induction with
  | base => exact fun _ => attainable_initial fit hr
  | succ j hlo ih =>
    intro hj
    obtain ⟨_, _, _, _, _, _, _, _, _, digit⟩ := h ⟨j, hlo, hj⟩
    exact (ih (Nat.le_of_lt hj)).step fit hr digit

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.unboundedGain_of_digitCircuits_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.unboundedGain_of_digitCircuits_q846_oai
