-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.eventually_margin_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T16:23:32.713975+00:00
-- url     : https://prove2.me/submissions/ad6219c5-ea0c-4962-9811-81433b1ca2ab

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
import Definitions.hex_1b.hex_1e.Def_OAIQ846ER035
import Definitions.hex_bf.hex_90.Def_OAIQ846ER038
import Theorems.hex_01.hex_20.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_mul_q846

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Angular_Defs
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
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

lemma angular_pos {s : Set Plane} (hs : IsOpen s) {x : Plane} (hx : x ∈ s)
    (hx' : ‖x‖ = 1) : 0 < angular s := by
  rw [angular_def, Measure.smul_apply, Measure.map_apply measurable_subtype_coe hs.measurableSet,
    smul_eq_mul]
  exact ENNReal.mul_pos (by simp) ((hs.preimage continuous_subtype_val).measure_pos _
    ⟨⟨x, mem_sphere_zero_iff_norm.mpr hx'⟩, hx⟩).ne'

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Angular_Polar
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

end OAI.NumberTheory.ExtendedRiemannHypothesis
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

/-- Rigid approximation strengthens ordinary approximation. -/
theorem tendsto_rigid_of (P : Momentum) : Tendsto of P.rigid (𝓝 P) :=
  tendsto_subtype_rng.mpr (tendsto_pi_nhds.mpr fun u ↦
    (P.tendsto_rigid_coord u).mono_right (atValue_le _))

namespace Stable

variable {p q : Momentum → Prop}

theorem and (hp : Stable p) (hq : Stable q) : Stable (fun P ↦ p P ∧ q P) :=
  fun P ↦ ((hp P).and (hq P)).mono fun _ h ↦ _root_.and_congr h.1 h.2

end Stable

namespace StableObs

variable {f g : Momentum → EReal}

theorem eq (h : StableObs f) (x : ℝ) : Stable (fun P ↦ f P = ↑x) :=
  ((h.le x).and (h.ge x)).congr (fun _ ↦ le_antisymm_iff.symm)

end StableObs

end OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum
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
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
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

lemma measurableSet_aperture : MeasurableSet aperture := by
  unfold aperture
  simp only [Set.ofPred_and]
  refine (measurableSet_lt ?_ ?_).inter
    ((measurableSet_le ?_ ?_).inter (measurableSet_le ?_ ?_)) <;> fun_prop

lemma apertureMass_pos : 0 < apertureMass := by
  have hc : Integrable (fun P : Plane => P 0) angular :=
    Continuous.integrable_angular (by fun_prop)
  unfold apertureMass
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ hc.integrableOn]
  · let s := {P : Plane | 0 < P 0 ∧ 2 * P 0 < P 1 ∧ P 1 < 3 * P 0}
    have ho : IsOpen s := by
      simp only [s, Set.ofPred_and]
      refine (isOpen_lt ?_ ?_).inter ((isOpen_lt ?_ ?_).inter (isOpen_lt ?_ ?_)) <;> fun_prop
    let P : Plane := !₂[5 / 13, 12 / 13]
    have hP : P ∈ s := by norm_num [P, s]
    have hn : ‖P‖ = 1 := by
      have : ‖P‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        norm_num [P]
      nlinarith [norm_nonneg P]
    refine (angular_pos ho hP hn).trans_le (measure_mono ?_)
    exact fun _ h => ⟨h.1.ne', h.1, h.2.1.le, h.2.2.le⟩
  · filter_upwards [ae_restrict_mem measurableSet_aperture] with P hP
    exact hP.1.le

/-- A convenient lower bound from restricting to the aperture. -/
lemma mul_apertureMass_le (c : ℝ) {f : Plane → ℝ} (hf : Integrable f angular)
    (hn : ∀ P, 0 ≤ f P) (h : ∀ P ∈ aperture, c * P 0 ≤ f P) :
    c * apertureMass ≤ ∫ P, f P ∂angular := by
  have hc : Integrable (fun P : Plane => c * P 0) angular :=
    Continuous.integrable_angular (by fun_prop)
  rw [apertureMass, ← integral_const_mul]
  exact (setIntegral_mono_on hc.integrableOn hf.integrableOn measurableSet_aperture h).trans
    (setIntegral_le_integral hf (.of_forall hn))

end OAI.NumberTheory.ExtendedRiemannHypothesis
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

end Scale

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Comparison_DigitIndex
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_Geometry_Base
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.instContinuousMapClassPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

lemma coe_sup : ((K ⊔ L : Cell) : Set Plane) = convexHull ℝ ((K : Set Plane) ∪ L) := rfl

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

@[simp] lemma support_sup : (K ⊔ L).support = K.support ⊔ L.support := by
  apply le_antisymm _ (sup_le (support_mono le_sup_left) (support_mono le_sup_right))
  intro P
  rw [support_le]
  change (((K ⊔ L : Cell) : Set Plane) ⊆ {x | ⟪x, P⟫ ≤ max (K.support P) (L.support P)})
  rw [coe_sup]
  refine convexHull_min (Set.union_subset ?_ ?_) (convex_half ..)
  · exact K.support_le.mp (le_max_left ..)
  · exact L.support_le.mp (le_max_right ..)

end Cell
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Read_Profile
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

end Profile

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Read_Mask
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

lemma profile_apply (p : Plane) : K.profile p = K.support p := rfl

@[simp] lemma profile_le_profile : K.profile ≤ L.profile ↔ K ≤ L := K.support_le_support L

@[simp] lemma profile_sup : (K ⊔ L).profile = K.profile ⊔ L.profile :=
  Profile.toPL_injective (support_sup ..)

end Cell

namespace Profile

@[simp] theorem span_empty : span ∅ = 0 := by simp [span]

@[simp] theorem span_vertices (K : Cell) : span K.vertices = K.profile := by simp [span]

variable {ι : Type} [Finite ι] [Nonempty ι] (s : ι → Finset Plane)

theorem le_mask_apply {p : Plane} {a : ℝ} :
    a ≤ mask s p ↔ ∀ i, a ≤ span (s i) p := by
  let := Fintype.ofFinite ι
  simp [mask, Finset.le_inf'_iff]

end Profile

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_Geometry_Width
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instContinuousMapClassPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_le_profile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_toPL _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.cell_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_neg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_smul _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.span_empty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.span_vertices _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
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

lemma integrable_support : Integrable K.support angular :=
  K.support.continuous.integrable_angular

@[simp] lemma width_zero : width 0 = 0 := by simp [width_eq_angular]

@[simp] lemma width_add : (K + L).width = K.width + L.width := by
  simp only [width_eq_angular, support_add, PL.add_apply]
  exact integral_add K.integrable_support L.integrable_support

lemma width_sup_sub :
    (K ⊔ L).width - K.width = ∫ P, max (L.support P - K.support P) 0 ∂angular := by
  rw [width_eq_angular, width_eq_angular,
    ← integral_sub (integrable_support _) K.integrable_support]
  congr 1
  funext P
  rw [support_sup, PL.sup_apply, ← max_sub_sub_right, sub_self, max_comm]

/-- Width increment on adjoining a point; this integral appears in the low cost
`B_low` of equation (r:normalized). -/
lemma width_sup_seg_sub (x : Plane) :
    (K ⊔ seg x).width - K.width = ∫ P, max (⟪x, P⟫ - K.support P) 0 ∂angular := by
  rw [width_sup_sub]
  congr 1
  funext P
  rw [support_seg, ← max_sub_sub_right, max_assoc,
    max_eq_right (sub_nonpos.mpr (K.support_nonneg_apply _))]

end Cell
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Comparison_FrameExistence
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_neg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_pair _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_smul _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra.not_pass _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra.pass_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra.pass_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra.spec_neg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra.spec_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sharing geometry with small mass outside the aperture

As in (a:chosenprofile), two anchors cut out the aperture and their
reflections about the axis site, together with that site itself, give
the three shares. We get the small mass by dominated convergence,
choosing anchors sufficiently far out (there is no size requirement
on the sites).
-/

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open MeasureTheory Filter
open scoped RealInnerProductSpace Classical Topology

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ReadFrame

variable (L : ℝ) (x : Plane)

private lemma dot_a : ⟪a L, x⟫ = L * (2 * x 0 - x 1) := by
  rw [a, real_inner_smul_left, plane_inner]
  simp [sub_eq_add_neg]

private lemma dot_b : ⟪b L, x⟫ = L * (x 1 - 3 * x 0) := by
  rw [b, real_inner_smul_left, plane_inner]
  simp [sub_eq_add_neg, add_comm]

private lemma profile :
    (frame L).F x = min (max (x 0) 0)
      (min (max (2 * x 0 - ⟪a L, x⟫) 0) (max (2 * x 0 - ⟪b L, x⟫) 0)) := by
  apply eq_of_forall_le_iff
  intro t
  simp [F, Profile.le_mask_apply, Profile.span, Cell.profile_apply, frame, tip,
    Fin.forall_fin_succ, inner_sub_left, real_inner_smul_left]

private lemma profile_le : (frame L).F x ≤ max (x 0) 0 := by
  rw [profile]
  exact min_le_left ..

private lemma profile_pos :
    0 < (frame L).F x ↔ 0 < x 0 ∧ ⟪a L, x⟫ < 2 * x 0 ∧ ⟪b L, x⟫ < 2 * x 0 := by
  simp [profile]

variable {L x}

/-- If both anchor pairings are below twice the horizontal coordinate,
we're in the wider sector. -/
private lemma in_plus (hL : 20 ≤ L) (hx : 0 < x 0)
    (ha : ⟪a L, x⟫ < 2 * x 0) (hb : ⟪b L, x⟫ < 2 * x 0) :
    x ∈ aperturePlus := by
  rw [dot_a] at ha
  rw [dot_b] at hb
  have h : 0 < L := by linarith
  have hLx := mul_le_mul_of_nonneg_right hL hx.le
  refine ⟨hx, (mul_le_mul_iff_right₀ h).mp ?_, (mul_le_mul_iff_right₀ h).mp ?_⟩ <;>
    linarith

/-- In the narrower sector, the anchors don't pay and the profile reaches full value. -/
private lemma in_aperture (hL : 20 ≤ L) (h : x ∈ aperture) :
    (frame L).cell.support x ≤ 0 ∧ (frame L).F x = x 0 := by
  have hL' : 0 ≤ L := by linarith
  have ha : ⟪a L, x⟫ ≤ 0 := by
    rw [dot_a]
    exact mul_nonpos_of_nonneg_of_nonpos hL' (sub_nonpos.mpr h.2.1)
  have hb : ⟪b L, x⟫ ≤ 0 := by
    rw [dot_b]
    exact mul_nonpos_of_nonneg_of_nonpos hL' (sub_nonpos.mpr h.2.2)
  constructor
  · simp [cell, frame, ha, hb]
  · rw [profile, max_eq_left h.1.le]
    refine min_eq_left (le_min (le_max_of_le_left ?_) (le_max_of_le_left ?_)) <;>
      linarith [h.1]

private lemma frame_profile (hL : 20 ≤ L) : ApertureProfile (frame L).F where
  le := profile_le L
  eqOn h := (in_aperture hL h).2
  outside {x} h := by
    apply le_antisymm _ ((frame L).F.apply_nonneg x)
    by_contra! hp
    obtain ⟨hx, ha, hb⟩ := (profile_pos ..).mp hp
    exact h (in_plus hL hx ha hb)

private lemma eventual_profile (x : Plane) :
    ∀ᶠ L in atTop, (frame L).F x = aperture.indicator (fun x => x 0) x := by
  have h (c : ℝ) : ∀ᶠ L in atTop, L * c < 2 * x 0 → c ≤ 0 := by
    rcases le_or_gt c 0 with hc | hc
    · exact .of_forall (fun _ _ => hc)
    · filter_upwards [eventually_ge_atTop (2 * x 0 / c)] with L hL h
      exact (h.not_ge ((div_le_iff₀ hc).mp hL)).elim
  filter_upwards [eventually_ge_atTop (20 : ℝ), h (2 * x 0 - x 1), h (x 1 - 3 * x 0)]
    with L hL hlo hhi
  by_cases hx : x ∈ aperture
  · rw [Set.indicator_of_mem hx]
    exact (frame_profile hL).eqOn hx
  rw [Set.indicator_of_notMem hx]
  apply le_antisymm _ ((frame L).F.apply_nonneg x)
  by_contra! hp
  rw [profile_pos, dot_a, dot_b] at hp
  exact hx ⟨hp.1, sub_nonpos.mp (hlo hp.2.1), sub_nonpos.mp (hhi hp.2.2)⟩

private lemma tendsto_mass :
    Tendsto (fun L => ∫ x, (frame L).F x ∂angular) atTop (𝓝 apertureMass) := by
  rw [apertureMass, ← integral_indicator measurableSet_aperture]
  apply tendsto_integral_filter_of_dominated_convergence (fun x : Plane => max (x 0) 0)
  · exact .of_forall (fun L => (frame L).F.continuous.aestronglyMeasurable)
  · refine .of_forall (fun L => .of_forall (fun x => ?_))
    rw [Real.norm_of_nonneg ((frame L).F.apply_nonneg x)]
    exact profile_le ..
  · exact Continuous.integrable_angular (by fun_prop)
  · exact .of_forall (fun x => tendsto_const_nhds.congr' (EventuallyEq.symm (eventual_profile x)))

/-- If neither anchor pays at a target momentum, the momentum must
be finite. Indeed the anchors have opposite vertical components. -/
private lemma no_escape {P : Momentum} (hL : 20 ≤ L) (hs : P.s = 1)
    (ha : P.coord (a L) ≤ ((3 / 4 : ℝ) : EReal))
    (hb : P.coord (b L) ≤ ((3 / 4 : ℝ) : EReal)) :
    P ∈ Set.range Momentum.of := by
  -- Rigid approximants satisfy the same inequalities. Thus they stay
  -- in a compact ball, whose image in momentum space is closed.
  suffices P ∈ Momentum.of '' Metric.closedBall 0 5 from Set.image_subset_range _ _ this
  apply ((isCompact_closedBall ..).image Momentum.continuous_of).isClosed.mem_of_tendsto
    P.tendsto_rigid_of
  filter_upwards [
      (Momentum.stableObs_s.eq 1).eventually (P := P) (by rw [hs, EReal.coe_one]),
      ((Momentum.stableObs_coord _).le _).eventually ha,
      ((Momentum.stableObs_coord _).le _).eventually hb]
    with x hx ax bx
  rw [Momentum.of_s, EReal.coe_eq_coe_iff] at hx
  rw [Momentum.of_coord, EReal.coe_le_coe_iff] at ax bx
  refine ⟨x, mem_closedBall_zero_iff.mpr ?_, rfl⟩
  obtain ⟨_, hlo, hhi⟩ :=
    in_plus (x := x) hL (by linarith) (by linarith) (by linarith)
  have : 0 ≤ x 1 := by linarith
  have : x 1 ≤ 4 := by linarith
  nlinarith [plane_norm_sq x]

private lemma frame_good (hL : 20 ≤ L) : (frame L).Good where
  aperture_profile := frame_profile hL
  width := by
    rw [add_comm, ← le_sub_iff_add_le, Cell.width_sup_seg_sub, div_eq_inv_mul]
    apply mul_apertureMass_le
    · exact Continuous.integrable_angular (by fun_prop)
    · exact fun _ => le_max_right ..
    · intro x hx
      apply le_max_of_le_left
      rw [finalSite, real_inner_smul_left, axis_inner, one_div]
      exact (le_sub_self_iff _).mpr (in_aperture hL hx).1
  integral := by
    let g := Profile.span (frame L).anchors
    let f := (frame L).F ⊔ g
    have hf := f.continuous.integrable_angular
    have hg := g.continuous.integrable_angular
    change apertureMass ≤ f.mass - g.mass
    rw [Profile.mass, Profile.mass, ← integral_sub hf hg, ← one_mul apertureMass]
    refine mul_apertureMass_le _ (hf.sub hg) (fun _ => sub_nonneg.mpr (le_max_right ..)) ?_
    intro x hx
    rw [one_mul]
    obtain ⟨h, he⟩ := in_aperture hL hx
    have : g x ≤ 0 := h
    exact (he.ge.trans (le_max_left _ (g x))).trans ((le_sub_self_iff _).mpr this)
  placement P hs := by
    refine or_iff_not_imp_left.mpr ?_
    intro h
    push Not at h
    have ha := h (a L) (by simp [frame])
    have hb := h (b L) (by simp [frame])
    obtain ⟨x, rfl⟩ := no_escape hL hs ha hb
    rw [Momentum.of_s, ← EReal.coe_one, EReal.coe_eq_coe_iff] at hs
    rw [Momentum.of_coord, EReal.coe_le_coe_iff] at ha hb
    refine ⟨x, in_plus hL (by linarith) (by linarith) (by linarith), rfl, hs, ?_⟩
    intro i
    refine ⟨tip L i, Finset.mem_singleton_self _, ?_⟩
    rw [Momentum.of_coord, EReal.coe_lt_coe_iff]
    fin_cases i <;> simp [tip, inner_sub_left, real_inner_smul_left] <;> linarith

/-- Sharing geometry with profile mass close to that on the aperture. -/
theorem exists_good {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ReadFrame, r.Good ∧ r.F.mass ≤ apertureMass + ε := by
  obtain ⟨L, hL, h⟩ := ((eventually_ge_atTop 20).and
    (tendsto_mass.eventually (ge_mem_nhds (lt_add_of_pos_right apertureMass hε)))).exists
  exact ⟨frame L, frame_good hL, h⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.ReadFrame
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Primes_Digit_Width
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

end Semiring

section Ring

variable {R : Type*} [Ring R] {x y : R} {h k : ℝ}

lemma neg (hx : WidthLE x h) : WidthLE (-x) h := by
  intro σ
  rw [map_neg, norm_neg]
  exact hx σ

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

private theorem weak_mul {x y : ℝ} (hy : 1 ≤ y) :
    L b (x * y) ≤ L b x + L b y := by
  by_cases e : x = 0
  · have := L_le (b := b) zero_lt_one hy
    rw [e, zero_mul]
    rw [log_one_rule] at this
    exact le_add_of_nonneg_right this
  · exact (L_mul e (zero_lt_one.trans_le hy).ne').le

theorem weak_mul_rules (b : Bool) (x y : ℝ) :
    (1 ≤ y → L b (x * y) ≤ L b x +ₗ L b y) ∧
    (1 ≤ x → L b (x * y) ≤ L b x +ₗ L b y) :=
  ⟨weak_mul, fun h => by rw [RealTerm.add, add_comm, mul_comm]; exact weak_mul h⟩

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
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

lemma credit_end (N : ℕ) : credit N N = 2 := by simp [credit]

variable {sa : ScaleParams}

variable {K : Type} [Field K] [NumberField K]
variable (Q : DigitPrime K)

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

private theorem ec81416_6903_1_5 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv Bool.false (nat_lit 2)

private theorem ec81416_6903_1_51 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec81416_6903_1_86 :
    ∀ (y : Real), And (@LE.le Real Real.instLE ec81416_6903_1_73 (@Max.max Real Real.instMax ec81416_6903_1_73 y)) (And (@LE.le Real Real.instLE y (@Max.max Real Real.instMax ec81416_6903_1_73 y)) (And (@LE.le Real Real.instLE ec81416_6903_1_73 y → @Eq Real (@Max.max Real Real.instMax ec81416_6903_1_73 y) y) (@LE.le Real Real.instLE y ec81416_6903_1_73 → @Eq Real (@Max.max Real Real.instMax ec81416_6903_1_73 y) ec81416_6903_1_73))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.max_rules ec81416_6903_1_73

private theorem ec81416_6903_1_95 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec81416_6903_1_54), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_6903_1_54 s ec81416_6903_1_54 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec81416_6903_1_54

private theorem ec81416_6903_1_103 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec81416_6903_1_54) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_6903_1_54 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_6903_1_54 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec81416_6903_1_54 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_6903_1_54 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec81416_6903_1_54

private theorem ec81416_6903_1_108 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec81416_6903_1_54) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_6903_1_54 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_6903_1_54 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_6903_1_54 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec81416_6903_1_54

private theorem ec81416_6903_1_109 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec81416_6903_1_54) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_6903_1_54 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_6903_1_54 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_6903_1_54 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec81416_6903_1_54

private theorem ec81416_6903_1_112 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec81416_6903_1_54) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_6903_1_54 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_6903_1_54 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec81416_6903_1_54

private theorem ec81416_6903_1_153 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec81416_6903_1_85) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_6903_1_85 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec81416_6903_1_85 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_6903_1_85 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 108) ec81416_6903_1_85

private theorem ec81416_6903_1_155 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 180142550554771496) ec81416_6903_1_91) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 180142550554771496) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 180142550554771496) ec81416_6903_1_91 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 180142550554771496) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 180142550554771496) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 180142550554771496) ec81416_6903_1_91 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 180142550554771496) ec81416_6903_1_91

private theorem ec81416_6903_1_160 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec81416_6903_1_85) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec81416_6903_1_85 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec81416_6903_1_85 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 108) ec81416_6903_1_85 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec81416_6903_1_85 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 108) ec81416_6903_1_85

private theorem ec81416_6903_1_162 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 180142550554771496) ec81416_6903_1_91) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 180142550554771496) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 180142550554771496) ec81416_6903_1_91 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 180142550554771496) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 180142550554771496) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 180142550554771496) ec81416_6903_1_91 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_6903_1_91 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 180142550554771496) ec81416_6903_1_91

private theorem ec81416_6903_1_163 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec81416_6903_1_85), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_6903_1_85 s ec81416_6903_1_85 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 108) ec81416_6903_1_85

private theorem ec81416_6903_1_164 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec81416_6903_1_85) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_6903_1_85 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec81416_6903_1_85 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_6903_1_85 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 108) ec81416_6903_1_85

private theorem ec81416_6903_1_172 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 180142550554771496) ec81416_6903_1_91) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 180142550554771496) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 180142550554771496) ec81416_6903_1_91 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 180142550554771496) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 180142550554771496) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 180142550554771496) ec81416_6903_1_91 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_6903_1_91 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 180142550554771496) ec81416_6903_1_91

private theorem ec81416_6903_1_177 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 180142550554771496) ec81416_6903_1_91), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 180142550554771496) ec81416_6903_1_91 s ec81416_6903_1_91 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 180142550554771496) ec81416_6903_1_91

private theorem ec81416_6903_1_190 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec81416_6903_1_85) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_6903_1_85 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_6903_1_85 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 108) ec81416_6903_1_85

private theorem ec81416_6903_1_192 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 180142550554771496) ec81416_6903_1_91) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 180142550554771496) ec81416_6903_1_91 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 180142550554771496) ec81416_6903_1_91 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 180142550554771496) ec81416_6903_1_91 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 180142550554771496) ec81416_6903_1_91 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 180142550554771496) ec81416_6903_1_91

private theorem ec81416_6903_1_423 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) ec81416_6903_1_70 ec81416_6903_1_344) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@bne Bool (@instBEqOfDecidableEq Bool instDecidableEqBool) Bool.false Bool.false) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (nat_lit 1) (nat_lit 1)) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (nat_lit 1) (nat_lit 2)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.div ec81416_6903_1_70 ec81416_6903_1_344 Bool.false (nat_lit 1) (nat_lit 1) Bool.false (nat_lit 2) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))

private theorem ec81416_6903_1_426 :
    ∀ (y : Real) (s : Bool) (n d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale ec81416_6903_1_422 (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) s n d → OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec81416_6903_1_422 y) y s n d :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec81416_6903_1_422

private theorem ec81416_6903_1_442 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_6903_1_85 ec81416_6903_1_408 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec81416_6903_1_85 ec81416_6903_1_408) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_6903_1_85 d) :=
  ec81416_6903_1_164 ec81416_6903_1_408

private theorem ec81416_6903_1_443 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_6903_1_85 ec81416_6903_1_408 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_6903_1_85 ec81416_6903_1_408 d t :=
  ec81416_6903_1_190 ec81416_6903_1_408

private theorem ec81416_6903_1_444 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_6903_1_85 ec81416_6903_1_408 ec81416_6903_1_85 ec81416_6903_1_408 :=
  ec81416_6903_1_163 ec81416_6903_1_408

private theorem ec81416_6903_1_446 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_6903_1_85 ec81416_6903_1_408 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec81416_6903_1_85 ec81416_6903_1_408) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_6903_1_85 d) :=
  ec81416_6903_1_153 ec81416_6903_1_408

private theorem ec81416_6903_1_447 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec81416_6903_1_445 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec81416_6903_1_445 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec81416_6903_1_445

private theorem ec81416_6903_1_458 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec81416_6903_1_57 ec81416_6903_1_433 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec81416_6903_1_57 ec81416_6903_1_433) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_6903_1_57 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec81416_6903_1_57 ec81416_6903_1_433

private theorem ec81416_6903_1_460 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec81416_6903_1_57 ec81416_6903_1_433 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec81416_6903_1_57 ec81416_6903_1_433) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_6903_1_57 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec81416_6903_1_57 ec81416_6903_1_433

private theorem ec81416_6903_1_461 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec81416_6903_1_57 ec81416_6903_1_433 ec81416_6903_1_57 ec81416_6903_1_433 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec81416_6903_1_57 ec81416_6903_1_433

private theorem ec81416_6903_1_466 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec81416_6903_1_459 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec81416_6903_1_459 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec81416_6903_1_459

private theorem ec81416_6903_1_469 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec81416_6903_1_459 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec81416_6903_1_459 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec81416_6903_1_459

private theorem ec81416_6903_1_474 :
    ∀ (r t v : Real), @LE.le Real Real.instLE (ec81416_6903_1_471 r t v) (ec81416_6903_1_471 r t v) :=
  fun (r t v : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex (ec81416_6903_1_471 r t v)

private theorem ec81416_6903_1_476 :
    ∀ (r t v x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec81416_6903_1_471 r t v) → @LE.le Real Real.instLE y (ec81416_6903_1_471 r t v) :=
  fun (r t v : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight (ec81416_6903_1_471 r t v)

private theorem ec81416_6903_1_479 :
    ∀ (r t v x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec81416_6903_1_471 r t v) → @LE.le Real Real.instLE x (ec81416_6903_1_471 r t v) :=
  fun (r t v : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft (ec81416_6903_1_471 r t v)

private theorem ec81416_6903_1_483 :
    ∀ (r t v : Real) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec81416_6903_1_471 r t v) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec81416_6903_1_471 r t v) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (r t v : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.false (ec81416_6903_1_471 r t v)

private theorem ec81416_6903_1_485 :
    ∀ (r t v x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) (ec81416_6903_1_471 r t v) → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) (ec81416_6903_1_471 r t v)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) (ec81416_6903_1_471 r t v)) :=
  fun (r t v : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs (ec81416_6903_1_471 r t v) (nat_lit 1048576)

private theorem ec81416_6903_1_486 :
    ∀ (r t v c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_6903_1_471 r t v) → @LT.lt Real Real.instLT (ec81416_6903_1_471 r t v) c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (r t v : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_6903_1_471 r t v)

private theorem ec81416_6903_1_487 :
    ∀ (r t v : Real) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec81416_6903_1_471 r t v) n x → @LT.lt Real Real.instLT (ec81416_6903_1_471 r t v) x :=
  fun (r t v : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false (ec81416_6903_1_471 r t v)

private theorem ec81416_6903_1_523 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_6903_1_85 ec81416_6903_1_480 ec81416_6903_1_85 ec81416_6903_1_480 :=
  ec81416_6903_1_163 ec81416_6903_1_480

private theorem ec81416_6903_1_526 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_6903_1_85 ec81416_6903_1_480 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec81416_6903_1_85 ec81416_6903_1_480) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_6903_1_85 d) :=
  ec81416_6903_1_153 ec81416_6903_1_480

private theorem ec81416_6903_1_527 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_6903_1_85 ec81416_6903_1_480 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_6903_1_85 ec81416_6903_1_480 d t :=
  ec81416_6903_1_190 ec81416_6903_1_480

private theorem ec81416_6903_1_530 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_6903_1_85 ec81416_6903_1_480 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec81416_6903_1_85 ec81416_6903_1_480) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_6903_1_85 d) :=
  ec81416_6903_1_164 ec81416_6903_1_480

private theorem ec81416_6903_1_531 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec81416_6903_1_524 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec81416_6903_1_524 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec81416_6903_1_524

private theorem ec81416_6903_1_532 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec81416_6903_1_524 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec81416_6903_1_524 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec81416_6903_1_524

private theorem ec81416_6903_1_556 :
    ∀ (r t v : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec81416_6903_1_44 (ec81416_6903_1_541 r t v) ec81416_6903_1_44 (ec81416_6903_1_541 r t v) :=
  fun (r t v : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4194308) ec81416_6903_1_44 (ec81416_6903_1_541 r t v)

private theorem ec81416_6903_1_559 :
    ∀ (r t v : Real) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec81416_6903_1_44 (ec81416_6903_1_541 r t v) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec81416_6903_1_44 (ec81416_6903_1_541 r t v)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_6903_1_44 d) :=
  fun (r t v : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4194308) ec81416_6903_1_44 (ec81416_6903_1_541 r t v)

private theorem ec81416_6903_1_560 :
    ∀ (r t v : Real) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec81416_6903_1_44 (ec81416_6903_1_541 r t v) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec81416_6903_1_44 (ec81416_6903_1_541 r t v)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_6903_1_44 d) :=
  fun (r t v : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4194308) ec81416_6903_1_44 (ec81416_6903_1_541 r t v)

private theorem ec81416_6903_1_613 :
    ∀ (r t v : Real) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_6903_1_107 (ec81416_6903_1_600 r t v) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t_1) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_6903_1_107 (ec81416_6903_1_600 r t v) d t_1 :=
  fun (r t v : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12582916) ec81416_6903_1_107 (ec81416_6903_1_600 r t v)

private theorem ec81416_6903_1_614 :
    ∀ (r t v : Real) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_6903_1_107 (ec81416_6903_1_600 r t v) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec81416_6903_1_107 (ec81416_6903_1_600 r t v)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_6903_1_107 d) :=
  fun (r t v : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12582916) ec81416_6903_1_107 (ec81416_6903_1_600 r t v)

private theorem ec81416_6903_1_615 :
    ∀ (r t v : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_6903_1_107 (ec81416_6903_1_600 r t v) ec81416_6903_1_107 (ec81416_6903_1_600 r t v) :=
  fun (r t v : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12582916) ec81416_6903_1_107 (ec81416_6903_1_600 r t v)

private theorem ec81416_6903_1_617 :
    ∀ (r t v : Real) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_6903_1_107 (ec81416_6903_1_600 r t v) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec81416_6903_1_107 (ec81416_6903_1_600 r t v)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_6903_1_107 d) :=
  fun (r t v : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12582916) ec81416_6903_1_107 (ec81416_6903_1_600 r t v)

private theorem ec81416_6903_1_619 :
    ∀ (r t v x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_618 r t v) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_618 r t v) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (r t v : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_6903_1_618 r t v)

private theorem ec81416_6903_1_620 :
    ∀ (r t v x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_618 r t v) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_618 r t v) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_618 r t v) (Nat.add k l) Bool.false :=
  fun (r t v : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_6903_1_618 r t v)

private theorem ec81416_6903_1_630 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_6903_1_85 ec81416_6903_1_408 ec81416_6903_1_63 ec81416_6903_1_354 :=
  ec81416_6903_1_443 ec81416_6903_1_63 ec81416_6903_1_40 ec81416_6903_1_354 ec81416_6903_1_444

private theorem ec81416_6903_1_637 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec81416_6903_1_57 ec81416_6903_1_433 ec81416_6903_1_36 ec81416_6903_1_229 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec81416_6903_1_57 ec81416_6903_1_433 ec81416_6903_1_36 ec81416_6903_1_356 ec81416_6903_1_229 ec81416_6903_1_461

private theorem ec81416_6903_1_655 :
    ∀ (r t v : Real), @LE.le Real Real.instLE ec81416_6903_1_405 (ec81416_6903_1_471 r t v) :=
  fun (r t v : Real) ↦ ec81416_6903_1_479 r t v ec81416_6903_1_405 (ec81416_6903_1_328 r t v) (ec81416_6903_1_474 r t v)

private theorem ec81416_6903_1_657 :
    ∀ (r t v : Real), @LE.le Real Real.instLE (ec81416_6903_1_328 r t v) (ec81416_6903_1_471 r t v) :=
  fun (r t v : Real) ↦ ec81416_6903_1_476 r t v ec81416_6903_1_405 (ec81416_6903_1_328 r t v) (ec81416_6903_1_474 r t v)

private theorem ec81416_6903_1_682 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_6903_1_85 ec81416_6903_1_480 ec81416_6903_1_63 ec81416_6903_1_354 :=
  ec81416_6903_1_527 ec81416_6903_1_63 ec81416_6903_1_356 ec81416_6903_1_354 ec81416_6903_1_523

private theorem ec81416_6903_1_688 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_6903_1_85 ec81416_6903_1_408 ec81416_6903_1_29 ec81416_6903_1_189 :=
  ec81416_6903_1_443 ec81416_6903_1_29 ec81416_6903_1_70 ec81416_6903_1_189 ec81416_6903_1_630

private theorem ec81416_6903_1_706 :
    ∀ (r t v : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec81416_6903_1_44 (ec81416_6903_1_541 r t v) ec81416_6903_1_18 ec81416_6903_1_255 :=
  fun (r t v : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4194308) ec81416_6903_1_44 (ec81416_6903_1_541 r t v) ec81416_6903_1_18 (ec81416_6903_1_471 r t v) ec81416_6903_1_255 (ec81416_6903_1_556 r t v)

private theorem ec81416_6903_1_707 :
    ∀ (r t v : Real), @LE.le Real Real.instLE (ec81416_6903_1_184 r t) (ec81416_6903_1_471 r t v) :=
  fun (r t v : Real) ↦ ec81416_6903_1_476 r t v (ec81416_6903_1_45 v) (ec81416_6903_1_184 r t) (ec81416_6903_1_657 r t v)

private theorem ec81416_6903_1_718 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec81416_6903_1_85 ec81416_6903_1_480 ec81416_6903_1_29 ec81416_6903_1_189 :=
  ec81416_6903_1_527 ec81416_6903_1_29 ec81416_6903_1_70 ec81416_6903_1_189 ec81416_6903_1_682

private theorem ec81416_6903_1_725 :
    ∀ (r t v : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec81416_6903_1_28 v))) (ec81416_6903_1_471 r t v) :=
  fun (r t v : Real) ↦ (ec81416_6903_1_485 r t v (ec81416_6903_1_28 v) (ec81416_6903_1_479 r t v (ec81416_6903_1_45 v) (ec81416_6903_1_184 r t) (ec81416_6903_1_657 r t v))).2

private theorem ec81416_6903_1_731 :
    ∀ (r t v : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_6903_1_107 (ec81416_6903_1_600 r t v) ec81416_6903_1_65 ec81416_6903_1_428 :=
  fun (r t v : Real) ↦ ec81416_6903_1_613 r t v ec81416_6903_1_65 (ec81416_6903_1_471 r t v) ec81416_6903_1_428 (ec81416_6903_1_615 r t v)

private theorem ec81416_6903_1_741 :
    ∀ (r t v : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_6903_1_107 (ec81416_6903_1_600 r t v) ec81416_6903_1_38 ec81416_6903_1_268 :=
  fun (r t v : Real) ↦ ec81416_6903_1_613 r t v ec81416_6903_1_38 ec81416_6903_1_344 ec81416_6903_1_268 (ec81416_6903_1_731 r t v)

private theorem ec81416_6903_1_761 :
    @LT.lt Real Real.instLT ec81416_6903_1_360 ec81416_6903_1_122 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec81416_6903_1_57 ec81416_6903_1_433 (Nat.add ec81416_6903_1_222 ec81416_6903_1_186) ec81416_6903_1_360 ec81416_6903_1_122 (Nat.mul (nat_lit 10) ec81416_6903_1_206) (Nat.mul (nat_lit 7) ec81416_6903_1_87) (ec81416_6903_1_469 ec81416_6903_1_356 ec81416_6903_1_206 (nat_lit 10) (ec81416_6903_1_458 ec81416_6903_1_36 ec81416_6903_1_356 ec81416_6903_1_229 ec81416_6903_1_461)) (ec81416_6903_1_466 ec81416_6903_1_70 ec81416_6903_1_87 (nat_lit 7) (ec81416_6903_1_460 (nat_lit 1) ec81416_6903_1_70 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec81416_6903_1_637)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec81416_6903_1_459 ec81416_6903_1_363 ec81416_6903_1_143 ec81416_6903_1_222 ec81416_6903_1_186 (ec81416_6903_1_466 ec81416_6903_1_356 ec81416_6903_1_157 (nat_lit 100) (ec81416_6903_1_460 ec81416_6903_1_36 ec81416_6903_1_356 ec81416_6903_1_229 ec81416_6903_1_461)) (ec81416_6903_1_469 ec81416_6903_1_70 ec81416_6903_1_98 (nat_lit 70) (ec81416_6903_1_458 (nat_lit 1) ec81416_6903_1_70 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec81416_6903_1_637)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)

private theorem ec81416_6903_1_766 :
    ∀ (r t v : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_6903_1_471 r t v) :=
  fun (r t v : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_6903_1_471 r t v) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4194308) ec81416_6903_1_44 (ec81416_6903_1_541 r t v) (Nat.add ec81416_6903_1_273 ec81416_6903_1_352) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_6903_1_471 r t v) (nat_lit 0) (ec81416_6903_1_72 ec81416_6903_1_18) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec81416_6903_1_558 r t v)) (ec81416_6903_1_559 r t v ec81416_6903_1_18 (ec81416_6903_1_471 r t v) ec81416_6903_1_255 (ec81416_6903_1_556 r t v)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_6903_1_558 r t v) ec81416_6903_1_273 ec81416_6903_1_352 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_6903_1_558 r t v) ec81416_6903_1_194 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_6903_1_558 r t v) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_6903_1_70 (nat_lit 0) ec81416_6903_1_83 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_6903_1_558 r t v)) (ec81416_6903_1_560 r t v (nat_lit 1) ec81416_6903_1_70 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec81416_6903_1_706 r t v)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_6903_1_558 r t v) ec81416_6903_1_119 (ec81416_6903_1_471 r t v) ec81416_6903_1_161 ec81416_6903_1_181 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_6903_1_558 r t v) ec81416_6903_1_70 ec81416_6903_1_92 (nat_lit 1048576) (ec81416_6903_1_559 r t v (nat_lit 1) ec81416_6903_1_70 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec81416_6903_1_706 r t v))) (ec81416_6903_1_560 r t v ec81416_6903_1_18 (ec81416_6903_1_471 r t v) ec81416_6903_1_255 (ec81416_6903_1_556 r t v)) (ec81416_6903_1_485 r t v ec81416_6903_1_70 (ec81416_6903_1_479 r t v ec81416_6903_1_146 ec81416_6903_1_357 (ec81416_6903_1_655 r t v))).1)))

private theorem ec81416_6903_1_768 :
    @LT.lt Real Real.instLT ec81416_6903_1_169 ec81416_6903_1_69 :=
  ec81416_6903_1_160 ec81416_6903_1_408 (Nat.add ec81416_6903_1_385 ec81416_6903_1_387) ec81416_6903_1_169 ec81416_6903_1_69 ec81416_6903_1_315 ec81416_6903_1_319 (ec81416_6903_1_447 ec81416_6903_1_70 ec81416_6903_1_216 (nat_lit 7) (ec81416_6903_1_442 ec81416_6903_1_29 ec81416_6903_1_70 ec81416_6903_1_189 ec81416_6903_1_630)) (ec81416_6903_1_447 ec81416_6903_1_40 ec81416_6903_1_312 (nat_lit 10) (ec81416_6903_1_442 ec81416_6903_1_63 ec81416_6903_1_40 ec81416_6903_1_354 ec81416_6903_1_444)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec81416_6903_1_445 ec81416_6903_1_385 ec81416_6903_1_387 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec81416_6903_1_445 ec81416_6903_1_71 ec81416_6903_1_122 ec81416_6903_1_272 ec81416_6903_1_290 (ec81416_6903_1_447 ec81416_6903_1_41 ec81416_6903_1_167 (nat_lit 10) (ec81416_6903_1_442 (nat_lit 1) ec81416_6903_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108)) ec81416_6903_1_688)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec81416_6903_1_445 ec81416_6903_1_70 ec81416_6903_1_224 (nat_lit 7) (ec81416_6903_1_446 ec81416_6903_1_29 ec81416_6903_1_70 ec81416_6903_1_189 ec81416_6903_1_630)) (ec81416_6903_1_160 ec81416_6903_1_480 (Nat.add ec81416_6903_1_401 ec81416_6903_1_386) ec81416_6903_1_71 ec81416_6903_1_122 (Nat.mul (nat_lit 10) ec81416_6903_1_195) ec81416_6903_1_315 (ec81416_6903_1_531 ec81416_6903_1_41 ec81416_6903_1_195 (nat_lit 10) (ec81416_6903_1_526 (nat_lit 1) ec81416_6903_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108)) ec81416_6903_1_718)) (ec81416_6903_1_532 ec81416_6903_1_70 ec81416_6903_1_216 (nat_lit 7) (ec81416_6903_1_530 ec81416_6903_1_29 ec81416_6903_1_70 ec81416_6903_1_189 ec81416_6903_1_682)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec81416_6903_1_524 ec81416_6903_1_401 ec81416_6903_1_386 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec81416_6903_1_524 ec81416_6903_1_360 ec81416_6903_1_122 ec81416_6903_1_319 ec81416_6903_1_290 (ec81416_6903_1_532 ec81416_6903_1_356 ec81416_6903_1_312 (nat_lit 10) (ec81416_6903_1_530 ec81416_6903_1_63 ec81416_6903_1_356 ec81416_6903_1_354 ec81416_6903_1_523)) (ec81416_6903_1_531 ec81416_6903_1_70 ec81416_6903_1_224 (nat_lit 7) (ec81416_6903_1_526 ec81416_6903_1_29 ec81416_6903_1_70 ec81416_6903_1_189 ec81416_6903_1_682)) ec81416_6903_1_761) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec81416_6903_1_524 ec81416_6903_1_373 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq ec81416_6903_1_524 ec81416_6903_1_41 ec81416_6903_1_356 ec81416_6903_1_167 ec81416_6903_1_296 (ec81416_6903_1_530 (nat_lit 1) ec81416_6903_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108)) ec81416_6903_1_718) (ec81416_6903_1_526 ec81416_6903_1_63 ec81416_6903_1_356 ec81416_6903_1_354 ec81416_6903_1_523) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec81416_6903_1_445 ec81416_6903_1_372 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec81416_6903_1_445 ec81416_6903_1_59 ec81416_6903_1_40 ec81416_6903_1_195 ec81416_6903_1_296 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM ec81416_6903_1_445 ec81416_6903_1_41 ec81416_6903_1_195 (ec81416_6903_1_446 (nat_lit 1) ec81416_6903_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108)) ec81416_6903_1_688)) (ec81416_6903_1_446 ec81416_6903_1_63 ec81416_6903_1_40 ec81416_6903_1_354 ec81416_6903_1_444) ec81416_6903_1_5)))

private theorem ec81416_6903_1_771 :
    ∀ (r t v : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_6903_1_107 (ec81416_6903_1_600 r t v) ec81416_6903_1_65 ec81416_6903_1_428 :=
  fun (r t v : Real) ↦ ec81416_6903_1_731 r t v

private theorem ec81416_6903_1_773 :
    ∀ (r t v x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) (ec81416_6903_1_471 r t v) → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) (ec81416_6903_1_471 r t v)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) (ec81416_6903_1_471 r t v)) :=
  fun (r t v : Real) ↦ ec81416_6903_1_485 r t v

private theorem ec81416_6903_1_774 :
    ∀ (r t v x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_618 r t v) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_618 r t v) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (r t v : Real) ↦ ec81416_6903_1_619 r t v

private theorem ec81416_6903_1_775 :
    ∀ (r t v : Real) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_6903_1_107 (ec81416_6903_1_600 r t v) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec81416_6903_1_107 (ec81416_6903_1_600 r t v)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_6903_1_107 d) :=
  fun (r t v : Real) ↦ ec81416_6903_1_614 r t v

private theorem ec81416_6903_1_776 :
    ∀ (r t v : Real) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec81416_6903_1_471 r t v) n x → @LT.lt Real Real.instLT (ec81416_6903_1_471 r t v) x :=
  fun (r t v : Real) ↦ ec81416_6903_1_487 r t v

private theorem ec81416_6903_1_777 :
    ∀ (i : Nat), And (@LE.le Real Real.instLE ec81416_6903_1_73 (@Max.max Real Real.instMax ec81416_6903_1_73 (ec81416_6903_1_769 i))) (And (@LE.le Real Real.instLE (ec81416_6903_1_769 i) (@Max.max Real Real.instMax ec81416_6903_1_73 (ec81416_6903_1_769 i))) (And (@LE.le Real Real.instLE ec81416_6903_1_73 (ec81416_6903_1_769 i) → @Eq Real (@Max.max Real Real.instMax ec81416_6903_1_73 (ec81416_6903_1_769 i)) (ec81416_6903_1_769 i)) (@LE.le Real Real.instLE (ec81416_6903_1_769 i) ec81416_6903_1_73 → @Eq Real (@Max.max Real Real.instMax ec81416_6903_1_73 (ec81416_6903_1_769 i)) ec81416_6903_1_73))) :=
  fun (i : Nat) ↦ ec81416_6903_1_86 (ec81416_6903_1_769 i)

private theorem ec81416_6903_1_778 :
    ∀ (r t v : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_6903_1_107 (ec81416_6903_1_600 r t v) ec81416_6903_1_107 (ec81416_6903_1_600 r t v) :=
  fun (r t v : Real) ↦ ec81416_6903_1_615 r t v

private theorem ec81416_6903_1_780 :
    ∀ (r t v : Real), @LE.le Real Real.instLE (ec81416_6903_1_184 r t) (ec81416_6903_1_471 r t v) :=
  fun (r t v : Real) ↦ ec81416_6903_1_707 r t v

private theorem ec81416_6903_1_781 :
    ∀ (r t v : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_6903_1_471 r t v) :=
  fun (r t v : Real) ↦ ec81416_6903_1_766 r t v

private theorem ec81416_6903_1_782 :
    ∀ (r t v : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec81416_6903_1_28 v))) (ec81416_6903_1_471 r t v) :=
  fun (r t v : Real) ↦ ec81416_6903_1_725 r t v

private theorem ec81416_6903_1_784 :
    ∀ (r t v c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_6903_1_471 r t v) → @LT.lt Real Real.instLT (ec81416_6903_1_471 r t v) c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (r t v : Real) ↦ ec81416_6903_1_486 r t v

private theorem ec81416_6903_1_785 :
    ∀ (r t v : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_6903_1_107 (ec81416_6903_1_600 r t v) ec81416_6903_1_38 ec81416_6903_1_268 :=
  fun (r t v : Real) ↦ ec81416_6903_1_741 r t v

private theorem ec81416_6903_1_786 :
    ∀ (r t v x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_618 r t v) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_618 r t v) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_618 r t v) (Nat.add k l) Bool.false :=
  fun (r t v : Real) ↦ ec81416_6903_1_620 r t v

private theorem ec81416_6903_1_788 :
    ∀ (r t v : Real) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec81416_6903_1_107 (ec81416_6903_1_600 r t v) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec81416_6903_1_107 (ec81416_6903_1_600 r t v)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_6903_1_107 d) :=
  fun (r t v : Real) ↦ ec81416_6903_1_617 r t v

private theorem ec81416_6903_1_789 :
    ∀ (r t v x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec81416_6903_1_471 r t v) → @LE.le Real Real.instLE y (ec81416_6903_1_471 r t v) :=
  fun (r t v : Real) ↦ ec81416_6903_1_476 r t v

private theorem ec81416_6903_1_790 :
    ∀ (r t v : Real) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec81416_6903_1_471 r t v) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec81416_6903_1_471 r t v) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (r t v : Real) ↦ ec81416_6903_1_483 r t v

private theorem ec81416_6903_1_791 :
    ∀ (i : Nat), @Eq Real (Real.sqrt (ec81416_6903_1_769 i)) (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (@Max.max Real Real.instMax (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_6903_1_769 i)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sqrt_rule (ec81416_6903_1_769 i)

private theorem ec81416_6903_1_792 :
    ∀ (i : Nat), And (@LE.le Real Real.instLE (ec81416_6903_1_769 i) (@Max.max Real Real.instMax ec81416_6903_1_73 (ec81416_6903_1_769 i))) (And (@LE.le Real Real.instLE ec81416_6903_1_73 (ec81416_6903_1_769 i) → @Eq Real (@Max.max Real Real.instMax ec81416_6903_1_73 (ec81416_6903_1_769 i)) (ec81416_6903_1_769 i)) (@LE.le Real Real.instLE (ec81416_6903_1_769 i) ec81416_6903_1_73 → @Eq Real (@Max.max Real Real.instMax ec81416_6903_1_73 (ec81416_6903_1_769 i)) ec81416_6903_1_73)) :=
  fun (i : Nat) ↦ (ec81416_6903_1_777 i).2

private theorem ec81416_6903_1_793 :
    ∀ (i : Nat), @LE.le Real Real.instLE ec81416_6903_1_73 (@Max.max Real Real.instMax ec81416_6903_1_73 (ec81416_6903_1_769 i)) :=
  fun (i : Nat) ↦ (ec81416_6903_1_777 i).1

private theorem ec81416_6903_1_795 :
    ∀ (i : Nat), And (@LE.le Real Real.instLE ec81416_6903_1_73 (@Max.max Real Real.instMax ec81416_6903_1_73 (ec81416_6903_1_770 i))) (And (@LE.le Real Real.instLE (ec81416_6903_1_770 i) (@Max.max Real Real.instMax ec81416_6903_1_73 (ec81416_6903_1_770 i))) (And (@LE.le Real Real.instLE ec81416_6903_1_73 (ec81416_6903_1_770 i) → @Eq Real (@Max.max Real Real.instMax ec81416_6903_1_73 (ec81416_6903_1_770 i)) (ec81416_6903_1_770 i)) (@LE.le Real Real.instLE (ec81416_6903_1_770 i) ec81416_6903_1_73 → @Eq Real (@Max.max Real Real.instMax ec81416_6903_1_73 (ec81416_6903_1_770 i)) ec81416_6903_1_73))) :=
  fun (i : Nat) ↦ ec81416_6903_1_86 (ec81416_6903_1_770 i)

private theorem ec81416_6903_1_797 :
    ∀ (i : Nat), @LE.le Real Real.instLE (ec81416_6903_1_769 i) (@Max.max Real Real.instMax ec81416_6903_1_73 (ec81416_6903_1_769 i)) :=
  fun (i : Nat) ↦ (ec81416_6903_1_792 i).1

private theorem ec81416_6903_1_799 :
    ∀ (i : Nat), @LE.le Real Real.instLE ec81416_6903_1_73 (@Max.max Real Real.instMax ec81416_6903_1_73 (ec81416_6903_1_770 i)) :=
  fun (i : Nat) ↦ (ec81416_6903_1_795 i).1

private theorem ec81416_6903_1_800 :
    ∀ (i : Nat), @LT.lt Real Real.instLT (ec81416_6903_1_770 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast (@Nat.floor Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder Real.instFloorRing) (ec81416_6903_1_770 i))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (i : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_floor (ec81416_6903_1_770 i)).2

private theorem ec81416_6903_1_807 :
    ∀ (i : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec81416_6903_1_796 i))) (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec81416_6903_1_796 i)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast (ec81416_6903_1_796 i))) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec81416_6903_1_796 i)

private theorem ec81416_6903_1_810 :
    ∀ (i : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_6903_1_779 i) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_6903_1_779 i) ec81416_6903_1_422)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_6903_1_779 i) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_6903_1_779 i) ec81416_6903_1_422)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_6903_1_779 i) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_6903_1_779 i) ec81416_6903_1_422)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec81416_6903_1_422 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6903_1_779 i)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec81416_6903_1_422 → @LE.le Real Real.instLE ec81416_6903_1_422 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_6903_1_779 i) ec81416_6903_1_422) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_6903_1_779 i) → @LE.le Real Real.instLE (ec81416_6903_1_779 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT ec81416_6903_1_422 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_6903_1_779 i) ec81416_6903_1_422) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_6903_1_779 i) → @LE.le Real Real.instLE (ec81416_6903_1_779 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec81416_6903_1_422 → @Eq Real (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_6903_1_779 i) ec81416_6903_1_422) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))))) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.rpow_rules Bool.false (ec81416_6903_1_779 i) ec81416_6903_1_422

private theorem ec81416_6903_1_813 :
    ∀ (i : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_6903_1_779 i) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_6903_1_779 i) ec81416_6903_1_422)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_6903_1_779 i) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_6903_1_779 i) ec81416_6903_1_422)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec81416_6903_1_422 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6903_1_779 i)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec81416_6903_1_422 → @LE.le Real Real.instLE ec81416_6903_1_422 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_6903_1_779 i) ec81416_6903_1_422) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_6903_1_779 i) → @LE.le Real Real.instLE (ec81416_6903_1_779 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT ec81416_6903_1_422 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_6903_1_779 i) ec81416_6903_1_422) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_6903_1_779 i) → @LE.le Real Real.instLE (ec81416_6903_1_779 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec81416_6903_1_422 → @Eq Real (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_6903_1_779 i) ec81416_6903_1_422) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (i : Nat) ↦ (ec81416_6903_1_810 i).2

private theorem ec81416_6903_1_824 :
    ∀ (i : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_6903_1_798 i) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_6903_1_798 i) ec81416_6903_1_422)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_6903_1_798 i) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_6903_1_798 i) ec81416_6903_1_422)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_6903_1_798 i) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_6903_1_798 i) ec81416_6903_1_422)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec81416_6903_1_422 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6903_1_798 i)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec81416_6903_1_422 → @LE.le Real Real.instLE ec81416_6903_1_422 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_6903_1_798 i) ec81416_6903_1_422) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_6903_1_798 i) → @LE.le Real Real.instLE (ec81416_6903_1_798 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT ec81416_6903_1_422 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_6903_1_798 i) ec81416_6903_1_422) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_6903_1_798 i) → @LE.le Real Real.instLE (ec81416_6903_1_798 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec81416_6903_1_422 → @Eq Real (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_6903_1_798 i) ec81416_6903_1_422) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))))) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.rpow_rules Bool.false (ec81416_6903_1_798 i) ec81416_6903_1_422

private theorem ec81416_6903_1_831 :
    ∀ (v : Real) (i : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) v → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_6903_1_804 i) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) v (ec81416_6903_1_804 i))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) v → @LT.lt Real Real.instLT (ec81416_6903_1_804 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) v (ec81416_6903_1_804 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT v (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_6903_1_804 i) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) v (ec81416_6903_1_804 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT v (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec81416_6903_1_804 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) v (ec81416_6903_1_804 i))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) v → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_6903_1_804 i) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) v (ec81416_6903_1_804 i))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) v → @LE.le Real Real.instLE (ec81416_6903_1_804 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) v (ec81416_6903_1_804 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE v (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_6903_1_804 i) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) v (ec81416_6903_1_804 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE v (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec81416_6903_1_804 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) v (ec81416_6903_1_804 i))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) v → @LE.le Real Real.instLE v (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) v (ec81416_6903_1_804 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_6903_1_804 i) → @LE.le Real Real.instLE (ec81416_6903_1_804 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) v (ec81416_6903_1_804 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) v (ec81416_6903_1_804 i)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) v (ec81416_6903_1_804 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false v) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6903_1_804 i)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) v (ec81416_6903_1_804 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) v (ec81416_6903_1_804 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false v) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6903_1_804 i)))))))))))))) :=
  fun (v : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false v (ec81416_6903_1_804 i)

private theorem ec81416_6903_1_851 :
    ∀ (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec81416_6903_1_422 (ec81416_6903_1_806 i)) (ec81416_6903_1_806 i) Bool.false (nat_lit 1) (nat_lit 2) :=
  fun (i : Nat) ↦ ec81416_6903_1_426 (ec81416_6903_1_806 i) Bool.false (nat_lit 1) (nat_lit 2) ec81416_6903_1_423

private theorem ec81416_6903_1_852 :
    ∀ (v : Real) (i : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) v → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_6903_1_804 i) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) v (ec81416_6903_1_804 i))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) v → @LE.le Real Real.instLE (ec81416_6903_1_804 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) v (ec81416_6903_1_804 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE v (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_6903_1_804 i) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) v (ec81416_6903_1_804 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE v (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec81416_6903_1_804 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) v (ec81416_6903_1_804 i))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) v → @LE.le Real Real.instLE v (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) v (ec81416_6903_1_804 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec81416_6903_1_804 i) → @LE.le Real Real.instLE (ec81416_6903_1_804 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) v (ec81416_6903_1_804 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) v (ec81416_6903_1_804 i)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) v (ec81416_6903_1_804 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false v) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6903_1_804 i)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) v (ec81416_6903_1_804 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) v (ec81416_6903_1_804 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false v) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6903_1_804 i)))))))))) :=
  fun (v : Real) (i : Nat) ↦ (ec81416_6903_1_831 v i).2.2.2.2

private theorem ec81416_6903_1_856 :
    ∀ (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec81416_6903_1_422 (ec81416_6903_1_808 i)) (ec81416_6903_1_808 i) Bool.false (nat_lit 1) (nat_lit 2) :=
  fun (i : Nat) ↦ ec81416_6903_1_426 (ec81416_6903_1_808 i) Bool.false (nat_lit 1) (nat_lit 2) ec81416_6903_1_423

private theorem ec81416_6903_1_858 :
    ∀ (i : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_6903_1_779 i) ec81416_6903_1_422) :=
  fun (i : Nat) ↦ (ec81416_6903_1_810 i).1 (ec81416_6903_1_793 i)

private theorem ec81416_6903_1_859 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 180142550554771456) ec81416_6903_1_42 (ec81416_6903_1_838 i) ec81416_6903_1_42 (ec81416_6903_1_838 i) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 180142550554771456) ec81416_6903_1_42 (ec81416_6903_1_838 i)

private theorem ec81416_6903_1_861 :
    ∀ (i : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_6903_1_779 i) ec81416_6903_1_422)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec81416_6903_1_422 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6903_1_779 i))) :=
  fun (i : Nat) ↦ (ec81416_6903_1_813 i).2.1 (ec81416_6903_1_793 i)

private theorem ec81416_6903_1_867 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 180142550554771456) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 180142550554771456) ec81416_6903_1_42 (ec81416_6903_1_838 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 180142550554771456) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 180142550554771456) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 180142550554771456) ec81416_6903_1_42 (ec81416_6903_1_838 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_6903_1_42 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 180142550554771456) ec81416_6903_1_42 (ec81416_6903_1_838 i)

private theorem ec81416_6903_1_868 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 180142550554771456) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 180142550554771456) ec81416_6903_1_42 (ec81416_6903_1_838 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 180142550554771456) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 180142550554771456) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 180142550554771456) ec81416_6903_1_42 (ec81416_6903_1_838 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_6903_1_42 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 180142550554771456) ec81416_6903_1_42 (ec81416_6903_1_838 i)

private theorem ec81416_6903_1_870 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516694630404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516694630404) ec81416_6903_1_60 (ec81416_6903_1_850 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516694630404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516694630404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516694630404) ec81416_6903_1_60 (ec81416_6903_1_850 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_6903_1_60 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4835703278458516694630404) ec81416_6903_1_60 (ec81416_6903_1_850 i)

private theorem ec81416_6903_1_872 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516694630404) ec81416_6903_1_60 (ec81416_6903_1_850 i) ec81416_6903_1_60 (ec81416_6903_1_850 i) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4835703278458516694630404) ec81416_6903_1_60 (ec81416_6903_1_850 i)

private theorem ec81416_6903_1_873 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516694630404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516694630404) ec81416_6903_1_60 (ec81416_6903_1_850 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516694630404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516694630404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516694630404) ec81416_6903_1_60 (ec81416_6903_1_850 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_6903_1_60 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4835703278458516694630404) ec81416_6903_1_60 (ec81416_6903_1_850 i)

private theorem ec81416_6903_1_874 :
    ∀ (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_864 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_864 i) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_864 i) (Nat.add k l) Bool.true :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_6903_1_864 i)

private theorem ec81416_6903_1_878 :
    ∀ (i : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_6903_1_798 i) ec81416_6903_1_422)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec81416_6903_1_422 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6903_1_798 i))) :=
  fun (i : Nat) ↦ (ec81416_6903_1_824 i).2.2.1 (ec81416_6903_1_799 i)

private theorem ec81416_6903_1_879 :
    ∀ (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_871 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_871 i) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_871 i) (Nat.add k l) Bool.true :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_6903_1_871 i)

private theorem ec81416_6903_1_880 :
    ∀ (i : Nat), @LE.le Real Real.instLE (ec81416_6903_1_805 i) (ec81416_6903_1_770 i) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec81416_6903_1_770 i) (ec81416_6903_1_805 i) (ec81416_6903_1_791 i)

private theorem ec81416_6903_1_881 :
    ∀ (i : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6903_1_770 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6903_1_805 i)) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec81416_6903_1_770 i) (ec81416_6903_1_805 i) (ec81416_6903_1_791 i)

private theorem ec81416_6903_1_882 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 180142550554771496) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 180142550554771496) ec81416_6903_1_91 (ec81416_6903_1_877 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 180142550554771496) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 180142550554771496) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 180142550554771496) ec81416_6903_1_91 (ec81416_6903_1_877 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_6903_1_91 d) :=
  fun (i : Nat) ↦ ec81416_6903_1_162 (ec81416_6903_1_877 i)

private theorem ec81416_6903_1_883 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 180142550554771496) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 180142550554771496) ec81416_6903_1_91 (ec81416_6903_1_877 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 180142550554771496) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 180142550554771496) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 180142550554771496) ec81416_6903_1_91 (ec81416_6903_1_877 i) d t :=
  fun (i : Nat) ↦ ec81416_6903_1_155 (ec81416_6903_1_877 i)

private theorem ec81416_6903_1_884 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 180142550554771496) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 180142550554771496) ec81416_6903_1_91 (ec81416_6903_1_877 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 180142550554771496) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 180142550554771496) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 180142550554771496) ec81416_6903_1_91 (ec81416_6903_1_877 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_6903_1_91 d) :=
  fun (i : Nat) ↦ ec81416_6903_1_172 (ec81416_6903_1_877 i)

private theorem ec81416_6903_1_885 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 180142550554771496) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 180142550554771496) ec81416_6903_1_91 (ec81416_6903_1_876 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 180142550554771496) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 180142550554771496) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 180142550554771496) ec81416_6903_1_91 (ec81416_6903_1_876 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_6903_1_91 d) :=
  fun (i : Nat) ↦ ec81416_6903_1_172 (ec81416_6903_1_876 i)

private theorem ec81416_6903_1_887 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 180142550554771496) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 180142550554771496) ec81416_6903_1_91 (ec81416_6903_1_876 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 180142550554771496) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 180142550554771496) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 180142550554771496) ec81416_6903_1_91 (ec81416_6903_1_876 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_6903_1_91 d) :=
  fun (i : Nat) ↦ ec81416_6903_1_162 (ec81416_6903_1_876 i)

private theorem ec81416_6903_1_888 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 180142550554771496) ec81416_6903_1_91 (ec81416_6903_1_876 i) ec81416_6903_1_91 (ec81416_6903_1_876 i) :=
  fun (i : Nat) ↦ ec81416_6903_1_177 (ec81416_6903_1_876 i)

private theorem ec81416_6903_1_889 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 180142550554771496) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 180142550554771496) ec81416_6903_1_91 (ec81416_6903_1_876 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 180142550554771496) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 180142550554771496) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 180142550554771496) ec81416_6903_1_91 (ec81416_6903_1_876 i) d t :=
  fun (i : Nat) ↦ ec81416_6903_1_155 (ec81416_6903_1_876 i)

private theorem ec81416_6903_1_892 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 180142550554771496) ec81416_6903_1_91 (ec81416_6903_1_877 i) ec81416_6903_1_91 (ec81416_6903_1_877 i) :=
  fun (i : Nat) ↦ ec81416_6903_1_177 (ec81416_6903_1_877 i)

private theorem ec81416_6903_1_893 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_886 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_886 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_6903_1_886 i)

private theorem ec81416_6903_1_895 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 419443320) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 419443320) ec81416_6903_1_201 (ec81416_6903_1_875 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 419443320) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 419443320) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 419443320) ec81416_6903_1_201 (ec81416_6903_1_875 i) d t :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 419443320) ec81416_6903_1_201 (ec81416_6903_1_875 i)

private theorem ec81416_6903_1_896 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 419443320) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 419443320) ec81416_6903_1_201 (ec81416_6903_1_875 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 419443320) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 419443320) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 419443320) ec81416_6903_1_201 (ec81416_6903_1_875 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_6903_1_201 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 419443320) ec81416_6903_1_201 (ec81416_6903_1_875 i)

private theorem ec81416_6903_1_897 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_891 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_891 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_6903_1_891 i)

private theorem ec81416_6903_1_900 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_886 i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_886 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_6903_1_886 i)

private theorem ec81416_6903_1_901 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 419443320) ec81416_6903_1_201 (ec81416_6903_1_875 i) ec81416_6903_1_201 (ec81416_6903_1_875 i) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 419443320) ec81416_6903_1_201 (ec81416_6903_1_875 i)

private theorem ec81416_6903_1_902 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_891 i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_891 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_6903_1_891 i)

private theorem ec81416_6903_1_903 :
    ∀ (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_891 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_891 i) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_891 i) (Nat.add k l) Bool.true :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_6903_1_891 i)

private theorem ec81416_6903_1_904 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 419443320) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 419443320) ec81416_6903_1_201 (ec81416_6903_1_875 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 419443320) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 419443320) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 419443320) ec81416_6903_1_201 (ec81416_6903_1_875 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_6903_1_201 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 419443320) ec81416_6903_1_201 (ec81416_6903_1_875 i)

private theorem ec81416_6903_1_905 :
    ∀ (i k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_899 i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_899 i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_899 i) (Nat.add k l) (Bool.or s t) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_6903_1_899 i)

private theorem ec81416_6903_1_906 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_6903_1_54 (ec81416_6903_1_898 i) ec81416_6903_1_54 (ec81416_6903_1_898 i) :=
  fun (i : Nat) ↦ ec81416_6903_1_95 (ec81416_6903_1_898 i)

private theorem ec81416_6903_1_907 :
    ∀ (i k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_899 i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_899 i) (Nat.mul (Nat.succ n) k) s :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_6903_1_899 i)

private theorem ec81416_6903_1_908 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_6903_1_54 (ec81416_6903_1_898 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_6903_1_54 (ec81416_6903_1_898 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_6903_1_54 d) :=
  fun (i : Nat) ↦ ec81416_6903_1_109 (ec81416_6903_1_898 i)

private theorem ec81416_6903_1_910 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_6903_1_54 (ec81416_6903_1_898 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_6903_1_54 (ec81416_6903_1_898 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_6903_1_54 d) :=
  fun (i : Nat) ↦ ec81416_6903_1_108 (ec81416_6903_1_898 i)

private theorem ec81416_6903_1_912 :
    ∀ (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_899 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_899 i) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_899 i) (Nat.add k l) Bool.true :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_6903_1_899 i)

private theorem ec81416_6903_1_913 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_899 i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_899 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_6903_1_899 i)

private theorem ec81416_6903_1_914 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_899 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_899 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_6903_1_899 i)

private theorem ec81416_6903_1_916 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec81416_6903_1_110 (ec81416_6903_1_894 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec81416_6903_1_110 (ec81416_6903_1_894 i) d t :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec81416_6903_1_110 (ec81416_6903_1_894 i)

private theorem ec81416_6903_1_917 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec81416_6903_1_110 (ec81416_6903_1_894 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec81416_6903_1_110 (ec81416_6903_1_894 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_6903_1_110 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec81416_6903_1_110 (ec81416_6903_1_894 i)

private theorem ec81416_6903_1_918 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec81416_6903_1_110 (ec81416_6903_1_894 i) ec81416_6903_1_110 (ec81416_6903_1_894 i) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec81416_6903_1_110 (ec81416_6903_1_894 i)

private theorem ec81416_6903_1_920 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec81416_6903_1_110 (ec81416_6903_1_894 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec81416_6903_1_110 (ec81416_6903_1_894 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_6903_1_110 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec81416_6903_1_110 (ec81416_6903_1_894 i)

private theorem ec81416_6903_1_921 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_6903_1_54 (ec81416_6903_1_915 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_6903_1_54 (ec81416_6903_1_915 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_6903_1_54 d) :=
  fun (i : Nat) ↦ ec81416_6903_1_108 (ec81416_6903_1_915 i)

private theorem ec81416_6903_1_922 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_6903_1_54 (ec81416_6903_1_915 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec81416_6903_1_54 (ec81416_6903_1_915 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_6903_1_54 d) :=
  fun (i : Nat) ↦ ec81416_6903_1_109 (ec81416_6903_1_915 i)

private theorem ec81416_6903_1_924 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_6903_1_54 (ec81416_6903_1_915 i) ec81416_6903_1_54 (ec81416_6903_1_915 i) :=
  fun (i : Nat) ↦ ec81416_6903_1_95 (ec81416_6903_1_915 i)

private theorem ec81416_6903_1_929 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 180142550577053716) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 180142550577053716) ec81416_6903_1_97 (ec81416_6903_1_925 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 180142550577053716) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 180142550577053716) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 180142550577053716) ec81416_6903_1_97 (ec81416_6903_1_925 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_6903_1_97 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 180142550577053716) ec81416_6903_1_97 (ec81416_6903_1_925 i)

private theorem ec81416_6903_1_931 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 180142550577053716) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 180142550577053716) ec81416_6903_1_97 (ec81416_6903_1_925 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 180142550577053716) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 180142550577053716) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 180142550577053716) ec81416_6903_1_97 (ec81416_6903_1_925 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_6903_1_97 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 180142550577053716) ec81416_6903_1_97 (ec81416_6903_1_925 i)

private theorem ec81416_6903_1_932 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 180142550577053716) ec81416_6903_1_97 (ec81416_6903_1_925 i) ec81416_6903_1_97 (ec81416_6903_1_925 i) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 180142550577053716) ec81416_6903_1_97 (ec81416_6903_1_925 i)

private theorem ec81416_6903_1_933 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 180142550577053716) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 180142550577053716) ec81416_6903_1_97 (ec81416_6903_1_925 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 180142550577053716) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 180142550577053716) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 180142550577053716) ec81416_6903_1_97 (ec81416_6903_1_925 i) d t :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 180142550577053716) ec81416_6903_1_97 (ec81416_6903_1_925 i)

private theorem ec81416_6903_1_936 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_935 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_935 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_6903_1_935 i)

private theorem ec81416_6903_1_937 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2748757180456) ec81416_6903_1_101 (ec81416_6903_1_926 i) ec81416_6903_1_101 (ec81416_6903_1_926 i) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2748757180456) ec81416_6903_1_101 (ec81416_6903_1_926 i)

private theorem ec81416_6903_1_938 :
    ∀ (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_935 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_935 i) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_935 i) (Nat.add k l) Bool.true :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_6903_1_935 i)

private theorem ec81416_6903_1_939 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2748757180456) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2748757180456) ec81416_6903_1_101 (ec81416_6903_1_926 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2748757180456) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2748757180456) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2748757180456) ec81416_6903_1_101 (ec81416_6903_1_926 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_6903_1_101 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2748757180456) ec81416_6903_1_101 (ec81416_6903_1_926 i)

private theorem ec81416_6903_1_940 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2748757180456) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2748757180456) ec81416_6903_1_101 (ec81416_6903_1_926 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2748757180456) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2748757180456) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2748757180456) ec81416_6903_1_101 (ec81416_6903_1_926 i) d t :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2748757180456) ec81416_6903_1_101 (ec81416_6903_1_926 i)

private theorem ec81416_6903_1_943 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2748757180456) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2748757180456) ec81416_6903_1_101 (ec81416_6903_1_926 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2748757180456) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2748757180456) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2748757180456) ec81416_6903_1_101 (ec81416_6903_1_926 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_6903_1_101 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2748757180456) ec81416_6903_1_101 (ec81416_6903_1_926 i)

private theorem ec81416_6903_1_944 :
    ∀ (i k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_935 i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_935 i) (Nat.mul (Nat.succ n) k) s :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_6903_1_935 i)

private theorem ec81416_6903_1_945 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_935 i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_935 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_6903_1_935 i)

private theorem ec81416_6903_1_947 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec81416_6903_1_90 (ec81416_6903_1_927 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086852) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516699086852) ec81416_6903_1_90 (ec81416_6903_1_927 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_6903_1_90 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4835703278458516699086852) ec81416_6903_1_90 (ec81416_6903_1_927 i)

private theorem ec81416_6903_1_950 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5497558925352) ec81416_6903_1_115 (ec81416_6903_1_928 i) ec81416_6903_1_115 (ec81416_6903_1_928 i) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5497558925352) ec81416_6903_1_115 (ec81416_6903_1_928 i)

private theorem ec81416_6903_1_951 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec81416_6903_1_90 (ec81416_6903_1_927 i) ec81416_6903_1_90 (ec81416_6903_1_927 i) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4835703278458516699086852) ec81416_6903_1_90 (ec81416_6903_1_927 i)

private theorem ec81416_6903_1_952 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5497558925352) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5497558925352) ec81416_6903_1_115 (ec81416_6903_1_928 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5497558925352) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5497558925352) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5497558925352) ec81416_6903_1_115 (ec81416_6903_1_928 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_6903_1_115 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5497558925352) ec81416_6903_1_115 (ec81416_6903_1_928 i)

private theorem ec81416_6903_1_953 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_942 i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_942 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_6903_1_942 i)

private theorem ec81416_6903_1_954 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5497558925352) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5497558925352) ec81416_6903_1_115 (ec81416_6903_1_928 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5497558925352) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5497558925352) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5497558925352) ec81416_6903_1_115 (ec81416_6903_1_928 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_6903_1_115 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5497558925352) ec81416_6903_1_115 (ec81416_6903_1_928 i)

private theorem ec81416_6903_1_955 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec81416_6903_1_90 (ec81416_6903_1_927 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086852) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516699086852) ec81416_6903_1_90 (ec81416_6903_1_927 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_6903_1_90 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4835703278458516699086852) ec81416_6903_1_90 (ec81416_6903_1_927 i)

private theorem ec81416_6903_1_956 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec81416_6903_1_90 (ec81416_6903_1_927 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086852) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec81416_6903_1_90 (ec81416_6903_1_927 i) d t :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4835703278458516699086852) ec81416_6903_1_90 (ec81416_6903_1_927 i)

private theorem ec81416_6903_1_957 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5497558925352) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5497558925352) ec81416_6903_1_115 (ec81416_6903_1_928 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5497558925352) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5497558925352) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5497558925352) ec81416_6903_1_115 (ec81416_6903_1_928 i) d t :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5497558925352) ec81416_6903_1_115 (ec81416_6903_1_928 i)

private theorem ec81416_6903_1_958 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_942 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_942 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_6903_1_942 i)

private theorem ec81416_6903_1_959 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_946 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_946 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_6903_1_946 i)

private theorem ec81416_6903_1_960 :
    ∀ (i n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_935 i) ec81416_6903_1_70 ec81416_6903_1_198 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_935 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec81416_6903_1_70) (Nat.mul n ec81416_6903_1_198) :=
  fun (i : Nat) ↦ ec81416_6903_1_945 i ec81416_6903_1_70 ec81416_6903_1_198

private theorem ec81416_6903_1_961 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_946 i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_946 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_6903_1_946 i)

private theorem ec81416_6903_1_962 :
    ∀ (i k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_946 i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_946 i) (Nat.mul (Nat.succ n) k) s :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_6903_1_946 i)

private theorem ec81416_6903_1_963 :
    ∀ (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_948 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_948 i) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_948 i) (Nat.add k l) Bool.true :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_6903_1_948 i)

private theorem ec81416_6903_1_964 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_948 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_948 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_6903_1_948 i)

private theorem ec81416_6903_1_965 :
    ∀ (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_946 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_946 i) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_946 i) (Nat.add k l) Bool.true :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_6903_1_946 i)

private theorem ec81416_6903_1_967 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886132) ec81416_6903_1_116 (ec81416_6903_1_941 i) ec81416_6903_1_116 (ec81416_6903_1_941 i) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 83886132) ec81416_6903_1_116 (ec81416_6903_1_941 i)

private theorem ec81416_6903_1_969 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83886132) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886132) ec81416_6903_1_116 (ec81416_6903_1_941 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886132) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83886132) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83886132) ec81416_6903_1_116 (ec81416_6903_1_941 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_6903_1_116 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 83886132) ec81416_6903_1_116 (ec81416_6903_1_941 i)

private theorem ec81416_6903_1_970 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83886132) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886132) ec81416_6903_1_116 (ec81416_6903_1_941 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886132) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83886132) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83886132) ec81416_6903_1_116 (ec81416_6903_1_941 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_6903_1_116 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 83886132) ec81416_6903_1_116 (ec81416_6903_1_941 i)

private theorem ec81416_6903_1_971 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83886132) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886132) ec81416_6903_1_116 (ec81416_6903_1_941 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886132) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83886132) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886132) ec81416_6903_1_116 (ec81416_6903_1_941 i) d t :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 83886132) ec81416_6903_1_116 (ec81416_6903_1_941 i)

private theorem ec81416_6903_1_973 :
    ∀ (i n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_946 i) ec81416_6903_1_70 ec81416_6903_1_203 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_946 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec81416_6903_1_70) (Nat.mul n ec81416_6903_1_203) :=
  fun (i : Nat) ↦ ec81416_6903_1_961 i ec81416_6903_1_70 ec81416_6903_1_203

private theorem ec81416_6903_1_974 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_966 i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_966 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_6903_1_966 i)

private theorem ec81416_6903_1_975 :
    ∀ (i n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_948 i) ec81416_6903_1_70 ec81416_6903_1_183 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_948 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec81416_6903_1_70) (Nat.mul n ec81416_6903_1_183) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_6903_1_948 i) ec81416_6903_1_70 ec81416_6903_1_183

private theorem ec81416_6903_1_976 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_966 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_966 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_6903_1_966 i)

private theorem ec81416_6903_1_978 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec81416_6903_1_471 r t v) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6903_1_27 i)) :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_790 r t v (nat_lit 2) (ec81416_6903_1_27 i) (@id (ec81416_6903_1_489 r t v (ec81416_6903_1_27 i)) (@OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.here Nat ec81416_6903_1_26 (ec81416_6903_1_515 r t v) (ec81416_6903_1_536 r t v) i genericMarker.1.2.1.1.1.1))

private theorem ec81416_6903_1_979 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886200) ec81416_6903_1_182 (ec81416_6903_1_972 i) ec81416_6903_1_182 (ec81416_6903_1_972 i) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 83886200) ec81416_6903_1_182 (ec81416_6903_1_972 i)

private theorem ec81416_6903_1_980 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83886200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886200) ec81416_6903_1_182 (ec81416_6903_1_972 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83886200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83886200) ec81416_6903_1_182 (ec81416_6903_1_972 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_6903_1_182 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 83886200) ec81416_6903_1_182 (ec81416_6903_1_972 i)

private theorem ec81416_6903_1_982 :
    ∀ (i : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 1) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec81416_6903_1_821 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec81416_6903_1_808 i))) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec81416_6903_1_821 i) (ec81416_6903_1_808 i) Bool.false (nat_lit 1) (nat_lit 1) (ec81416_6903_1_856 i)

private theorem ec81416_6903_1_983 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83886200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886200) ec81416_6903_1_182 (ec81416_6903_1_972 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83886200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83886200) ec81416_6903_1_182 (ec81416_6903_1_972 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_6903_1_182 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 83886200) ec81416_6903_1_182 (ec81416_6903_1_972 i)

private theorem ec81416_6903_1_984 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83886200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886200) ec81416_6903_1_182 (ec81416_6903_1_972 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83886200) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886200) ec81416_6903_1_182 (ec81416_6903_1_972 i) d t :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 83886200) ec81416_6903_1_182 (ec81416_6903_1_972 i)

private theorem ec81416_6903_1_985 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_981 i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_981 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_6903_1_981 i)

private theorem ec81416_6903_1_986 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_981 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_981 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_6903_1_981 i)

private theorem ec81416_6903_1_987 :
    ∀ (i k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_981 i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_981 i) (Nat.mul (Nat.succ n) k) s :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_6903_1_981 i)

private theorem ec81416_6903_1_988 :
    ∀ (i k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_981 i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_981 i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_981 i) (Nat.add k l) (Bool.or s t) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_6903_1_981 i)

private theorem ec81416_6903_1_989 :
    ∀ (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_981 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_981 i) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_981 i) (Nat.add k l) Bool.true :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_6903_1_981 i)

private theorem ec81416_6903_1_990 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838861720) ec81416_6903_1_154 (ec81416_6903_1_977 i) ec81416_6903_1_154 (ec81416_6903_1_977 i) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 838861720) ec81416_6903_1_154 (ec81416_6903_1_977 i)

private theorem ec81416_6903_1_991 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 838861720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838861720) ec81416_6903_1_154 (ec81416_6903_1_977 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 838861720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 838861720) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838861720) ec81416_6903_1_154 (ec81416_6903_1_977 i) d t :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 838861720) ec81416_6903_1_154 (ec81416_6903_1_977 i)

private theorem ec81416_6903_1_992 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 838861720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838861720) ec81416_6903_1_154 (ec81416_6903_1_977 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 838861720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 838861720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 838861720) ec81416_6903_1_154 (ec81416_6903_1_977 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_6903_1_154 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 838861720) ec81416_6903_1_154 (ec81416_6903_1_977 i)

private theorem ec81416_6903_1_994 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 838861720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838861720) ec81416_6903_1_154 (ec81416_6903_1_977 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 838861720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 838861720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 838861720) ec81416_6903_1_154 (ec81416_6903_1_977 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_6903_1_154 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 838861720) ec81416_6903_1_154 (ec81416_6903_1_977 i)

private theorem ec81416_6903_1_995 :
    ∀ (i k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_993 i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_993 i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_993 i) (Nat.add k l) (Bool.or s t) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_6903_1_993 i)

private theorem ec81416_6903_1_996 :
    ∀ (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_993 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_993 i) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_993 i) (Nat.add k l) Bool.true :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_6903_1_993 i)

private theorem ec81416_6903_1_997 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_993 i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_993 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_6903_1_993 i)

private theorem ec81416_6903_1_998 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 180142550554771456) ec81416_6903_1_42 (ec81416_6903_1_838 i) ec81416_6903_1_10 ec81416_6903_1_258 :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 180142550554771456) ec81416_6903_1_42 (ec81416_6903_1_838 i) ec81416_6903_1_10 (ec81416_6903_1_804 i) ec81416_6903_1_258 (ec81416_6903_1_859 i)

private theorem ec81416_6903_1_999 :
    ∀ (i k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_993 i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_993 i) (Nat.mul (Nat.succ n) k) s :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_6903_1_993 i)

private theorem ec81416_6903_1_1000 :
    ∀ (i n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_981 i) ec81416_6903_1_70 ec81416_6903_1_246 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_981 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec81416_6903_1_70) (Nat.mul n ec81416_6903_1_246) :=
  fun (i : Nat) ↦ ec81416_6903_1_985 i ec81416_6903_1_70 ec81416_6903_1_246

private theorem ec81416_6903_1_1001 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_993 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_993 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_6903_1_993 i)

private theorem ec81416_6903_1_1002 :
    ∀ (i n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_993 i) ec81416_6903_1_70 ec81416_6903_1_242 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_993 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec81416_6903_1_70) (Nat.mul n ec81416_6903_1_242) :=
  fun (i : Nat) ↦ ec81416_6903_1_997 i ec81416_6903_1_70 ec81416_6903_1_242

private theorem ec81416_6903_1_1003 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516694630404) ec81416_6903_1_60 (ec81416_6903_1_850 i) ec81416_6903_1_15 ec81416_6903_1_264 :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4835703278458516694630404) ec81416_6903_1_60 (ec81416_6903_1_850 i) ec81416_6903_1_15 (ec81416_6903_1_811 i) ec81416_6903_1_264 (ec81416_6903_1_872 i)

private theorem ec81416_6903_1_1006 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec81416_6903_1_471 r t v) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6903_1_772 i)) :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_790 r t v (nat_lit 1) (ec81416_6903_1_772 i) (ec81416_6903_1_978 r t v i genericMarker)

private theorem ec81416_6903_1_1007 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 419443320) ec81416_6903_1_201 (ec81416_6903_1_875 i) ec81416_6903_1_94 ec81416_6903_1_506 :=
  fun (i : Nat) ↦ ec81416_6903_1_895 i ec81416_6903_1_94 (ec81416_6903_1_834 i) ec81416_6903_1_506 (ec81416_6903_1_901 i)

private theorem ec81416_6903_1_1008 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 180142550554771496) ec81416_6903_1_91 (ec81416_6903_1_877 i) ec81416_6903_1_56 (ec81416_6903_1_820 i) :=
  fun (i : Nat) ↦ ec81416_6903_1_883 i ec81416_6903_1_56 (ec81416_6903_1_804 i) (ec81416_6903_1_820 i) (ec81416_6903_1_892 i)

private theorem ec81416_6903_1_1009 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 180142550554771496) ec81416_6903_1_91 (ec81416_6903_1_876 i) ec81416_6903_1_56 (ec81416_6903_1_820 i) :=
  fun (i : Nat) ↦ ec81416_6903_1_889 i ec81416_6903_1_56 (ec81416_6903_1_805 i) (ec81416_6903_1_820 i) (ec81416_6903_1_888 i)

private theorem ec81416_6903_1_1011 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_6903_1_772 i) :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_784 r t v (ec81416_6903_1_772 i) (ec81416_6903_1_781 r t v) (ec81416_6903_1_776 r t v (nat_lit 2) (ec81416_6903_1_772 i) (ec81416_6903_1_978 r t v i genericMarker))

private theorem ec81416_6903_1_1013 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_6903_1_54 (ec81416_6903_1_898 i) ec81416_6903_1_32 (ec81416_6903_1_826 i) :=
  fun (i : Nat) ↦ ec81416_6903_1_112 (ec81416_6903_1_898 i) ec81416_6903_1_32 (ec81416_6903_1_809 i) (ec81416_6903_1_826 i) (ec81416_6903_1_906 i)

private theorem ec81416_6903_1_1014 :
    ∀ (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516694630404) ec81416_6903_1_60 (ec81416_6903_1_850 i)) ec81416_6903_1_70 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_6903_1_60 (nat_lit 1)) :=
  fun (i : Nat) ↦ ec81416_6903_1_873 i (nat_lit 1) ec81416_6903_1_70 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516694630404)) (ec81416_6903_1_1003 i)

private theorem ec81416_6903_1_1015 :
    ∀ (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec81416_6903_1_110 (ec81416_6903_1_894 i)) (ec81416_6903_1_804 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_6903_1_110 ec81416_6903_1_50) :=
  fun (i : Nat) ↦ ec81416_6903_1_917 i ec81416_6903_1_50 (ec81416_6903_1_804 i) (ec81416_6903_1_818 i) (ec81416_6903_1_918 i)

private theorem ec81416_6903_1_1016 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec81416_6903_1_110 (ec81416_6903_1_894 i) ec81416_6903_1_50 (ec81416_6903_1_818 i) :=
  fun (i : Nat) ↦ ec81416_6903_1_916 i ec81416_6903_1_50 (ec81416_6903_1_804 i) (ec81416_6903_1_818 i) (ec81416_6903_1_918 i)

private theorem ec81416_6903_1_1018 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec81416_6903_1_54 (ec81416_6903_1_915 i) ec81416_6903_1_32 (ec81416_6903_1_843 i) :=
  fun (i : Nat) ↦ ec81416_6903_1_112 (ec81416_6903_1_915 i) ec81416_6903_1_32 (ec81416_6903_1_808 i) (ec81416_6903_1_843 i) (ec81416_6903_1_924 i)

private theorem ec81416_6903_1_1019 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → @LT.lt Real Real.instLT (ec81416_6903_1_471 r t v) (ec81416_6903_1_822 i) :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_776 r t v (nat_lit 0) (ec81416_6903_1_822 i) (ec81416_6903_1_790 r t v (nat_lit 0) (ec81416_6903_1_803 i) (ec81416_6903_1_1006 r t v i genericMarker))

private theorem ec81416_6903_1_1021 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 419443320) ec81416_6903_1_201 (ec81416_6903_1_875 i) ec81416_6903_1_47 ec81416_6903_1_374 :=
  fun (i : Nat) ↦ ec81416_6903_1_895 i ec81416_6903_1_47 ec81416_6903_1_356 ec81416_6903_1_374 (ec81416_6903_1_1007 i)

private theorem ec81416_6903_1_1022 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 180142550577053716) ec81416_6903_1_97 (ec81416_6903_1_925 i) ec81416_6903_1_46 (ec81416_6903_1_836 i) :=
  fun (i : Nat) ↦ ec81416_6903_1_933 i ec81416_6903_1_46 (ec81416_6903_1_814 i) (ec81416_6903_1_836 i) (ec81416_6903_1_932 i)

private theorem ec81416_6903_1_1024 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 180142550554771496) ec81416_6903_1_91 (ec81416_6903_1_876 i) ec81416_6903_1_14 ec81416_6903_1_262 :=
  fun (i : Nat) ↦ ec81416_6903_1_889 i ec81416_6903_1_14 (ec81416_6903_1_770 i) ec81416_6903_1_262 (ec81416_6903_1_1009 i)

private theorem ec81416_6903_1_1025 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 180142550554771496) ec81416_6903_1_91 (ec81416_6903_1_877 i) ec81416_6903_1_14 ec81416_6903_1_262 :=
  fun (i : Nat) ↦ ec81416_6903_1_883 i ec81416_6903_1_14 (ec81416_6903_1_770 i) ec81416_6903_1_262 (ec81416_6903_1_1008 i)

private theorem ec81416_6903_1_1026 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2748757180456) ec81416_6903_1_101 (ec81416_6903_1_926 i) ec81416_6903_1_53 (ec81416_6903_1_853 i) :=
  fun (i : Nat) ↦ ec81416_6903_1_940 i ec81416_6903_1_53 (ec81416_6903_1_809 i) (ec81416_6903_1_853 i) (ec81416_6903_1_937 i)

private theorem ec81416_6903_1_1027 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5497558925352) ec81416_6903_1_115 (ec81416_6903_1_928 i) ec81416_6903_1_49 (ec81416_6903_1_866 i) :=
  fun (i : Nat) ↦ ec81416_6903_1_957 i ec81416_6903_1_49 (ec81416_6903_1_809 i) (ec81416_6903_1_866 i) (ec81416_6903_1_950 i)

private theorem ec81416_6903_1_1028 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec81416_6903_1_90 (ec81416_6903_1_927 i) ec81416_6903_1_66 (ec81416_6903_1_865 i) :=
  fun (i : Nat) ↦ ec81416_6903_1_956 i ec81416_6903_1_66 (ec81416_6903_1_811 i) (ec81416_6903_1_865 i) (ec81416_6903_1_951 i)

private theorem ec81416_6903_1_1030 :
    ∀ (i : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6903_1_798 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6903_1_805 i)) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec81416_6903_1_798 i) (ec81416_6903_1_805 i) (OAI.NumberTheory.Transcendence.Arith.Scl.eqComp (ec81416_6903_1_798 i) (ec81416_6903_1_770 i) (ec81416_6903_1_805 i) ((ec81416_6903_1_795 i).2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_6903_1_805 i) (ec81416_6903_1_770 i) (ec81416_6903_1_858 i) (ec81416_6903_1_880 i))) (ec81416_6903_1_791 i))

private theorem ec81416_6903_1_1031 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886132) ec81416_6903_1_116 (ec81416_6903_1_941 i) ec81416_6903_1_67 (ec81416_6903_1_863 i) :=
  fun (i : Nat) ↦ ec81416_6903_1_971 i ec81416_6903_1_67 (ec81416_6903_1_830 i) (ec81416_6903_1_863 i) (ec81416_6903_1_967 i)

private theorem ec81416_6903_1_1033 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec81416_6903_1_110 (ec81416_6903_1_894 i) ec81416_6903_1_12 ec81416_6903_1_253 :=
  fun (i : Nat) ↦ ec81416_6903_1_916 i ec81416_6903_1_12 (ec81416_6903_1_770 i) ec81416_6903_1_253 (ec81416_6903_1_1016 i)

private theorem ec81416_6903_1_1035 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 419443320) ec81416_6903_1_201 (ec81416_6903_1_875 i) ec81416_6903_1_6 ec81416_6903_1_231 :=
  fun (i : Nat) ↦ ec81416_6903_1_895 i ec81416_6903_1_6 ec81416_6903_1_126 ec81416_6903_1_231 (ec81416_6903_1_1021 i)

private theorem ec81416_6903_1_1036 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6903_1_806 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6903_1_803 i)) :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec81416_6903_1_806 i) (ec81416_6903_1_803 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec81416_6903_1_779 i) (ec81416_6903_1_772 i) ((ec81416_6903_1_792 i).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_6903_1_772 i) (ec81416_6903_1_1011 r t v i genericMarker))))

private theorem ec81416_6903_1_1037 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886200) ec81416_6903_1_182 (ec81416_6903_1_972 i) ec81416_6903_1_105 (ec81416_6903_1_934 i) :=
  fun (i : Nat) ↦ ec81416_6903_1_984 i ec81416_6903_1_105 ec81416_6903_1_40 (ec81416_6903_1_934 i) (ec81416_6903_1_979 i)

private theorem ec81416_6903_1_1038 :
    ∀ (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 180142550554771496) ec81416_6903_1_91 (ec81416_6903_1_877 i)) ec81416_6903_1_70 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_6903_1_91 (nat_lit 1)) :=
  fun (i : Nat) ↦ ec81416_6903_1_882 i (nat_lit 1) ec81416_6903_1_70 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 180142550554771496)) (ec81416_6903_1_1025 i)

private theorem ec81416_6903_1_1041 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838861720) ec81416_6903_1_154 (ec81416_6903_1_977 i) ec81416_6903_1_96 (ec81416_6903_1_911 i) :=
  fun (i : Nat) ↦ ec81416_6903_1_991 i ec81416_6903_1_96 (ec81416_6903_1_830 i) (ec81416_6903_1_911 i) (ec81416_6903_1_990 i)

private theorem ec81416_6903_1_1042 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 180142550577053716) ec81416_6903_1_97 (ec81416_6903_1_925 i) ec81416_6903_1_8 ec81416_6903_1_245 :=
  fun (i : Nat) ↦ ec81416_6903_1_933 i ec81416_6903_1_8 (ec81416_6903_1_805 i) ec81416_6903_1_245 (ec81416_6903_1_1022 i)

private theorem ec81416_6903_1_1045 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2748757180456) ec81416_6903_1_101 (ec81416_6903_1_926 i) ec81416_6903_1_1 ec81416_6903_1_219 :=
  fun (i : Nat) ↦ ec81416_6903_1_940 i ec81416_6903_1_1 (ec81416_6903_1_814 i) ec81416_6903_1_219 (ec81416_6903_1_1026 i)

private theorem ec81416_6903_1_1046 :
    ∀ (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 419443320) ec81416_6903_1_201 (ec81416_6903_1_875 i)) ec81416_6903_1_70 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_6903_1_201 (nat_lit 1)) :=
  fun (i : Nat) ↦ ec81416_6903_1_904 i (nat_lit 1) ec81416_6903_1_70 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 419443320)) (ec81416_6903_1_1035 i)

private theorem ec81416_6903_1_1047 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec81416_6903_1_90 (ec81416_6903_1_927 i) ec81416_6903_1_2 ec81416_6903_1_217 :=
  fun (i : Nat) ↦ ec81416_6903_1_956 i ec81416_6903_1_2 (ec81416_6903_1_828 i) ec81416_6903_1_217 (ec81416_6903_1_1028 i)

private theorem ec81416_6903_1_1048 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5497558925352) ec81416_6903_1_115 (ec81416_6903_1_928 i) ec81416_6903_1_37 ec81416_6903_1_240 :=
  fun (i : Nat) ↦ ec81416_6903_1_957 i ec81416_6903_1_37 (ec81416_6903_1_829 i) ec81416_6903_1_240 (ec81416_6903_1_1027 i)

private theorem ec81416_6903_1_1051 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886132) ec81416_6903_1_116 (ec81416_6903_1_941 i) ec81416_6903_1_23 ec81416_6903_1_271 :=
  fun (i : Nat) ↦ ec81416_6903_1_971 i ec81416_6903_1_23 (ec81416_6903_1_829 i) ec81416_6903_1_271 (ec81416_6903_1_1031 i)

private theorem ec81416_6903_1_1052 :
    ∀ (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 180142550577053716) ec81416_6903_1_97 (ec81416_6903_1_925 i)) ec81416_6903_1_70 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_6903_1_97 (nat_lit 1)) :=
  fun (i : Nat) ↦ ec81416_6903_1_929 i (nat_lit 1) ec81416_6903_1_70 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 180142550577053716)) (ec81416_6903_1_1042 i)

private theorem ec81416_6903_1_1055 :
    ∀ (i : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6903_1_808 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6903_1_809 i)) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec81416_6903_1_808 i) (ec81416_6903_1_809 i) (OAI.NumberTheory.Transcendence.Arith.Scl.eqComp (ec81416_6903_1_808 i) (ec81416_6903_1_814 i) (ec81416_6903_1_809 i) (ec81416_6903_1_1030 i) (ec81416_6903_1_861 i))

private theorem ec81416_6903_1_1058 :
    ∀ (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5497558925352) ec81416_6903_1_115 (ec81416_6903_1_928 i)) ec81416_6903_1_70 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_6903_1_115 (nat_lit 1)) :=
  fun (i : Nat) ↦ ec81416_6903_1_952 i (nat_lit 1) ec81416_6903_1_70 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5497558925352)) (ec81416_6903_1_1048 i)

private theorem ec81416_6903_1_1060 :
    ∀ (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516699086852) ec81416_6903_1_90 (ec81416_6903_1_927 i)) ec81416_6903_1_70 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_6903_1_90 (nat_lit 1)) :=
  fun (i : Nat) ↦ ec81416_6903_1_955 i (nat_lit 1) ec81416_6903_1_70 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516699086852)) (ec81416_6903_1_1047 i)

private theorem ec81416_6903_1_1061 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886200) ec81416_6903_1_182 (ec81416_6903_1_972 i) ec81416_6903_1_52 (ec81416_6903_1_862 i) :=
  fun (i : Nat) ↦ ec81416_6903_1_984 i ec81416_6903_1_52 (ec81416_6903_1_823 i) (ec81416_6903_1_862 i) (ec81416_6903_1_1037 i)

private theorem ec81416_6903_1_1062 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838861720) ec81416_6903_1_154 (ec81416_6903_1_977 i) ec81416_6903_1_64 (ec81416_6903_1_869 i) :=
  fun (i : Nat) ↦ ec81416_6903_1_991 i ec81416_6903_1_64 ec81416_6903_1_40 (ec81416_6903_1_869 i) (ec81416_6903_1_1041 i)

private theorem ec81416_6903_1_1063 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_6903_1_806 i) :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_6903_1_803 i) (ec81416_6903_1_806 i) (ec81416_6903_1_784 r t v (ec81416_6903_1_803 i) (ec81416_6903_1_781 r t v) (ec81416_6903_1_776 r t v (nat_lit 1) (ec81416_6903_1_803 i) (ec81416_6903_1_1006 r t v i genericMarker))) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec81416_6903_1_772 i) (ec81416_6903_1_779 i) (ec81416_6903_1_797 i) (ec81416_6903_1_1011 r t v i genericMarker))

private theorem ec81416_6903_1_1072 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6903_1_809 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6903_1_806 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 2))) :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec81416_6903_1_809 i) (ec81416_6903_1_806 i) Bool.false (nat_lit 1) (nat_lit 2) (ec81416_6903_1_851 i) ((by decide +kernel))).1 (ec81416_6903_1_1063 r t v i genericMarker)

private theorem ec81416_6903_1_1074 :
    ∀ (r t v : Real) (i d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63382530009566795712131943628800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63382530009566795712131943628800) ec81416_6903_1_449 (ec81416_6903_1_1073 r t v i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63382530009566795712131943628800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 63382530009566795712131943628800) d x t_1) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63382530009566795712131943628800) ec81416_6903_1_449 (ec81416_6903_1_1073 r t v i) d t_1 :=
  fun (r t v : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 63382530009566795712131943628800) ec81416_6903_1_449 (ec81416_6903_1_1073 r t v i)

private theorem ec81416_6903_1_1077 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886200) ec81416_6903_1_182 (ec81416_6903_1_972 i) ec81416_6903_1_31 ec81416_6903_1_270 :=
  fun (i : Nat) ↦ ec81416_6903_1_984 i ec81416_6903_1_31 (ec81416_6903_1_829 i) ec81416_6903_1_270 (ec81416_6903_1_1061 i)

private theorem ec81416_6903_1_1078 :
    ∀ (r t v : Real) (i d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63382530009566795712131943628800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63382530009566795712131943628800) ec81416_6903_1_449 (ec81416_6903_1_1073 r t v i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63382530009566795712131943628800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 63382530009566795712131943628800) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63382530009566795712131943628800) ec81416_6903_1_449 (ec81416_6903_1_1073 r t v i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_6903_1_449 d) :=
  fun (r t v : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 63382530009566795712131943628800) ec81416_6903_1_449 (ec81416_6903_1_1073 r t v i)

private theorem ec81416_6903_1_1079 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63382530009566795712131943628800) ec81416_6903_1_449 (ec81416_6903_1_1073 r t v i) ec81416_6903_1_449 (ec81416_6903_1_1073 r t v i) :=
  fun (r t v : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 63382530009566795712131943628800) ec81416_6903_1_449 (ec81416_6903_1_1073 r t v i)

private theorem ec81416_6903_1_1080 :
    ∀ (r t v : Real) (i d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63382530009566795712131943628800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63382530009566795712131943628800) ec81416_6903_1_449 (ec81416_6903_1_1073 r t v i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63382530009566795712131943628800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 63382530009566795712131943628800) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63382530009566795712131943628800) ec81416_6903_1_449 (ec81416_6903_1_1073 r t v i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_6903_1_449 d) :=
  fun (r t v : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 63382530009566795712131943628800) ec81416_6903_1_449 (ec81416_6903_1_1073 r t v i)

private theorem ec81416_6903_1_1081 :
    ∀ (r t v : Real) (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_1075 r t v i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_1075 r t v i) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) (Nat.add k l) Bool.false :=
  fun (r t v : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec81416_6903_1_1075 r t v i)

private theorem ec81416_6903_1_1082 :
    ∀ (r t v : Real) (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_1075 r t v i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_1075 r t v i) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) (Nat.add k l) Bool.false :=
  fun (r t v : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_6903_1_1075 r t v i)

private theorem ec81416_6903_1_1083 :
    ∀ (r t v : Real) (i k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) (Nat.mul (Nat.succ n) k) s :=
  fun (r t v : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_6903_1_1075 r t v i)

private theorem ec81416_6903_1_1084 :
    ∀ (r t v : Real) (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_1075 r t v i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_1075 r t v i) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) (Nat.add k l) Bool.false :=
  fun (r t v : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_6903_1_1075 r t v i)

private theorem ec81416_6903_1_1085 :
    ∀ (r t v : Real) (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_1075 r t v i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_1075 r t v i) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_1075 r t v i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (r t v : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec81416_6903_1_1075 r t v i)

private theorem ec81416_6903_1_1086 :
    ∀ (r t v : Real) (i k l : Nat) (s t_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) l t_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) (Nat.add k l) (Bool.or s t_1) :=
  fun (r t v : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_6903_1_1075 r t v i)

private theorem ec81416_6903_1_1087 :
    ∀ (r t v : Real) (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_1075 r t v i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_1075 r t v i) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) (Nat.add k l) Bool.true :=
  fun (r t v : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_6903_1_1075 r t v i)

private theorem ec81416_6903_1_1088 :
    ∀ (r t v : Real) (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_1075 r t v i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_1075 r t v i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (r t v : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_6903_1_1075 r t v i)

private theorem ec81416_6903_1_1089 :
    ∀ (r t v : Real) (i : Nat) (x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_1075 r t v i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_1075 r t v i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (r t v : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec81416_6903_1_1075 r t v i)

private theorem ec81416_6903_1_1090 :
    ∀ (r t v : Real) (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_1075 r t v i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_1075 r t v i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_1075 r t v i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (r t v : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec81416_6903_1_1075 r t v i)

private theorem ec81416_6903_1_1091 :
    ∀ (r t v : Real) (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_1075 r t v i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_1075 r t v i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (r t v : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_6903_1_1075 r t v i)

private theorem ec81416_6903_1_1092 :
    ∀ (r t v : Real) (i n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_1075 r t v i) ec81416_6903_1_70 ec81416_6903_1_455 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_1075 r t v i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec81416_6903_1_70) (Nat.mul n ec81416_6903_1_455) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1088 r t v i ec81416_6903_1_70 ec81416_6903_1_455

private theorem ec81416_6903_1_1094 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 838861720) ec81416_6903_1_154 (ec81416_6903_1_977 i) ec81416_6903_1_13 ec81416_6903_1_256 :=
  fun (i : Nat) ↦ ec81416_6903_1_991 i ec81416_6903_1_13 (ec81416_6903_1_834 i) ec81416_6903_1_256 (ec81416_6903_1_1062 i)

private theorem ec81416_6903_1_1098 :
    ∀ (r t v : Real) (i d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973595276072245488611570483200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307674973595276072245488611570483200) ec81416_6903_1_473 (ec81416_6903_1_1097 r t v i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973595276072245488611570483200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8307674973595276072245488611570483200) d x t_1) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307674973595276072245488611570483200) ec81416_6903_1_473 (ec81416_6903_1_1097 r t v i) d t_1 :=
  fun (r t v : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8307674973595276072245488611570483200) ec81416_6903_1_473 (ec81416_6903_1_1097 r t v i)

private theorem ec81416_6903_1_1099 :
    ∀ (r t v : Real) (i d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973595276072245488611570483200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307674973595276072245488611570483200) ec81416_6903_1_473 (ec81416_6903_1_1097 r t v i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973595276072245488611570483200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8307674973595276072245488611570483200) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8307674973595276072245488611570483200) ec81416_6903_1_473 (ec81416_6903_1_1097 r t v i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_6903_1_473 d) :=
  fun (r t v : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8307674973595276072245488611570483200) ec81416_6903_1_473 (ec81416_6903_1_1097 r t v i)

private theorem ec81416_6903_1_1100 :
    ∀ (r t v : Real) (i d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973595276072245488611570483200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307674973595276072245488611570483200) ec81416_6903_1_473 (ec81416_6903_1_1097 r t v i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973595276072245488611570483200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8307674973595276072245488611570483200) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8307674973595276072245488611570483200) ec81416_6903_1_473 (ec81416_6903_1_1097 r t v i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_6903_1_473 d) :=
  fun (r t v : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8307674973595276072245488611570483200) ec81416_6903_1_473 (ec81416_6903_1_1097 r t v i)

private theorem ec81416_6903_1_1102 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307674973595276072245488611570483200) ec81416_6903_1_473 (ec81416_6903_1_1097 r t v i) ec81416_6903_1_473 (ec81416_6903_1_1097 r t v i) :=
  fun (r t v : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8307674973595276072245488611570483200) ec81416_6903_1_473 (ec81416_6903_1_1097 r t v i)

private theorem ec81416_6903_1_1103 :
    ∀ (r t v : Real) (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_1101 r t v i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_1101 r t v i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (r t v : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_6903_1_1101 r t v i)

private theorem ec81416_6903_1_1104 :
    ∀ (r t v : Real) (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_1101 r t v i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_1101 r t v i) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) (Nat.add k l) Bool.false :=
  fun (r t v : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_6903_1_1101 r t v i)

private theorem ec81416_6903_1_1105 :
    ∀ (r t v : Real) (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_1101 r t v i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_1101 r t v i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_1101 r t v i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (r t v : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec81416_6903_1_1101 r t v i)

private theorem ec81416_6903_1_1106 :
    ∀ (r t v : Real) (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_1101 r t v i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_1101 r t v i) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_1101 r t v i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (r t v : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec81416_6903_1_1101 r t v i)

private theorem ec81416_6903_1_1107 :
    ∀ (r t v : Real) (i k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) (Nat.mul (Nat.succ n) k) s :=
  fun (r t v : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_6903_1_1101 r t v i)

private theorem ec81416_6903_1_1108 :
    ∀ (r t v : Real) (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_1101 r t v i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_1101 r t v i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (r t v : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_6903_1_1101 r t v i)

private theorem ec81416_6903_1_1109 :
    ∀ (r t v : Real) (i k l : Nat) (s t_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) l t_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) (Nat.add k l) (Bool.or s t_1) :=
  fun (r t v : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_6903_1_1101 r t v i)

private theorem ec81416_6903_1_1110 :
    ∀ (r t v : Real) (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_1101 r t v i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_1101 r t v i) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) (Nat.add k l) Bool.true :=
  fun (r t v : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_6903_1_1101 r t v i)

private theorem ec81416_6903_1_1111 :
    ∀ (r t v : Real) (i : Nat) (x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_1101 r t v i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_1101 r t v i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (r t v : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec81416_6903_1_1101 r t v i)

private theorem ec81416_6903_1_1112 :
    ∀ (r t v : Real) (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_1101 r t v i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_1101 r t v i) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) (Nat.add k l) Bool.false :=
  fun (r t v : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec81416_6903_1_1101 r t v i)

private theorem ec81416_6903_1_1113 :
    ∀ (r t v : Real) (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_1101 r t v i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_1101 r t v i) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) (Nat.add k l) Bool.false :=
  fun (r t v : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_6903_1_1101 r t v i)

private theorem ec81416_6903_1_1114 :
    ∀ (r t v : Real) (i n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_1101 r t v i) ec81416_6903_1_70 ec81416_6903_1_493 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_1101 r t v i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec81416_6903_1_70) (Nat.mul n ec81416_6903_1_493) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1103 r t v i ec81416_6903_1_70 ec81416_6903_1_493

private theorem ec81416_6903_1_1115 :
    ∀ (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83886200) ec81416_6903_1_182 (ec81416_6903_1_972 i)) ec81416_6903_1_70 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_6903_1_182 (nat_lit 1)) :=
  fun (i : Nat) ↦ ec81416_6903_1_983 i (nat_lit 1) ec81416_6903_1_70 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83886200)) (ec81416_6903_1_1077 i)

private theorem ec81416_6903_1_1116 :
    ∀ (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 838861720) ec81416_6903_1_154 (ec81416_6903_1_977 i)) ec81416_6903_1_70 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_6903_1_154 (nat_lit 1)) :=
  fun (i : Nat) ↦ ec81416_6903_1_994 i (nat_lit 1) ec81416_6903_1_70 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 838861720)) (ec81416_6903_1_1094 i)

private theorem ec81416_6903_1_1117 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63382530009566795712131943628800) ec81416_6903_1_449 (ec81416_6903_1_1073 r t v i) ec81416_6903_1_437 (ec81416_6903_1_1070 r t v i) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1074 r t v i ec81416_6903_1_437 (ec81416_6903_1_814 i) (ec81416_6903_1_1070 r t v i) (ec81416_6903_1_1079 r t v i)

private theorem ec81416_6903_1_1118 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_6903_1_809 i) :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_103 (ec81416_6903_1_898 i) (Nat.add ec81416_6903_1_178 ec81416_6903_1_350) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_6903_1_809 i) (nat_lit 0) ec81416_6903_1_191 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec81416_6903_1_909 i)) (ec81416_6903_1_908 i ec81416_6903_1_32 (ec81416_6903_1_809 i) (ec81416_6903_1_826 i) (ec81416_6903_1_906 i)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_6903_1_909 i) ec81416_6903_1_178 ec81416_6903_1_350 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_6903_1_909 i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_6903_1_806 i) (nat_lit 0) ec81416_6903_1_84 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_6903_1_909 i)) (ec81416_6903_1_910 i (nat_lit 1) (ec81416_6903_1_806 i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec81416_6903_1_1013 i)) (ec81416_6903_1_1063 r t v i genericMarker)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_6903_1_909 i) (ec81416_6903_1_806 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec81416_6903_1_809 i)) ec81416_6903_1_106 ec81416_6903_1_263 (ec81416_6903_1_908 i (nat_lit 1) (ec81416_6903_1_806 i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec81416_6903_1_1013 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_6903_1_909 i) (ec81416_6903_1_809 i) ec81416_6903_1_174 (nat_lit 2) (ec81416_6903_1_910 i ec81416_6903_1_32 (ec81416_6903_1_809 i) (ec81416_6903_1_826 i) (ec81416_6903_1_906 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec81416_6903_1_809 i) (ec81416_6903_1_806 i) Bool.false (nat_lit 1) (nat_lit 1) (ec81416_6903_1_851 i))))

private theorem ec81416_6903_1_1119 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307674973595276072245488611570483200) ec81416_6903_1_473 (ec81416_6903_1_1097 r t v i) ec81416_6903_1_462 (ec81416_6903_1_1096 r t v i) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1098 r t v i ec81416_6903_1_462 (ec81416_6903_1_814 i) (ec81416_6903_1_1096 r t v i) (ec81416_6903_1_1102 r t v i)

private theorem ec81416_6903_1_1120 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_6903_1_808 i) :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_6903_1_814 i) (ec81416_6903_1_808 i) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_6903_1_809 i) (ec81416_6903_1_814 i) (ec81416_6903_1_1118 r t v i genericMarker) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec81416_6903_1_814 i) (ec81416_6903_1_809 i) (ec81416_6903_1_861 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec81416_6903_1_808 i) (ec81416_6903_1_814 i) (ec81416_6903_1_1030 i))

private theorem ec81416_6903_1_1121 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6903_1_821 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6903_1_808 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 2))) :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec81416_6903_1_821 i) (ec81416_6903_1_808 i) Bool.false (nat_lit 1) (nat_lit 2) (ec81416_6903_1_856 i) ((by decide +kernel))).1 (ec81416_6903_1_1120 r t v i genericMarker)

private theorem ec81416_6903_1_1122 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63382530009566795712131943628800) ec81416_6903_1_449 (ec81416_6903_1_1073 r t v i) ec81416_6903_1_435 (ec81416_6903_1_1069 r t v i) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1074 r t v i ec81416_6903_1_435 (ec81416_6903_1_19 t) (ec81416_6903_1_1069 r t v i) (ec81416_6903_1_1117 r t v i)

private theorem ec81416_6903_1_1123 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307674973595276072245488611570483200) ec81416_6903_1_473 (ec81416_6903_1_1097 r t v i) ec81416_6903_1_456 (ec81416_6903_1_1095 r t v i) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1098 r t v i ec81416_6903_1_456 (ec81416_6903_1_812 t i) (ec81416_6903_1_1095 r t v i) (ec81416_6903_1_1119 r t v i)

private theorem ec81416_6903_1_1124 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63382530009566795712131943628800) ec81416_6903_1_449 (ec81416_6903_1_1073 r t v i) ec81416_6903_1_424 (ec81416_6903_1_1068 r t v i) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1074 r t v i ec81416_6903_1_424 ec81416_6903_1_41 (ec81416_6903_1_1068 r t v i) (ec81416_6903_1_1122 r t v i)

private theorem ec81416_6903_1_1125 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_6903_1_821 i) :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_103 (ec81416_6903_1_915 i) (Nat.add ec81416_6903_1_238 ec81416_6903_1_346) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_6903_1_821 i) (nat_lit 0) ec81416_6903_1_106 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec81416_6903_1_919 i)) (ec81416_6903_1_922 i (nat_lit 1) (ec81416_6903_1_821 i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec81416_6903_1_1018 i)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_6903_1_919 i) ec81416_6903_1_238 ec81416_6903_1_346 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_6903_1_919 i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_6903_1_808 i) (nat_lit 0) ec81416_6903_1_174 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_6903_1_919 i)) (ec81416_6903_1_921 i ec81416_6903_1_32 (ec81416_6903_1_808 i) (ec81416_6903_1_843 i) (ec81416_6903_1_924 i)) (ec81416_6903_1_1120 r t v i genericMarker)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_6903_1_919 i) (ec81416_6903_1_808 i) (ec81416_6903_1_841 i) ec81416_6903_1_191 ec81416_6903_1_159 (ec81416_6903_1_922 i ec81416_6903_1_32 (ec81416_6903_1_808 i) (ec81416_6903_1_843 i) (ec81416_6903_1_924 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_6903_1_919 i) (ec81416_6903_1_821 i) ec81416_6903_1_84 (nat_lit 2) (ec81416_6903_1_921 i (nat_lit 1) (ec81416_6903_1_821 i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec81416_6903_1_1018 i))) (ec81416_6903_1_982 i)))

private theorem ec81416_6903_1_1126 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6903_1_821 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_6903_1_821 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec81416_6903_1_821 i)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_6903_1_821 i) (ec81416_6903_1_1125 r t v i genericMarker))

private theorem ec81416_6903_1_1127 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307674973595276072245488611570483200) ec81416_6903_1_473 (ec81416_6903_1_1097 r t v i) ec81416_6903_1_450 (ec81416_6903_1_1093 r t v i) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1098 r t v i ec81416_6903_1_450 r (ec81416_6903_1_1093 r t v i) (ec81416_6903_1_1123 r t v i)

private theorem ec81416_6903_1_1128 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63382530009566795712131943628800) ec81416_6903_1_449 (ec81416_6903_1_1073 r t v i) ec81416_6903_1_413 (ec81416_6903_1_1064 r t v i) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1074 r t v i ec81416_6903_1_413 (ec81416_6903_1_830 i) (ec81416_6903_1_1064 r t v i) (ec81416_6903_1_1124 r t v i)

private theorem ec81416_6903_1_1129 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307674973595276072245488611570483200) ec81416_6903_1_473 (ec81416_6903_1_1097 r t v i) ec81416_6903_1_439 (ec81416_6903_1_1076 r t v i) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1098 r t v i ec81416_6903_1_439 ec81416_6903_1_41 (ec81416_6903_1_1076 r t v i) (ec81416_6903_1_1127 r t v i)

private theorem ec81416_6903_1_1130 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63382530009566795712131943628800) ec81416_6903_1_449 (ec81416_6903_1_1073 r t v i) ec81416_6903_1_407 (ec81416_6903_1_1057 r t v i) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1074 r t v i ec81416_6903_1_407 (ec81416_6903_1_816 i) (ec81416_6903_1_1057 r t v i) (ec81416_6903_1_1128 r t v i)

private theorem ec81416_6903_1_1131 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63382530009566795712131943628800) ec81416_6903_1_449 (ec81416_6903_1_1073 r t v i) ec81416_6903_1_403 (ec81416_6903_1_1056 r t v i) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1074 r t v i ec81416_6903_1_403 (ec81416_6903_1_28 v) (ec81416_6903_1_1056 r t v i) (ec81416_6903_1_1130 r t v i)

private theorem ec81416_6903_1_1132 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307674973595276072245488611570483200) ec81416_6903_1_473 (ec81416_6903_1_1097 r t v i) ec81416_6903_1_434 (ec81416_6903_1_1071 r t v i) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1098 r t v i ec81416_6903_1_434 (ec81416_6903_1_830 i) (ec81416_6903_1_1071 r t v i) (ec81416_6903_1_1129 r t v i)

private theorem ec81416_6903_1_1133 :
    ∀ (r t v : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63382530009566795712131943628800) ec81416_6903_1_449 (ec81416_6903_1_1073 r t v i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec81416_6903_1_40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_6903_1_449 ec81416_6903_1_392) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1078 r t v i ec81416_6903_1_392 ec81416_6903_1_40 (ec81416_6903_1_1054 r t v i) (ec81416_6903_1_1131 r t v i)

private theorem ec81416_6903_1_1134 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63382530009566795712131943628800) ec81416_6903_1_449 (ec81416_6903_1_1073 r t v i) ec81416_6903_1_392 (ec81416_6903_1_1054 r t v i) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1074 r t v i ec81416_6903_1_392 ec81416_6903_1_40 (ec81416_6903_1_1054 r t v i) (ec81416_6903_1_1131 r t v i)

private theorem ec81416_6903_1_1135 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → @LT.lt Real Real.instLT ec81416_6903_1_121 (ec81416_6903_1_848 i) :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 83886200) ec81416_6903_1_182 (ec81416_6903_1_972 i) (Nat.add ec81416_6903_1_412 ec81416_6903_1_594) ec81416_6903_1_121 (ec81416_6903_1_848 i) (Nat.mul (nat_lit 20971513) ec81416_6903_1_246) (Nat.mul (nat_lit 10) ec81416_6903_1_282) (ec81416_6903_1_1000 i (nat_lit 20971513) (ec81416_6903_1_1115 i)) (ec81416_6903_1_986 i (ec81416_6903_1_829 i) ec81416_6903_1_282 (nat_lit 10) (ec81416_6903_1_980 i ec81416_6903_1_31 (ec81416_6903_1_829 i) ec81416_6903_1_270 (ec81416_6903_1_1061 i))) (nat_lit 0) ((by decide +kernel)) (ec81416_6903_1_988 i ec81416_6903_1_412 ec81416_6903_1_594 Bool.true Bool.true (ec81416_6903_1_987 i ec81416_6903_1_402 Bool.true (nat_lit 9) (ec81416_6903_1_989 i ec81416_6903_1_148 (ec81416_6903_1_823 i) ec81416_6903_1_286 ec81416_6903_1_325 (ec81416_6903_1_986 i ec81416_6903_1_70 ec81416_6903_1_237 (nat_lit 2097152) (ec81416_6903_1_980 i (nat_lit 1) ec81416_6903_1_70 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83886200)) (ec81416_6903_1_1077 i))) (ec81416_6903_1_983 i ec81416_6903_1_52 (ec81416_6903_1_823 i) (ec81416_6903_1_862 i) (ec81416_6903_1_1037 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec81416_6903_1_148 (ec81416_6903_1_822 i) (ec81416_6903_1_823 i) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS ec81416_6903_1_148 (ec81416_6903_1_783 r t v) (ec81416_6903_1_822 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12582916) ec81416_6903_1_107 (ec81416_6903_1_600 r t v) (Nat.add ec81416_6903_1_388 ec81416_6903_1_395) ec81416_6903_1_148 (ec81416_6903_1_783 r t v) (Nat.mul (nat_lit 2097152) ec81416_6903_1_176) (ec81416_6903_1_136 ec81416_6903_1_65) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_6903_1_787 r t v) ec81416_6903_1_70 ec81416_6903_1_176 (nat_lit 2097152) (ec81416_6903_1_775 r t v (nat_lit 1) ec81416_6903_1_70 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) (ec81416_6903_1_785 r t v))) (ec81416_6903_1_788 r t v ec81416_6903_1_65 (ec81416_6903_1_783 r t v) ec81416_6903_1_428 (ec81416_6903_1_778 r t v)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_6903_1_787 r t v) ec81416_6903_1_388 ec81416_6903_1_395 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_6903_1_787 r t v) ec81416_6903_1_370 Bool.false (nat_lit 1048575) (ec81416_6903_1_786 r t v ec81416_6903_1_140 ec81416_6903_1_344 ec81416_6903_1_233 ec81416_6903_1_267 (ec81416_6903_1_774 r t v ec81416_6903_1_70 ec81416_6903_1_166 (nat_lit 2) (ec81416_6903_1_788 r t v (nat_lit 1) ec81416_6903_1_70 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) (ec81416_6903_1_785 r t v))) (ec81416_6903_1_775 r t v ec81416_6903_1_38 ec81416_6903_1_344 ec81416_6903_1_268 (ec81416_6903_1_771 r t v)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec81416_6903_1_344 ec81416_6903_1_140 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec81416_6903_1_344 ec81416_6903_1_70 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))) (ec81416_6903_1_786 r t v (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec81416_6903_1_344) (ec81416_6903_1_783 r t v) ec81416_6903_1_306 ec81416_6903_1_278 (ec81416_6903_1_774 r t v ec81416_6903_1_344 ec81416_6903_1_235 (nat_lit 1048576) (ec81416_6903_1_788 r t v ec81416_6903_1_38 ec81416_6903_1_344 ec81416_6903_1_268 (ec81416_6903_1_771 r t v))) (ec81416_6903_1_775 r t v ec81416_6903_1_65 (ec81416_6903_1_783 r t v) ec81416_6903_1_428 (ec81416_6903_1_778 r t v)) (ec81416_6903_1_773 r t v ec81416_6903_1_344 (ec81416_6903_1_789 r t v ec81416_6903_1_146 ec81416_6903_1_357 (ec81416_6903_1_655 r t v))).1))) (ec81416_6903_1_1019 r t v i genericMarker)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec81416_6903_1_823 i) (ec81416_6903_1_822 i) (ec81416_6903_1_1036 r t v i genericMarker))))) (ec81416_6903_1_988 i ec81416_6903_1_415 ec81416_6903_1_495 Bool.true Bool.false (ec81416_6903_1_989 i ec81416_6903_1_169 ec81416_6903_1_69 ec81416_6903_1_295 ec81416_6903_1_353 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec81416_6903_1_981 i) ec81416_6903_1_122 ec81416_6903_1_295 (ec81416_6903_1_1000 i (nat_lit 7) (ec81416_6903_1_1115 i))) (ec81416_6903_1_985 i ec81416_6903_1_40 ec81416_6903_1_337 (nat_lit 10) (ec81416_6903_1_983 i ec81416_6903_1_105 ec81416_6903_1_40 (ec81416_6903_1_934 i) (ec81416_6903_1_979 i))) ec81416_6903_1_768) (ec81416_6903_1_987 i ec81416_6903_1_475 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_6903_1_981 i) (ec81416_6903_1_842 i) (ec81416_6903_1_829 i) ec81416_6903_1_417 ec81416_6903_1_299 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec81416_6903_1_981 i) (ec81416_6903_1_823 i) ec81416_6903_1_40 ec81416_6903_1_321 ec81416_6903_1_335 (ec81416_6903_1_980 i ec81416_6903_1_52 (ec81416_6903_1_823 i) (ec81416_6903_1_862 i) (ec81416_6903_1_1037 i)) (ec81416_6903_1_980 i ec81416_6903_1_105 ec81416_6903_1_40 (ec81416_6903_1_934 i) (ec81416_6903_1_979 i))) (ec81416_6903_1_983 i ec81416_6903_1_31 (ec81416_6903_1_829 i) ec81416_6903_1_270 (ec81416_6903_1_1061 i)) (ec81416_6903_1_1072 r t v i genericMarker)))))

private theorem ec81416_6903_1_1136 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307674973595276072245488611570483200) ec81416_6903_1_473 (ec81416_6903_1_1097 r t v i) ec81416_6903_1_427 (ec81416_6903_1_1067 r t v i) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1098 r t v i ec81416_6903_1_427 (ec81416_6903_1_816 i) (ec81416_6903_1_1067 r t v i) (ec81416_6903_1_1132 r t v i)

private theorem ec81416_6903_1_1137 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63382530009566795712131943628800) ec81416_6903_1_449 (ec81416_6903_1_1073 r t v i) ec81416_6903_1_379 (ec81416_6903_1_1050 r t v i) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1074 r t v i ec81416_6903_1_379 (ec81416_6903_1_823 i) (ec81416_6903_1_1050 r t v i) (ec81416_6903_1_1134 r t v i)

private theorem ec81416_6903_1_1138 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307674973595276072245488611570483200) ec81416_6903_1_473 (ec81416_6903_1_1097 r t v i) ec81416_6903_1_414 (ec81416_6903_1_1066 r t v i) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1098 r t v i ec81416_6903_1_414 ec81416_6903_1_40 (ec81416_6903_1_1066 r t v i) (ec81416_6903_1_1136 r t v i)

private theorem ec81416_6903_1_1139 :
    ∀ (r t v : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8307674973595276072245488611570483200) ec81416_6903_1_473 (ec81416_6903_1_1097 r t v i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec81416_6903_1_40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_6903_1_473 ec81416_6903_1_414) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1100 r t v i ec81416_6903_1_414 ec81416_6903_1_40 (ec81416_6903_1_1066 r t v i) (ec81416_6903_1_1136 r t v i)

private theorem ec81416_6903_1_1140 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63382530009566795712131943628800) ec81416_6903_1_449 (ec81416_6903_1_1073 r t v i) ec81416_6903_1_369 (ec81416_6903_1_1044 r t v i) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1074 r t v i ec81416_6903_1_369 (ec81416_6903_1_840 v i) (ec81416_6903_1_1044 r t v i) (ec81416_6903_1_1137 r t v i)

private theorem ec81416_6903_1_1141 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307674973595276072245488611570483200) ec81416_6903_1_473 (ec81416_6903_1_1097 r t v i) ec81416_6903_1_409 (ec81416_6903_1_1065 r t v i) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1098 r t v i ec81416_6903_1_409 (ec81416_6903_1_28 v) (ec81416_6903_1_1065 r t v i) (ec81416_6903_1_1138 r t v i)

private theorem ec81416_6903_1_1142 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63382530009566795712131943628800) ec81416_6903_1_449 (ec81416_6903_1_1073 r t v i) ec81416_6903_1_359 (ec81416_6903_1_1039 r t v i) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1074 r t v i ec81416_6903_1_359 (ec81416_6903_1_834 i) (ec81416_6903_1_1039 r t v i) (ec81416_6903_1_1140 r t v i)

private theorem ec81416_6903_1_1143 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63382530009566795712131943628800) ec81416_6903_1_449 (ec81416_6903_1_1073 r t v i) ec81416_6903_1_348 (ec81416_6903_1_1032 r t v i) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1074 r t v i ec81416_6903_1_348 (ec81416_6903_1_822 i) (ec81416_6903_1_1032 r t v i) (ec81416_6903_1_1142 r t v i)

private theorem ec81416_6903_1_1144 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307674973595276072245488611570483200) ec81416_6903_1_473 (ec81416_6903_1_1097 r t v i) ec81416_6903_1_400 (ec81416_6903_1_1059 r t v i) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1098 r t v i ec81416_6903_1_400 (ec81416_6903_1_823 i) (ec81416_6903_1_1059 r t v i) (ec81416_6903_1_1141 r t v i)

private theorem ec81416_6903_1_1145 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63382530009566795712131943628800) ec81416_6903_1_449 (ec81416_6903_1_1073 r t v i) ec81416_6903_1_336 (ec81416_6903_1_1023 r t v i) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1074 r t v i ec81416_6903_1_336 (ec81416_6903_1_829 i) (ec81416_6903_1_1023 r t v i) (ec81416_6903_1_1143 r t v i)

private theorem ec81416_6903_1_1146 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307674973595276072245488611570483200) ec81416_6903_1_473 (ec81416_6903_1_1097 r t v i) ec81416_6903_1_390 (ec81416_6903_1_1053 r t v i) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1098 r t v i ec81416_6903_1_390 (ec81416_6903_1_840 v i) (ec81416_6903_1_1053 r t v i) (ec81416_6903_1_1144 r t v i)

private theorem ec81416_6903_1_1147 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63382530009566795712131943628800) ec81416_6903_1_449 (ec81416_6903_1_1073 r t v i) ec81416_6903_1_323 (ec81416_6903_1_1017 r t v i) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1074 r t v i ec81416_6903_1_323 (ec81416_6903_1_801 i) (ec81416_6903_1_1017 r t v i) (ec81416_6903_1_1145 r t v i)

private theorem ec81416_6903_1_1148 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307674973595276072245488611570483200) ec81416_6903_1_473 (ec81416_6903_1_1097 r t v i) ec81416_6903_1_375 (ec81416_6903_1_1049 r t v i) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1098 r t v i ec81416_6903_1_375 (ec81416_6903_1_834 i) (ec81416_6903_1_1049 r t v i) (ec81416_6903_1_1146 r t v i)

private theorem ec81416_6903_1_1149 :
    ∀ (r t v : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63382530009566795712131943628800) ec81416_6903_1_449 (ec81416_6903_1_1073 r t v i)) (ec81416_6903_1_783 r t v) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_6903_1_449 ec81416_6903_1_310) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1080 r t v i ec81416_6903_1_310 (ec81416_6903_1_783 r t v) (ec81416_6903_1_1012 t i) (ec81416_6903_1_1147 r t v i)

private theorem ec81416_6903_1_1150 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63382530009566795712131943628800) ec81416_6903_1_449 (ec81416_6903_1_1073 r t v i) ec81416_6903_1_310 (ec81416_6903_1_1012 t i) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1074 r t v i ec81416_6903_1_310 (ec81416_6903_1_783 r t v) (ec81416_6903_1_1012 t i) (ec81416_6903_1_1147 r t v i)

private theorem ec81416_6903_1_1151 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63382530009566795712131943628800) ec81416_6903_1_449 (ec81416_6903_1_1073 r t v i) ec81416_6903_1_234 (ec81416_6903_1_1005 i) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1074 r t v i ec81416_6903_1_234 (ec81416_6903_1_847 t i) (ec81416_6903_1_1005 i) (ec81416_6903_1_1150 r t v i)

private theorem ec81416_6903_1_1152 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307674973595276072245488611570483200) ec81416_6903_1_473 (ec81416_6903_1_1097 r t v i) ec81416_6903_1_362 (ec81416_6903_1_1043 r t v i) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1098 r t v i ec81416_6903_1_362 (ec81416_6903_1_822 i) (ec81416_6903_1_1043 r t v i) (ec81416_6903_1_1148 r t v i)

private theorem ec81416_6903_1_1153 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63382530009566795712131943628800) ec81416_6903_1_449 (ec81416_6903_1_1073 r t v i) ec81416_6903_1_179 (ec81416_6903_1_968 i) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1074 r t v i ec81416_6903_1_179 (ec81416_6903_1_808 i) (ec81416_6903_1_968 i) (ec81416_6903_1_1151 r t v i)

private theorem ec81416_6903_1_1154 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307674973595276072245488611570483200) ec81416_6903_1_473 (ec81416_6903_1_1097 r t v i) ec81416_6903_1_355 (ec81416_6903_1_1040 r t v i) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1098 r t v i ec81416_6903_1_355 (ec81416_6903_1_829 i) (ec81416_6903_1_1040 r t v i) (ec81416_6903_1_1152 r t v i)

private theorem ec81416_6903_1_1155 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63382530009566795712131943628800) ec81416_6903_1_449 (ec81416_6903_1_1073 r t v i) ec81416_6903_1_111 (ec81416_6903_1_930 i) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1074 r t v i ec81416_6903_1_111 ec81416_6903_1_356 (ec81416_6903_1_930 i) (ec81416_6903_1_1153 r t v i)

private theorem ec81416_6903_1_1156 :
    ∀ (r t v : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63382530009566795712131943628800) ec81416_6903_1_449 (ec81416_6903_1_1073 r t v i)) ec81416_6903_1_356 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_6903_1_449 ec81416_6903_1_111) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1080 r t v i ec81416_6903_1_111 ec81416_6903_1_356 (ec81416_6903_1_930 i) (ec81416_6903_1_1153 r t v i)

private theorem ec81416_6903_1_1157 :
    ∀ (r t v : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_1075 r t v i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec81416_6903_1_356) (Nat.mul (nat_lit 1) ec81416_6903_1_490) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1088 r t v i ec81416_6903_1_356 ec81416_6903_1_490 (nat_lit 1) (ec81416_6903_1_1156 r t v i)

private theorem ec81416_6903_1_1158 :
    ∀ (r t v : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63382530009566795712131943628800) ec81416_6903_1_449 (ec81416_6903_1_1073 r t v i)) (ec81416_6903_1_821 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_6903_1_449 ec81416_6903_1_62) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1080 r t v i ec81416_6903_1_62 (ec81416_6903_1_821 i) (ec81416_6903_1_860 i) (ec81416_6903_1_1155 r t v i)

private theorem ec81416_6903_1_1159 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63382530009566795712131943628800) ec81416_6903_1_449 (ec81416_6903_1_1073 r t v i) ec81416_6903_1_62 (ec81416_6903_1_860 i) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1074 r t v i ec81416_6903_1_62 (ec81416_6903_1_821 i) (ec81416_6903_1_860 i) (ec81416_6903_1_1155 r t v i)

private theorem ec81416_6903_1_1160 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307674973595276072245488611570483200) ec81416_6903_1_473 (ec81416_6903_1_1097 r t v i) ec81416_6903_1_351 (ec81416_6903_1_1034 r t v i) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1098 r t v i ec81416_6903_1_351 (ec81416_6903_1_801 i) (ec81416_6903_1_1034 r t v i) (ec81416_6903_1_1154 r t v i)

private theorem ec81416_6903_1_1161 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63382530009566795712131943628800) ec81416_6903_1_449 (ec81416_6903_1_1073 r t v i) ec81416_6903_1_3 ec81416_6903_1_261 :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1074 r t v i ec81416_6903_1_3 (ec81416_6903_1_828 i) ec81416_6903_1_261 (ec81416_6903_1_1159 r t v i)

private theorem ec81416_6903_1_1162 :
    ∀ (r t v : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8307674973595276072245488611570483200) ec81416_6903_1_473 (ec81416_6903_1_1097 r t v i)) (ec81416_6903_1_783 r t v) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_6903_1_473 ec81416_6903_1_340) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1099 r t v i ec81416_6903_1_340 (ec81416_6903_1_783 r t v) (ec81416_6903_1_1029 r t v i) (ec81416_6903_1_1160 r t v i)

private theorem ec81416_6903_1_1163 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307674973595276072245488611570483200) ec81416_6903_1_473 (ec81416_6903_1_1097 r t v i) ec81416_6903_1_340 (ec81416_6903_1_1029 r t v i) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1098 r t v i ec81416_6903_1_340 (ec81416_6903_1_783 r t v) (ec81416_6903_1_1029 r t v i) (ec81416_6903_1_1160 r t v i)

private theorem ec81416_6903_1_1164 :
    ∀ (r t v : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63382530009566795712131943628800) ec81416_6903_1_449 (ec81416_6903_1_1073 r t v i)) ec81416_6903_1_70 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_6903_1_449 (nat_lit 1)) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1080 r t v i (nat_lit 1) ec81416_6903_1_70 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 63382530009566795712131943628800)) (ec81416_6903_1_1161 r t v i)

private theorem ec81416_6903_1_1165 :
    ∀ (r t v : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8307674973595276072245488611570483200) ec81416_6903_1_473 (ec81416_6903_1_1097 r t v i)) (ec81416_6903_1_827 r t i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_6903_1_473 ec81416_6903_1_330) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1099 r t v i ec81416_6903_1_330 (ec81416_6903_1_827 r t i) (ec81416_6903_1_1020 r t v i) (ec81416_6903_1_1163 r t v i)

private theorem ec81416_6903_1_1166 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307674973595276072245488611570483200) ec81416_6903_1_473 (ec81416_6903_1_1097 r t v i) ec81416_6903_1_330 (ec81416_6903_1_1020 r t v i) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1098 r t v i ec81416_6903_1_330 (ec81416_6903_1_827 r t i) (ec81416_6903_1_1020 r t v i) (ec81416_6903_1_1163 r t v i)

private theorem ec81416_6903_1_1167 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307674973595276072245488611570483200) ec81416_6903_1_473 (ec81416_6903_1_1097 r t v i) ec81416_6903_1_277 (ec81416_6903_1_1010 t v i) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1098 r t v i ec81416_6903_1_277 (ec81416_6903_1_844 r t i) (ec81416_6903_1_1010 t v i) (ec81416_6903_1_1166 r t v i)

private theorem ec81416_6903_1_1168 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307674973595276072245488611570483200) ec81416_6903_1_473 (ec81416_6903_1_1097 r t v i) ec81416_6903_1_251 (ec81416_6903_1_1004 t i) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1098 r t v i ec81416_6903_1_251 (ec81416_6903_1_819 v i) (ec81416_6903_1_1004 t i) (ec81416_6903_1_1167 r t v i)

private theorem ec81416_6903_1_1169 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307674973595276072245488611570483200) ec81416_6903_1_473 (ec81416_6903_1_1097 r t v i) ec81416_6903_1_185 (ec81416_6903_1_949 i) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1098 r t v i ec81416_6903_1_185 (ec81416_6903_1_833 t i) (ec81416_6903_1_949 i) (ec81416_6903_1_1168 r t v i)

private theorem ec81416_6903_1_1170 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307674973595276072245488611570483200) ec81416_6903_1_473 (ec81416_6903_1_1097 r t v i) ec81416_6903_1_99 (ec81416_6903_1_890 i) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1098 r t v i ec81416_6903_1_99 (ec81416_6903_1_808 i) (ec81416_6903_1_890 i) (ec81416_6903_1_1169 r t v i)

private theorem ec81416_6903_1_1171 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307674973595276072245488611570483200) ec81416_6903_1_473 (ec81416_6903_1_1097 r t v i) ec81416_6903_1_43 (ec81416_6903_1_857 i) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1098 r t v i ec81416_6903_1_43 ec81416_6903_1_356 (ec81416_6903_1_857 i) (ec81416_6903_1_1170 r t v i)

private theorem ec81416_6903_1_1172 :
    ∀ (r t v : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8307674973595276072245488611570483200) ec81416_6903_1_473 (ec81416_6903_1_1097 r t v i)) ec81416_6903_1_356 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_6903_1_473 ec81416_6903_1_43) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1099 r t v i ec81416_6903_1_43 ec81416_6903_1_356 (ec81416_6903_1_857 i) (ec81416_6903_1_1170 r t v i)

private theorem ec81416_6903_1_1173 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307674973595276072245488611570483200) ec81416_6903_1_473 (ec81416_6903_1_1097 r t v i) ec81416_6903_1_25 ec81416_6903_1_252 :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1098 r t v i ec81416_6903_1_25 (ec81416_6903_1_821 i) ec81416_6903_1_252 (ec81416_6903_1_1171 r t v i)

private theorem ec81416_6903_1_1174 :
    ∀ (r t v : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8307674973595276072245488611570483200) ec81416_6903_1_473 (ec81416_6903_1_1097 r t v i)) (ec81416_6903_1_821 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_6903_1_473 ec81416_6903_1_25) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1099 r t v i ec81416_6903_1_25 (ec81416_6903_1_821 i) ec81416_6903_1_252 (ec81416_6903_1_1171 r t v i)

private theorem ec81416_6903_1_1175 :
    ∀ (r t v : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8307674973595276072245488611570483200) ec81416_6903_1_473 (ec81416_6903_1_1097 r t v i)) ec81416_6903_1_70 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_6903_1_473 (nat_lit 1)) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1099 r t v i (nat_lit 1) ec81416_6903_1_70 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8307674973595276072245488611570483200)) (ec81416_6903_1_1173 r t v i)

private theorem ec81416_6903_1_1176 :
    ∀ (r t v : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_1101 r t v i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec81416_6903_1_70) (Nat.mul (nat_lit 1048576) ec81416_6903_1_493) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1114 r t v i (nat_lit 1048576) (ec81416_6903_1_1175 r t v i)

private theorem ec81416_6903_1_1177 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_6903_1_804 i) :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 180142550554771456) ec81416_6903_1_42 (ec81416_6903_1_838 i) (Nat.add ec81416_6903_1_358 ec81416_6903_1_276) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_6903_1_804 i) (nat_lit 0) (ec81416_6903_1_79 ec81416_6903_1_10) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec81416_6903_1_864 i)) (ec81416_6903_1_867 i ec81416_6903_1_10 (ec81416_6903_1_804 i) ec81416_6903_1_258 (ec81416_6903_1_859 i)) (nat_lit 4) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_6903_1_864 i) ec81416_6903_1_358 ec81416_6903_1_276 Bool.true Bool.true (ec81416_6903_1_874 i ec81416_6903_1_120 (ec81416_6903_1_817 i) ec81416_6903_1_207 ec81416_6903_1_266 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_6903_1_864 i) ec81416_6903_1_70 ec81416_6903_1_114 (nat_lit 45035637638692859) (ec81416_6903_1_867 i (nat_lit 1) ec81416_6903_1_70 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 180142550554771456)) (ec81416_6903_1_998 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec81416_6903_1_864 i) (ec81416_6903_1_804 i) ec81416_6903_1_196 (nat_lit 5) (ec81416_6903_1_868 i ec81416_6903_1_10 (ec81416_6903_1_804 i) ec81416_6903_1_258 (ec81416_6903_1_859 i))) (ec81416_6903_1_192 (ec81416_6903_1_877 i) (Nat.add ec81416_6903_1_384 ec81416_6903_1_436) ec81416_6903_1_120 (ec81416_6903_1_817 i) (Nat.mul (nat_lit 45035637638692859) ec81416_6903_1_193) (Nat.mul (nat_lit 5) ec81416_6903_1_283) (ec81416_6903_1_902 i ec81416_6903_1_70 ec81416_6903_1_193 (nat_lit 45035637638692859) (ec81416_6903_1_1038 i)) (ec81416_6903_1_897 i (ec81416_6903_1_804 i) ec81416_6903_1_283 (nat_lit 5) (ec81416_6903_1_884 i ec81416_6903_1_56 (ec81416_6903_1_804 i) (ec81416_6903_1_820 i) (ec81416_6903_1_892 i))) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_6903_1_891 i) ec81416_6903_1_384 ec81416_6903_1_436 Bool.true Bool.true (ec81416_6903_1_903 i ec81416_6903_1_133 (ec81416_6903_1_802 i) ec81416_6903_1_241 ec81416_6903_1_284 (ec81416_6903_1_897 i ec81416_6903_1_70 ec81416_6903_1_165 (nat_lit 45035637638692864) (ec81416_6903_1_884 i (nat_lit 1) ec81416_6903_1_70 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 180142550554771496)) (ec81416_6903_1_1025 i))) (ec81416_6903_1_902 i (ec81416_6903_1_770 i) ec81416_6903_1_230 (nat_lit 5) (ec81416_6903_1_882 i ec81416_6903_1_14 (ec81416_6903_1_770 i) ec81416_6903_1_262 (ec81416_6903_1_1008 i))) (ec81416_6903_1_192 (ec81416_6903_1_876 i) (Nat.add ec81416_6903_1_393 ec81416_6903_1_396) ec81416_6903_1_133 (ec81416_6903_1_802 i) (Nat.mul (nat_lit 45035637638692864) ec81416_6903_1_193) (Nat.mul (nat_lit 5) ec81416_6903_1_254) (ec81416_6903_1_900 i ec81416_6903_1_70 ec81416_6903_1_193 (nat_lit 45035637638692864) (ec81416_6903_1_887 i (nat_lit 1) ec81416_6903_1_70 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 180142550554771496)) (ec81416_6903_1_1024 i))) (ec81416_6903_1_893 i (ec81416_6903_1_770 i) ec81416_6903_1_254 (nat_lit 5) (ec81416_6903_1_885 i ec81416_6903_1_14 (ec81416_6903_1_770 i) ec81416_6903_1_262 (ec81416_6903_1_1009 i))) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_6903_1_886 i) ec81416_6903_1_393 ec81416_6903_1_396 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_6903_1_886 i) ec81416_6903_1_133 (ec81416_6903_1_825 i) ec81416_6903_1_241 ec81416_6903_1_329 (ec81416_6903_1_893 i ec81416_6903_1_70 ec81416_6903_1_165 (nat_lit 45035637638692864) (ec81416_6903_1_885 i (nat_lit 1) ec81416_6903_1_70 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 180142550554771496)) (ec81416_6903_1_1024 i))) (ec81416_6903_1_900 i (ec81416_6903_1_805 i) ec81416_6903_1_289 (nat_lit 5) (ec81416_6903_1_887 i ec81416_6903_1_56 (ec81416_6903_1_805 i) (ec81416_6903_1_820 i) (ec81416_6903_1_888 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 180142550577053716) ec81416_6903_1_97 (ec81416_6903_1_925 i) (Nat.add ec81416_6903_1_404 ec81416_6903_1_452) ec81416_6903_1_133 (ec81416_6903_1_825 i) (Nat.mul (nat_lit 45035637638692864) ec81416_6903_1_198) (Nat.mul (nat_lit 5) ec81416_6903_1_220) (ec81416_6903_1_960 i (nat_lit 45035637638692864) (ec81416_6903_1_1052 i)) (ec81416_6903_1_936 i (ec81416_6903_1_805 i) ec81416_6903_1_220 (nat_lit 5) (ec81416_6903_1_931 i ec81416_6903_1_8 (ec81416_6903_1_805 i) ec81416_6903_1_245 (ec81416_6903_1_1022 i))) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_6903_1_935 i) ec81416_6903_1_404 ec81416_6903_1_452 Bool.true Bool.true (ec81416_6903_1_944 i ec81416_6903_1_391 Bool.true (nat_lit 65535) (ec81416_6903_1_938 i ec81416_6903_1_128 (ec81416_6903_1_839 i) ec81416_6903_1_218 ec81416_6903_1_316 (ec81416_6903_1_936 i ec81416_6903_1_70 ec81416_6903_1_170 (nat_lit 687189295104) (ec81416_6903_1_931 i (nat_lit 1) ec81416_6903_1_70 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 180142550577053716)) (ec81416_6903_1_1042 i))) (ec81416_6903_1_945 i (ec81416_6903_1_814 i) ec81416_6903_1_291 (nat_lit 5) (ec81416_6903_1_929 i ec81416_6903_1_46 (ec81416_6903_1_814 i) (ec81416_6903_1_836 i) (ec81416_6903_1_932 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 2748757180456) ec81416_6903_1_101 (ec81416_6903_1_926 i) (Nat.add ec81416_6903_1_394 ec81416_6903_1_399) ec81416_6903_1_128 (ec81416_6903_1_839 i) (Nat.mul (nat_lit 687189295104) ec81416_6903_1_200) (Nat.mul (nat_lit 5) ec81416_6903_1_260) (ec81416_6903_1_953 i ec81416_6903_1_70 ec81416_6903_1_200 (nat_lit 687189295104) (ec81416_6903_1_939 i (nat_lit 1) ec81416_6903_1_70 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2748757180456)) (ec81416_6903_1_1045 i))) (ec81416_6903_1_958 i (ec81416_6903_1_814 i) ec81416_6903_1_260 (nat_lit 5) (ec81416_6903_1_943 i ec81416_6903_1_1 (ec81416_6903_1_814 i) ec81416_6903_1_219 (ec81416_6903_1_1026 i))) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_6903_1_942 i) ec81416_6903_1_394 ec81416_6903_1_399 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_6903_1_942 i) ec81416_6903_1_128 (ec81416_6903_1_832 i) ec81416_6903_1_223 ec81416_6903_1_327 (ec81416_6903_1_958 i ec81416_6903_1_70 ec81416_6903_1_168 (nat_lit 687189295104) (ec81416_6903_1_943 i (nat_lit 1) ec81416_6903_1_70 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2748757180456)) (ec81416_6903_1_1045 i))) (ec81416_6903_1_953 i (ec81416_6903_1_809 i) ec81416_6903_1_293 (nat_lit 5) (ec81416_6903_1_939 i ec81416_6903_1_53 (ec81416_6903_1_809 i) (ec81416_6903_1_853 i) (ec81416_6903_1_937 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 5497558925352) ec81416_6903_1_115 (ec81416_6903_1_928 i) (Nat.add ec81416_6903_1_398 ec81416_6903_1_454) ec81416_6903_1_128 (ec81416_6903_1_832 i) (Nat.mul (nat_lit 687189295104) ec81416_6903_1_203) (Nat.mul (nat_lit 5) ec81416_6903_1_297) (ec81416_6903_1_973 i (nat_lit 687189295104) (ec81416_6903_1_1058 i)) (ec81416_6903_1_959 i (ec81416_6903_1_809 i) ec81416_6903_1_297 (nat_lit 5) (ec81416_6903_1_954 i ec81416_6903_1_49 (ec81416_6903_1_809 i) (ec81416_6903_1_866 i) (ec81416_6903_1_950 i))) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_6903_1_946 i) ec81416_6903_1_398 ec81416_6903_1_454 Bool.true Bool.true (ec81416_6903_1_962 i ec81416_6903_1_378 Bool.true (nat_lit 65535) (ec81416_6903_1_965 i ec81416_6903_1_121 (ec81416_6903_1_848 i) ec81416_6903_1_221 ec81416_6903_1_305 (ec81416_6903_1_959 i ec81416_6903_1_70 ec81416_6903_1_187 (nat_lit 20971513) (ec81416_6903_1_954 i (nat_lit 1) ec81416_6903_1_70 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5497558925352)) (ec81416_6903_1_1048 i))) (ec81416_6903_1_961 i (ec81416_6903_1_829 i) ec81416_6903_1_228 (nat_lit 10) (ec81416_6903_1_952 i ec81416_6903_1_37 (ec81416_6903_1_829 i) ec81416_6903_1_240 (ec81416_6903_1_1027 i))) (ec81416_6903_1_1135 r t v i genericMarker))) (ec81416_6903_1_962 i ec81416_6903_1_438 Bool.true (nat_lit 9) (ec81416_6903_1_965 i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec81416_6903_1_829 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_6903_1_809 i) ec81416_6903_1_119) ec81416_6903_1_304 ec81416_6903_1_381 (ec81416_6903_1_959 i (ec81416_6903_1_829 i) ec81416_6903_1_236 (nat_lit 65536) (ec81416_6903_1_954 i ec81416_6903_1_37 (ec81416_6903_1_829 i) ec81416_6903_1_240 (ec81416_6903_1_1027 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec81416_6903_1_946 i) (ec81416_6903_1_809 i) ec81416_6903_1_119 ec81416_6903_1_303 ec81416_6903_1_269 (ec81416_6903_1_952 i ec81416_6903_1_49 (ec81416_6903_1_809 i) (ec81416_6903_1_866 i) (ec81416_6903_1_950 i)) (ec81416_6903_1_973 i (nat_lit 1048576) (ec81416_6903_1_1058 i))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec81416_6903_1_809 i)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_6903_1_809 i) (ec81416_6903_1_1118 r t v i genericMarker)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_6903_1_942 i) ec81416_6903_1_377 Bool.false (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_6903_1_942 i) (ec81416_6903_1_809 i) (ec81416_6903_1_814 i) ec81416_6903_1_302 ec81416_6903_1_265 (ec81416_6903_1_943 i ec81416_6903_1_53 (ec81416_6903_1_809 i) (ec81416_6903_1_853 i) (ec81416_6903_1_937 i)) (ec81416_6903_1_939 i ec81416_6903_1_1 (ec81416_6903_1_814 i) ec81416_6903_1_219 (ec81416_6903_1_1026 i)) (ec81416_6903_1_861 i))))))) (ec81416_6903_1_944 i ec81416_6903_1_440 Bool.true (nat_lit 4) (ec81416_6903_1_938 i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec81416_6903_1_814 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_6903_1_805 i) ec81416_6903_1_119) ec81416_6903_1_320 ec81416_6903_1_367 (ec81416_6903_1_936 i (ec81416_6903_1_814 i) ec81416_6903_1_301 (nat_lit 65536) (ec81416_6903_1_931 i ec81416_6903_1_46 (ec81416_6903_1_814 i) (ec81416_6903_1_836 i) (ec81416_6903_1_932 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec81416_6903_1_935 i) (ec81416_6903_1_805 i) ec81416_6903_1_119 ec81416_6903_1_227 ec81416_6903_1_244 (ec81416_6903_1_929 i ec81416_6903_1_8 (ec81416_6903_1_805 i) ec81416_6903_1_245 (ec81416_6903_1_1022 i)) (ec81416_6903_1_960 i (nat_lit 1048576) (ec81416_6903_1_1052 i))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec81416_6903_1_805 i)).2.1 (ec81416_6903_1_858 i))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_6903_1_886 i) ec81416_6903_1_382 Bool.false (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_6903_1_886 i) (ec81416_6903_1_805 i) (ec81416_6903_1_770 i) ec81416_6903_1_283 ec81416_6903_1_230 (ec81416_6903_1_885 i ec81416_6903_1_56 (ec81416_6903_1_805 i) (ec81416_6903_1_820 i) (ec81416_6903_1_888 i)) (ec81416_6903_1_887 i ec81416_6903_1_14 (ec81416_6903_1_770 i) ec81416_6903_1_262 (ec81416_6903_1_1009 i)) (ec81416_6903_1_791 i)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_6903_1_891 i) ec81416_6903_1_425 Bool.true (nat_lit 4) (ec81416_6903_1_903 i (ec81416_6903_1_770 i) (ec81416_6903_1_815 i) ec81416_6903_1_254 ec81416_6903_1_368 (ec81416_6903_1_884 i ec81416_6903_1_14 (ec81416_6903_1_770 i) ec81416_6903_1_262 (ec81416_6903_1_1008 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec81416_6903_1_891 i) (ec81416_6903_1_804 i) ec81416_6903_1_70 ec81416_6903_1_289 ec81416_6903_1_193 (ec81416_6903_1_882 i ec81416_6903_1_56 (ec81416_6903_1_804 i) (ec81416_6903_1_820 i) (ec81416_6903_1_892 i)) (ec81416_6903_1_1038 i)) (ec81416_6903_1_800 i)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_6903_1_864 i) ec81416_6903_1_208 Bool.true (nat_lit 45035637638692858) (ec81416_6903_1_874 i OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_6903_1_70 (nat_lit 0) ec81416_6903_1_104 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_6903_1_864 i)) (ec81416_6903_1_868 i (nat_lit 1) ec81416_6903_1_70 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 180142550554771456)) (ec81416_6903_1_998 i)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))

private theorem ec81416_6903_1_1178 :
    ∀ (r t v : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) v → ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) v (ec81416_6903_1_804 i)) :=
  fun (r t v : Real) (hv : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) v) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ (ec81416_6903_1_831 v i).1 hv (ec81416_6903_1_1177 r t v i genericMarker)

private theorem ec81416_6903_1_1179 :
    ∀ (r t v : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) v → ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) v (ec81416_6903_1_804 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false v) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6903_1_804 i))) :=
  fun (r t v : Real) (hv : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) v) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ (ec81416_6903_1_852 v i).2.2.2.2.2.2.1 (ec81416_6903_1_1178 r t v hv i genericMarker)

private theorem ec81416_6903_1_1180 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec81416_6903_1_770 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec81416_6903_1_804 i)) :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.false Bool.false Bool.false (nat_lit 0) (nat_lit 1) (ec81416_6903_1_770 i) (ec81416_6903_1_804 i) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_6903_1_805 i) (ec81416_6903_1_770 i) ((ec81416_6903_1_813 i).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_6903_1_772 i) (ec81416_6903_1_779 i) (ec81416_6903_1_1011 r t v i genericMarker) (ec81416_6903_1_797 i))) (ec81416_6903_1_880 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 16) ec81416_6903_1_110 (ec81416_6903_1_894 i) (Nat.add ec81416_6903_1_429 ec81416_6903_1_361) (ec81416_6903_1_770 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec81416_6903_1_804 i)) (ec81416_6903_1_123 ec81416_6903_1_12) (Nat.mul (nat_lit 2) ec81416_6903_1_300) (ec81416_6903_1_917 i ec81416_6903_1_12 (ec81416_6903_1_770 i) ec81416_6903_1_253 (ec81416_6903_1_1016 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_6903_1_923 i) (ec81416_6903_1_804 i) ec81416_6903_1_300 (nat_lit 2) (ec81416_6903_1_920 i ec81416_6903_1_50 (ec81416_6903_1_804 i) (ec81416_6903_1_818 i) (ec81416_6903_1_918 i))) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_6903_1_923 i) ec81416_6903_1_429 ec81416_6903_1_361 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_6903_1_923 i) (ec81416_6903_1_770 i) (ec81416_6903_1_815 i) ec81416_6903_1_249 ec81416_6903_1_364 (ec81416_6903_1_920 i ec81416_6903_1_12 (ec81416_6903_1_770 i) ec81416_6903_1_253 (ec81416_6903_1_1016 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec81416_6903_1_923 i) (ec81416_6903_1_804 i) ec81416_6903_1_70 ec81416_6903_1_308 ec81416_6903_1_205 (ec81416_6903_1_1015 i) (ec81416_6903_1_917 i (nat_lit 1) ec81416_6903_1_70 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec81416_6903_1_1033 i))) (ec81416_6903_1_800 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_6903_1_923 i) ec81416_6903_1_70 (ec81416_6903_1_804 i) ec81416_6903_1_158 ec81416_6903_1_308 (ec81416_6903_1_920 i (nat_lit 1) ec81416_6903_1_70 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec81416_6903_1_1033 i)) (ec81416_6903_1_1015 i) ((ec81416_6903_1_807 i).2 (ec81416_6903_1_1177 r t v i genericMarker)))))

private theorem ec81416_6903_1_1181 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → @LT.lt Real Real.instLT ec81416_6903_1_131 (ec81416_6903_1_821 i) :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec81416_6903_1_821 i) ec81416_6903_1_131 (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec81416_6903_1_821 i) ec81416_6903_1_131) (ec81416_6903_1_834 i) ec81416_6903_1_411 (ec81416_6903_1_51 (nat_lit 64) (ec81416_6903_1_821 i) ec81416_6903_1_70 (ec81416_6903_1_1125 r t v i genericMarker)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 419443320) ec81416_6903_1_201 (ec81416_6903_1_875 i) (Nat.add ec81416_6903_1_512 ec81416_6903_1_508) ec81416_6903_1_411 (ec81416_6903_1_834 i) (Nat.add ec81416_6903_1_294 ec81416_6903_1_338) (ec81416_6903_1_214 ec81416_6903_1_94) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec81416_6903_1_899 i) ec81416_6903_1_126 ec81416_6903_1_371 ec81416_6903_1_294 ec81416_6903_1_338 (ec81416_6903_1_904 i ec81416_6903_1_6 ec81416_6903_1_126 ec81416_6903_1_231 (ec81416_6903_1_1021 i)) (ec81416_6903_1_913 i ec81416_6903_1_356 ec81416_6903_1_331 (nat_lit 64) (ec81416_6903_1_904 i ec81416_6903_1_47 ec81416_6903_1_356 ec81416_6903_1_374 (ec81416_6903_1_1007 i)))) (ec81416_6903_1_896 i ec81416_6903_1_94 (ec81416_6903_1_834 i) ec81416_6903_1_506 (ec81416_6903_1_901 i)) (nat_lit 49) ((by decide +kernel)) (ec81416_6903_1_905 i ec81416_6903_1_512 ec81416_6903_1_508 Bool.true Bool.true (ec81416_6903_1_905 i ec81416_6903_1_343 ec81416_6903_1_421 Bool.false Bool.true (ec81416_6903_1_907 i ec81416_6903_1_324 Bool.false (nat_lit 49) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec81416_6903_1_899 i) ec81416_6903_1_126 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_6903_1_292 (nat_lit 0) (ec81416_6903_1_896 i ec81416_6903_1_6 ec81416_6903_1_126 ec81416_6903_1_231 (ec81416_6903_1_1021 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec81416_6903_1_899 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec81416_6903_1_126 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))) (ec81416_6903_1_907 i ec81416_6903_1_410 Bool.true (nat_lit 319) (ec81416_6903_1_912 i ec81416_6903_1_360 ec81416_6903_1_122 ec81416_6903_1_334 ec81416_6903_1_288 (ec81416_6903_1_914 i ec81416_6903_1_356 ec81416_6903_1_317 (nat_lit 10) (ec81416_6903_1_896 i ec81416_6903_1_47 ec81416_6903_1_356 ec81416_6903_1_374 (ec81416_6903_1_1007 i))) (ec81416_6903_1_913 i ec81416_6903_1_70 ec81416_6903_1_225 (nat_lit 7) (ec81416_6903_1_1046 i)) ec81416_6903_1_761))) (ec81416_6903_1_905 i ec81416_6903_1_432 ec81416_6903_1_332 Bool.true Bool.true (ec81416_6903_1_907 i ec81416_6903_1_416 Bool.true (nat_lit 9) (ec81416_6903_1_912 i ec81416_6903_1_130 (ec81416_6903_1_854 i) ec81416_6903_1_279 ec81416_6903_1_349 (ec81416_6903_1_914 i ec81416_6903_1_70 ec81416_6903_1_259 (nat_lit 10485753) (ec81416_6903_1_896 i (nat_lit 1) ec81416_6903_1_70 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 419443320)) (ec81416_6903_1_1035 i))) (ec81416_6903_1_913 i (ec81416_6903_1_834 i) ec81416_6903_1_342 (nat_lit 5) (ec81416_6903_1_904 i ec81416_6903_1_94 (ec81416_6903_1_834 i) ec81416_6903_1_506 (ec81416_6903_1_901 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 838861720) ec81416_6903_1_154 (ec81416_6903_1_977 i) (Nat.add ec81416_6903_1_431 ec81416_6903_1_595) ec81416_6903_1_130 (ec81416_6903_1_854 i) (Nat.mul (nat_lit 10485753) ec81416_6903_1_242) (Nat.mul (nat_lit 5) ec81416_6903_1_281) (ec81416_6903_1_1002 i (nat_lit 10485753) (ec81416_6903_1_1116 i)) (ec81416_6903_1_1001 i (ec81416_6903_1_834 i) ec81416_6903_1_281 (nat_lit 5) (ec81416_6903_1_992 i ec81416_6903_1_13 (ec81416_6903_1_834 i) ec81416_6903_1_256 (ec81416_6903_1_1062 i))) (nat_lit 19) ((by decide +kernel)) (ec81416_6903_1_995 i ec81416_6903_1_431 ec81416_6903_1_595 Bool.true Bool.true (ec81416_6903_1_999 i ec81416_6903_1_418 Bool.true (nat_lit 9) (ec81416_6903_1_996 i ec81416_6903_1_121 (ec81416_6903_1_849 i) ec81416_6903_1_280 ec81416_6903_1_347 (ec81416_6903_1_1001 i ec81416_6903_1_70 ec81416_6903_1_226 (nat_lit 20971513) (ec81416_6903_1_992 i (nat_lit 1) ec81416_6903_1_70 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 838861720)) (ec81416_6903_1_1094 i))) (ec81416_6903_1_997 i (ec81416_6903_1_830 i) ec81416_6903_1_333 (nat_lit 10) (ec81416_6903_1_994 i ec81416_6903_1_96 (ec81416_6903_1_830 i) (ec81416_6903_1_911 i) (ec81416_6903_1_990 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 83886132) ec81416_6903_1_116 (ec81416_6903_1_941 i) (Nat.add ec81416_6903_1_380 ec81416_6903_1_397) ec81416_6903_1_121 (ec81416_6903_1_849 i) (Nat.mul (nat_lit 20971513) ec81416_6903_1_171) (Nat.mul (nat_lit 10) ec81416_6903_1_311) (ec81416_6903_1_974 i ec81416_6903_1_70 ec81416_6903_1_171 (nat_lit 20971513) (ec81416_6903_1_970 i (nat_lit 1) ec81416_6903_1_70 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83886132)) (ec81416_6903_1_1051 i))) (ec81416_6903_1_976 i (ec81416_6903_1_830 i) ec81416_6903_1_311 (nat_lit 10) (ec81416_6903_1_969 i ec81416_6903_1_67 (ec81416_6903_1_830 i) (ec81416_6903_1_863 i) (ec81416_6903_1_967 i))) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_6903_1_966 i) ec81416_6903_1_380 ec81416_6903_1_397 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec81416_6903_1_966 i) ec81416_6903_1_121 (ec81416_6903_1_848 i) ec81416_6903_1_232 ec81416_6903_1_307 (ec81416_6903_1_976 i ec81416_6903_1_70 ec81416_6903_1_180 (nat_lit 20971513) (ec81416_6903_1_969 i (nat_lit 1) ec81416_6903_1_70 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83886132)) (ec81416_6903_1_1051 i))) (ec81416_6903_1_974 i (ec81416_6903_1_829 i) ec81416_6903_1_243 (nat_lit 10) (ec81416_6903_1_970 i ec81416_6903_1_23 (ec81416_6903_1_829 i) ec81416_6903_1_271 (ec81416_6903_1_1031 i))) (ec81416_6903_1_1135 r t v i genericMarker)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_6903_1_966 i) ec81416_6903_1_383 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_6903_1_966 i) (ec81416_6903_1_829 i) (ec81416_6903_1_830 i) ec81416_6903_1_247 ec81416_6903_1_285 (ec81416_6903_1_969 i ec81416_6903_1_23 (ec81416_6903_1_829 i) ec81416_6903_1_271 (ec81416_6903_1_1031 i)) (ec81416_6903_1_970 i ec81416_6903_1_67 (ec81416_6903_1_830 i) (ec81416_6903_1_863 i) (ec81416_6903_1_967 i)) (ec81416_6903_1_1055 i))))))) (ec81416_6903_1_995 i ec81416_6903_1_420 ec81416_6903_1_494 Bool.true Bool.false (ec81416_6903_1_999 i ec81416_6903_1_406 Bool.true (nat_lit 9) (ec81416_6903_1_996 i ec81416_6903_1_169 ec81416_6903_1_69 ec81416_6903_1_314 ec81416_6903_1_339 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec81416_6903_1_993 i) ec81416_6903_1_122 ec81416_6903_1_314 (ec81416_6903_1_1002 i (nat_lit 7) (ec81416_6903_1_1116 i))) (ec81416_6903_1_997 i ec81416_6903_1_40 ec81416_6903_1_322 (nat_lit 10) (ec81416_6903_1_994 i ec81416_6903_1_64 ec81416_6903_1_40 (ec81416_6903_1_869 i) (ec81416_6903_1_1041 i))) ec81416_6903_1_768)) (ec81416_6903_1_999 i ec81416_6903_1_472 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec81416_6903_1_993 i) (ec81416_6903_1_846 i) (ec81416_6903_1_834 i) ec81416_6903_1_419 ec81416_6903_1_298 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec81416_6903_1_993 i) (ec81416_6903_1_830 i) ec81416_6903_1_40 ec81416_6903_1_341 ec81416_6903_1_318 (ec81416_6903_1_992 i ec81416_6903_1_96 (ec81416_6903_1_830 i) (ec81416_6903_1_911 i) (ec81416_6903_1_990 i)) (ec81416_6903_1_992 i ec81416_6903_1_64 ec81416_6903_1_40 (ec81416_6903_1_869 i) (ec81416_6903_1_1041 i))) (ec81416_6903_1_994 i ec81416_6903_1_13 (ec81416_6903_1_834 i) ec81416_6903_1_256 (ec81416_6903_1_1062 i)) (ec81416_6903_1_1121 r t v i genericMarker)))))))) (ec81416_6903_1_907 i ec81416_6903_1_313 Bool.true (nat_lit 104855289) (ec81416_6903_1_912 i OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_6903_1_70 (nat_lit 0) ec81416_6903_1_225 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_6903_1_899 i)) (ec81416_6903_1_1046 i) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))))

private theorem ec81416_6903_1_1182 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) (Nat.mul (Nat.succ (nat_lit 1638399)) ec81416_6903_1_705) Bool.false :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_1083 r t v i ec81416_6903_1_705 Bool.false (nat_lit 1638399) (ec81416_6903_1_1082 r t v i (ec81416_6903_1_842 i) (ec81416_6903_1_829 i) ec81416_6903_1_650 ec81416_6903_1_535 (ec81416_6903_1_1090 r t v i (ec81416_6903_1_823 i) ec81416_6903_1_40 ec81416_6903_1_553 ec81416_6903_1_562 (ec81416_6903_1_1078 r t v i ec81416_6903_1_379 (ec81416_6903_1_823 i) (ec81416_6903_1_1050 r t v i) (ec81416_6903_1_1134 r t v i)) (ec81416_6903_1_1133 r t v i)) (ec81416_6903_1_1080 r t v i ec81416_6903_1_336 (ec81416_6903_1_829 i) (ec81416_6903_1_1023 r t v i) (ec81416_6903_1_1143 r t v i)) (ec81416_6903_1_1072 r t v i genericMarker))

private theorem ec81416_6903_1_1183 :
    ∀ (r t v : Real) (i : Nat), @Eq Real (ec81416_6903_1_834 i) (ec81416_6903_1_846 i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) (Nat.add ec81416_6903_1_689 ec81416_6903_1_569) Bool.false :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1104 r t v i (ec81416_6903_1_846 i) (ec81416_6903_1_834 i) ec81416_6903_1_689 ec81416_6903_1_569 (ec81416_6903_1_1105 r t v i (ec81416_6903_1_830 i) ec81416_6903_1_40 ec81416_6903_1_597 ec81416_6903_1_591 (ec81416_6903_1_1100 r t v i ec81416_6903_1_434 (ec81416_6903_1_830 i) (ec81416_6903_1_1071 r t v i) (ec81416_6903_1_1129 r t v i)) (ec81416_6903_1_1139 r t v i)) (ec81416_6903_1_1099 r t v i ec81416_6903_1_375 (ec81416_6903_1_834 i) (ec81416_6903_1_1049 r t v i) (ec81416_6903_1_1146 r t v i))

private theorem ec81416_6903_1_1184 :
    ∀ (r t v : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_1075 r t v i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_6903_1_847 t i) ec81416_6903_1_365) (Nat.add ec81416_6903_1_510 ec81416_6903_1_504) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1085 r t v i (ec81416_6903_1_847 t i) ec81416_6903_1_365 ec81416_6903_1_510 ec81416_6903_1_504 (ec81416_6903_1_1080 r t v i ec81416_6903_1_234 (ec81416_6903_1_847 t i) (ec81416_6903_1_1005 i) (ec81416_6903_1_1150 r t v i)) (ec81416_6903_1_1157 r t v i)

private theorem ec81416_6903_1_1185 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) ec81416_6903_1_713 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) (Nat.add ec81416_6903_1_708 ec81416_6903_1_713) (Bool.or Bool.false Bool.false) :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_1086 r t v i ec81416_6903_1_708 ec81416_6903_1_713 Bool.false Bool.false (ec81416_6903_1_1182 r t v i genericMarker)

private theorem ec81416_6903_1_1186 :
    ∀ (r t v : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_1101 r t v i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_6903_1_816 i) ec81416_6903_1_365) (Nat.add ec81416_6903_1_592 ec81416_6903_1_517) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1106 r t v i (ec81416_6903_1_816 i) ec81416_6903_1_365 ec81416_6903_1_592 ec81416_6903_1_517 (ec81416_6903_1_1099 r t v i ec81416_6903_1_427 (ec81416_6903_1_816 i) (ec81416_6903_1_1067 r t v i) (ec81416_6903_1_1132 r t v i)) (ec81416_6903_1_1103 r t v i ec81416_6903_1_356 ec81416_6903_1_509 (nat_lit 1) (ec81416_6903_1_1172 r t v i))

private theorem ec81416_6903_1_1187 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_948 i) (Nat.add ec81416_6903_1_389 ec81416_6903_1_441) (Bool.or Bool.true Bool.true) :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_6903_1_948 i) ec81416_6903_1_389 ec81416_6903_1_441 Bool.true Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_6903_1_948 i) ec81416_6903_1_366 Bool.true (nat_lit 65535) (ec81416_6903_1_963 i ec81416_6903_1_131 (ec81416_6903_1_828 i) ec81416_6903_1_248 ec81416_6903_1_250 (ec81416_6903_1_964 i ec81416_6903_1_70 ec81416_6903_1_199 (nat_lit 18446744073709551616) (ec81416_6903_1_947 i (nat_lit 1) ec81416_6903_1_70 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516699086852)) (ec81416_6903_1_1047 i))) (ec81416_6903_1_955 i ec81416_6903_1_2 (ec81416_6903_1_828 i) ec81416_6903_1_217 (ec81416_6903_1_1028 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec81416_6903_1_131 (ec81416_6903_1_821 i) (ec81416_6903_1_828 i) (ec81416_6903_1_1181 r t v i genericMarker) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec81416_6903_1_828 i) (ec81416_6903_1_821 i) (ec81416_6903_1_878 i))))) (ec81416_6903_1_963 i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec81416_6903_1_828 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_6903_1_811 i) ec81416_6903_1_119) ec81416_6903_1_309 ec81416_6903_1_376 (ec81416_6903_1_964 i (ec81416_6903_1_828 i) ec81416_6903_1_257 (nat_lit 65536) (ec81416_6903_1_947 i ec81416_6903_1_2 (ec81416_6903_1_828 i) ec81416_6903_1_217 (ec81416_6903_1_1028 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec81416_6903_1_948 i) (ec81416_6903_1_811 i) ec81416_6903_1_119 ec81416_6903_1_287 ec81416_6903_1_239 (ec81416_6903_1_955 i ec81416_6903_1_66 (ec81416_6903_1_811 i) (ec81416_6903_1_865 i) (ec81416_6903_1_951 i)) (ec81416_6903_1_975 i (nat_lit 1048576) (ec81416_6903_1_1060 i))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec81416_6903_1_811 i)).2.1 ((ec81416_6903_1_824 i).1 (ec81416_6903_1_799 i))))

private theorem ec81416_6903_1_1188 :
    ∀ (r t v : Real) (i : Nat), @LT.lt Real Real.instLT (ec81416_6903_1_840 v i) (ec81416_6903_1_844 r t i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) (Nat.add ec81416_6903_1_576 ec81416_6903_1_540) Bool.true :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1110 r t v i (ec81416_6903_1_840 v i) (ec81416_6903_1_844 r t i) ec81416_6903_1_576 ec81416_6903_1_540 (ec81416_6903_1_1100 r t v i ec81416_6903_1_390 (ec81416_6903_1_840 v i) (ec81416_6903_1_1053 r t v i) (ec81416_6903_1_1144 r t v i)) (ec81416_6903_1_1099 r t v i ec81416_6903_1_277 (ec81416_6903_1_844 r t i) (ec81416_6903_1_1010 t v i) (ec81416_6903_1_1166 r t v i))

private theorem ec81416_6903_1_1189 :
    ∀ (r t v : Real) (i : Nat), @Eq Real (ec81416_6903_1_840 v i) (ec81416_6903_1_845 v i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) (Nat.add ec81416_6903_1_686 ec81416_6903_1_575) Bool.false :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1104 r t v i (ec81416_6903_1_845 v i) (ec81416_6903_1_840 v i) ec81416_6903_1_686 ec81416_6903_1_575 (ec81416_6903_1_1105 r t v i (ec81416_6903_1_28 v) (ec81416_6903_1_816 i) ec81416_6903_1_584 ec81416_6903_1_593 (ec81416_6903_1_1100 r t v i ec81416_6903_1_409 (ec81416_6903_1_28 v) (ec81416_6903_1_1065 r t v i) (ec81416_6903_1_1138 r t v i)) (ec81416_6903_1_1100 r t v i ec81416_6903_1_427 (ec81416_6903_1_816 i) (ec81416_6903_1_1067 r t v i) (ec81416_6903_1_1132 r t v i))) (ec81416_6903_1_1099 r t v i ec81416_6903_1_390 (ec81416_6903_1_840 v i) (ec81416_6903_1_1053 r t v i) (ec81416_6903_1_1144 r t v i))

private theorem ec81416_6903_1_1190 :
    ∀ (r t v : Real) (i : Nat), @Eq Real (ec81416_6903_1_841 i) (ec81416_6903_1_808 i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) (Nat.add ec81416_6903_1_492 ec81416_6903_1_501) Bool.false :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1081 r t v i (ec81416_6903_1_841 i) (ec81416_6903_1_808 i) ec81416_6903_1_492 ec81416_6903_1_501 (ec81416_6903_1_1091 r t v i (ec81416_6903_1_821 i) ec81416_6903_1_478 (nat_lit 2) (ec81416_6903_1_1078 r t v i ec81416_6903_1_62 (ec81416_6903_1_821 i) (ec81416_6903_1_860 i) (ec81416_6903_1_1155 r t v i))) (ec81416_6903_1_1080 r t v i ec81416_6903_1_179 (ec81416_6903_1_808 i) (ec81416_6903_1_968 i) (ec81416_6903_1_1151 r t v i))

private theorem ec81416_6903_1_1191 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → @LT.lt Real Real.instLT ec81416_6903_1_125 (ec81416_6903_1_811 i) :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4835703278458516699086852) ec81416_6903_1_90 (ec81416_6903_1_927 i) (Nat.add ec81416_6903_1_389 ec81416_6903_1_441) ec81416_6903_1_125 (ec81416_6903_1_811 i) (Nat.mul (nat_lit 1208925819614629173657600) ec81416_6903_1_183) (ec81416_6903_1_141 ec81416_6903_1_66) (ec81416_6903_1_975 i (nat_lit 1208925819614629173657600) (ec81416_6903_1_1060 i)) (ec81416_6903_1_947 i ec81416_6903_1_66 (ec81416_6903_1_811 i) (ec81416_6903_1_865 i) (ec81416_6903_1_951 i)) (nat_lit 0) ((by decide +kernel)) (ec81416_6903_1_1187 r t v i genericMarker)

private theorem ec81416_6903_1_1192 :
    ∀ (r t v : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) (Nat.add ec81416_6903_1_492 ec81416_6903_1_501) Bool.false :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1190 r t v i (ec81416_6903_1_982 i)

private theorem ec81416_6903_1_1193 :
    ∀ (r t v : Real) (i : Nat), @LT.lt Real Real.instLT (ec81416_6903_1_783 r t v) (ec81416_6903_1_822 i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) (Nat.add ec81416_6903_1_547 ec81416_6903_1_566) Bool.true :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1110 r t v i (ec81416_6903_1_783 r t v) (ec81416_6903_1_822 i) ec81416_6903_1_547 ec81416_6903_1_566 (ec81416_6903_1_1100 r t v i ec81416_6903_1_340 (ec81416_6903_1_783 r t v) (ec81416_6903_1_1029 r t v i) (ec81416_6903_1_1160 r t v i)) (ec81416_6903_1_1099 r t v i ec81416_6903_1_362 (ec81416_6903_1_822 i) (ec81416_6903_1_1043 r t v i) (ec81416_6903_1_1148 r t v i))

private theorem ec81416_6903_1_1194 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) (Nat.add ec81416_6903_1_547 ec81416_6903_1_566) Bool.true :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_1193 r t v i (ec81416_6903_1_1019 r t v i genericMarker)

private theorem ec81416_6903_1_1195 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_871 i) (Nat.add ec81416_6903_1_175 ec81416_6903_1_197) Bool.true :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_879 i ec81416_6903_1_125 (ec81416_6903_1_811 i) ec81416_6903_1_175 ec81416_6903_1_197 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec81416_6903_1_871 i) ec81416_6903_1_70 ec81416_6903_1_100 (nat_lit 1208925819614629173657600) (ec81416_6903_1_870 i (nat_lit 1) ec81416_6903_1_70 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516694630404)) (ec81416_6903_1_1003 i))) (ec81416_6903_1_873 i ec81416_6903_1_15 (ec81416_6903_1_811 i) ec81416_6903_1_264 (ec81416_6903_1_872 i)) (ec81416_6903_1_1191 r t v i genericMarker)

private theorem ec81416_6903_1_1196 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_871 i) ec81416_6903_1_275 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_871 i) (Nat.add ec81416_6903_1_345 ec81416_6903_1_275) (Bool.or Bool.true Bool.true) :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec81416_6903_1_871 i) ec81416_6903_1_345 ec81416_6903_1_275 Bool.true Bool.true (ec81416_6903_1_1195 r t v i genericMarker)

private theorem ec81416_6903_1_1197 :
    ∀ (r t v : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) (Nat.mul (Nat.succ (nat_lit 858993459199)) ec81416_6903_1_622) Bool.false :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1083 r t v i ec81416_6903_1_622 Bool.false (nat_lit 858993459199) (ec81416_6903_1_1192 r t v i)

private theorem ec81416_6903_1_1198 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_871 i) (Nat.add ec81416_6903_1_345 ec81416_6903_1_275) (Bool.or Bool.true Bool.true) :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_1196 r t v i genericMarker (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec81416_6903_1_871 i) ec81416_6903_1_188 Bool.true (nat_lit 1208925819614629173657598) (ec81416_6903_1_879 i OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_6903_1_70 (nat_lit 0) ec81416_6903_1_113 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_6903_1_871 i)) (ec81416_6903_1_1014 i) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec81416_6903_1_1199 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) (Nat.mul (Nat.succ (nat_lit 53688729599)) ec81416_6903_1_651) Bool.true :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_1107 r t v i ec81416_6903_1_651 Bool.true (nat_lit 53688729599) (ec81416_6903_1_1194 r t v i genericMarker)

private theorem ec81416_6903_1_1200 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) (Nat.add ec81416_6903_1_689 ec81416_6903_1_569) Bool.false :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_1183 r t v i (ec81416_6903_1_1121 r t v i genericMarker)

private theorem ec81416_6903_1_1201 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → @LE.le Real Real.instLE ec81416_6903_1_70 (ec81416_6903_1_811 i) :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 4835703278458516694630404) ec81416_6903_1_60 (ec81416_6903_1_850 i) (Nat.add ec81416_6903_1_345 ec81416_6903_1_275) ec81416_6903_1_70 (ec81416_6903_1_811 i) ec81416_6903_1_113 (ec81416_6903_1_74 ec81416_6903_1_15) (ec81416_6903_1_1014 i) (ec81416_6903_1_870 i ec81416_6903_1_15 (ec81416_6903_1_811 i) ec81416_6903_1_264 (ec81416_6903_1_872 i)) (nat_lit 0) ((by decide +kernel)) Bool.true (ec81416_6903_1_1198 r t v i genericMarker)

private theorem ec81416_6903_1_1202 :
    ∀ (r t v : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) ec81416_6903_1_673 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) (Nat.add ec81416_6903_1_625 ec81416_6903_1_673) (Bool.or Bool.false Bool.false) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1086 r t v i ec81416_6903_1_625 ec81416_6903_1_673 Bool.false Bool.false (ec81416_6903_1_1197 r t v i)

private theorem ec81416_6903_1_1203 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) t (ec81416_6903_1_811 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false t) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6903_1_811 i))) :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_mul_rules Bool.false t (ec81416_6903_1_811 i)).1 (ec81416_6903_1_1201 r t v i genericMarker)

private theorem ec81416_6903_1_1204 :
    ∀ (r t v : Real) (i : Nat), @Eq Real (ec81416_6903_1_828 i) (ec81416_6903_1_821 i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) (Nat.add ec81416_6903_1_468 ec81416_6903_1_477) Bool.false :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1081 r t v i (ec81416_6903_1_828 i) (ec81416_6903_1_821 i) ec81416_6903_1_468 ec81416_6903_1_477 (ec81416_6903_1_1078 r t v i ec81416_6903_1_3 (ec81416_6903_1_828 i) ec81416_6903_1_261 (ec81416_6903_1_1159 r t v i)) (ec81416_6903_1_1158 r t v i)

private theorem ec81416_6903_1_1205 :
    ∀ (r t v : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) (Nat.add ec81416_6903_1_468 ec81416_6903_1_477) Bool.false :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1204 r t v i (ec81416_6903_1_878 i)

private theorem ec81416_6903_1_1206 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) ec81416_6903_1_724 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) (Nat.add ec81416_6903_1_660 ec81416_6903_1_724) (Bool.or Bool.true Bool.false) :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_1109 r t v i ec81416_6903_1_660 ec81416_6903_1_724 Bool.true Bool.false (ec81416_6903_1_1199 r t v i genericMarker)

private theorem ec81416_6903_1_1207 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) (Nat.mul (Nat.succ (nat_lit 53688729599)) ec81416_6903_1_720) Bool.false :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_1107 r t v i ec81416_6903_1_720 Bool.false (nat_lit 53688729599) (ec81416_6903_1_1200 r t v i genericMarker)

private theorem ec81416_6903_1_1208 :
    ∀ (r t v : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) (Nat.mul (Nat.succ (nat_lit 858993459199)) ec81416_6903_1_610) Bool.false :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1083 r t v i ec81416_6903_1_610 Bool.false (nat_lit 858993459199) (ec81416_6903_1_1205 r t v i)

private theorem ec81416_6903_1_1209 :
    ∀ (r t v : Real) (i : Nat), @LT.lt Real Real.instLT ec81416_6903_1_363 ec81416_6903_1_143 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) (Nat.add ec81416_6903_1_500 ec81416_6903_1_463) Bool.true :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1087 r t v i ec81416_6903_1_363 ec81416_6903_1_143 ec81416_6903_1_500 ec81416_6903_1_463 (ec81416_6903_1_1091 r t v i ec81416_6903_1_356 ec81416_6903_1_491 (nat_lit 100) (ec81416_6903_1_1078 r t v i ec81416_6903_1_111 ec81416_6903_1_356 (ec81416_6903_1_930 i) (ec81416_6903_1_1153 r t v i))) (ec81416_6903_1_1092 r t v i (nat_lit 70) (ec81416_6903_1_1164 r t v i))

private theorem ec81416_6903_1_1210 :
    ∀ (r t v : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) (Nat.add ec81416_6903_1_500 ec81416_6903_1_463) Bool.true :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1209 r t v i OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec81416_6903_1_1211 :
    ∀ (r t v : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_1075 r t v i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_6903_1_821 i) ec81416_6903_1_119) (Nat.add ec81416_6903_1_477 ec81416_6903_1_467) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1085 r t v i (ec81416_6903_1_821 i) ec81416_6903_1_119 ec81416_6903_1_477 ec81416_6903_1_467 (ec81416_6903_1_1158 r t v i) (ec81416_6903_1_1092 r t v i (nat_lit 1048576) (ec81416_6903_1_1164 r t v i))

private theorem ec81416_6903_1_1212 :
    ∀ (r t v : Real) (i : Nat), @LT.lt Real Real.instLT ec81416_6903_1_131 (ec81416_6903_1_821 i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) (Nat.add ec81416_6903_1_464 ec81416_6903_1_477) Bool.true :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1087 r t v i ec81416_6903_1_131 (ec81416_6903_1_821 i) ec81416_6903_1_464 ec81416_6903_1_477 (ec81416_6903_1_1091 r t v i ec81416_6903_1_70 ec81416_6903_1_457 (nat_lit 18446744073709551616) (ec81416_6903_1_1078 r t v i (nat_lit 1) ec81416_6903_1_70 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 63382530009566795712131943628800)) (ec81416_6903_1_1161 r t v i))) (ec81416_6903_1_1158 r t v i)

private theorem ec81416_6903_1_1213 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) ec81416_6903_1_736 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) (Nat.add ec81416_6903_1_722 ec81416_6903_1_736) (Bool.or Bool.false Bool.true) :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_1109 r t v i ec81416_6903_1_722 ec81416_6903_1_736 Bool.false Bool.true (ec81416_6903_1_1207 r t v i genericMarker)

private theorem ec81416_6903_1_1214 :
    ∀ (r t v : Real) (i : Nat), @LE.le Real Real.instLE (ec81416_6903_1_847 t i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_6903_1_19 t) (ec81416_6903_1_828 i)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) (Nat.add ec81416_6903_1_507 ec81416_6903_1_638) Bool.false :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1084 r t v i (ec81416_6903_1_847 t i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_6903_1_19 t) (ec81416_6903_1_828 i)) ec81416_6903_1_507 ec81416_6903_1_638 (ec81416_6903_1_1078 r t v i ec81416_6903_1_234 (ec81416_6903_1_847 t i) (ec81416_6903_1_1005 i) (ec81416_6903_1_1150 r t v i)) (ec81416_6903_1_1085 r t v i (ec81416_6903_1_19 t) (ec81416_6903_1_828 i) ec81416_6903_1_583 ec81416_6903_1_470 (ec81416_6903_1_1080 r t v i ec81416_6903_1_435 (ec81416_6903_1_19 t) (ec81416_6903_1_1069 r t v i) (ec81416_6903_1_1117 r t v i)) (ec81416_6903_1_1080 r t v i ec81416_6903_1_3 (ec81416_6903_1_828 i) ec81416_6903_1_261 (ec81416_6903_1_1159 r t v i)))

private theorem ec81416_6903_1_1215 :
    ∀ (r t v : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) (Nat.mul (Nat.succ (nat_lit 17179901951)) ec81416_6903_1_616) Bool.true :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1083 r t v i ec81416_6903_1_616 Bool.true (nat_lit 17179901951) (ec81416_6903_1_1210 r t v i)

private theorem ec81416_6903_1_1216 :
    ∀ (r t v : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) ec81416_6903_1_727 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) (Nat.add ec81416_6903_1_621 ec81416_6903_1_727) (Bool.or Bool.true Bool.true) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1086 r t v i ec81416_6903_1_621 ec81416_6903_1_727 Bool.true Bool.true (ec81416_6903_1_1215 r t v i)

private theorem ec81416_6903_1_1217 :
    ∀ (r t v : Real) (i : Nat), @LT.lt Real Real.instLT (ec81416_6903_1_801 i) (ec81416_6903_1_837 i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) (Nat.add ec81416_6903_1_529 ec81416_6903_1_639) Bool.true :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1087 r t v i (ec81416_6903_1_801 i) (ec81416_6903_1_837 i) ec81416_6903_1_529 ec81416_6903_1_639 (ec81416_6903_1_1078 r t v i ec81416_6903_1_323 (ec81416_6903_1_801 i) (ec81416_6903_1_1017 r t v i) (ec81416_6903_1_1145 r t v i)) (ec81416_6903_1_1085 r t v i (ec81416_6903_1_816 i) ec81416_6903_1_365 ec81416_6903_1_571 ec81416_6903_1_504 (ec81416_6903_1_1080 r t v i ec81416_6903_1_407 (ec81416_6903_1_816 i) (ec81416_6903_1_1057 r t v i) (ec81416_6903_1_1128 r t v i)) (ec81416_6903_1_1157 r t v i))

private theorem ec81416_6903_1_1218 :
    ∀ (r t v : Real) (i : Nat), @Eq Real (ec81416_6903_1_829 i) (ec81416_6903_1_842 i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) (Nat.add ec81416_6903_1_681 ec81416_6903_1_563) Bool.false :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1104 r t v i (ec81416_6903_1_842 i) (ec81416_6903_1_829 i) ec81416_6903_1_681 ec81416_6903_1_563 (ec81416_6903_1_1105 r t v i (ec81416_6903_1_823 i) ec81416_6903_1_40 ec81416_6903_1_581 ec81416_6903_1_591 (ec81416_6903_1_1100 r t v i ec81416_6903_1_400 (ec81416_6903_1_823 i) (ec81416_6903_1_1059 r t v i) (ec81416_6903_1_1141 r t v i)) (ec81416_6903_1_1139 r t v i)) (ec81416_6903_1_1099 r t v i ec81416_6903_1_355 (ec81416_6903_1_829 i) (ec81416_6903_1_1040 r t v i) (ec81416_6903_1_1152 r t v i))

private theorem ec81416_6903_1_1219 :
    ∀ (r t v : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) (Nat.add ec81416_6903_1_661 ec81416_6903_1_481) (Bool.or Bool.false Bool.true) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1086 r t v i ec81416_6903_1_661 ec81416_6903_1_481 Bool.false Bool.true (ec81416_6903_1_1083 r t v i ec81416_6903_1_652 Bool.false (nat_lit 819199) (ec81416_6903_1_1084 r t v i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec81416_6903_1_19 t)) (ec81416_6903_1_783 r t v) ec81416_6903_1_590 ec81416_6903_1_518 (ec81416_6903_1_1091 r t v i (ec81416_6903_1_19 t) ec81416_6903_1_585 (nat_lit 1048576) (ec81416_6903_1_1078 r t v i ec81416_6903_1_435 (ec81416_6903_1_19 t) (ec81416_6903_1_1069 r t v i) (ec81416_6903_1_1117 r t v i))) (ec81416_6903_1_1149 r t v i) (ec81416_6903_1_773 r t v (ec81416_6903_1_19 t) (ec81416_6903_1_789 r t v (ec81416_6903_1_11 r) (ec81416_6903_1_55 t) (ec81416_6903_1_780 r t v))).1)) (ec81416_6903_1_1083 r t v i ec81416_6903_1_465 Bool.true (nat_lit 15845632502391698915663431925759) (ec81416_6903_1_1087 r t v i OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_6903_1_70 (nat_lit 0) ec81416_6903_1_455 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_6903_1_1075 r t v i)) (ec81416_6903_1_1164 r t v i) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec81416_6903_1_1220 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) (Nat.add ec81416_6903_1_681 ec81416_6903_1_563) Bool.false :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_1218 r t v i (ec81416_6903_1_1072 r t v i genericMarker)

private theorem ec81416_6903_1_1221 :
    ∀ (r t v : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) ec81416_6903_1_739 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) (Nat.add ec81416_6903_1_704 ec81416_6903_1_739) (Bool.or Bool.true Bool.true) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1086 r t v i ec81416_6903_1_704 ec81416_6903_1_739 Bool.true Bool.true (ec81416_6903_1_1219 r t v i)

private theorem ec81416_6903_1_1222 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) (Nat.mul (Nat.succ (nat_lit 53688729599)) ec81416_6903_1_716) Bool.false :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_1107 r t v i ec81416_6903_1_716 Bool.false (nat_lit 53688729599) (ec81416_6903_1_1220 r t v i genericMarker)

private theorem ec81416_6903_1_1223 :
    ∀ (r t v : Real) (i : Nat), @LT.lt Real Real.instLT (ec81416_6903_1_819 v i) (ec81416_6903_1_827 r t i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) (Nat.add ec81416_6903_1_533 ec81416_6903_1_544) Bool.true :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1110 r t v i (ec81416_6903_1_819 v i) (ec81416_6903_1_827 r t i) ec81416_6903_1_533 ec81416_6903_1_544 (ec81416_6903_1_1100 r t v i ec81416_6903_1_251 (ec81416_6903_1_819 v i) (ec81416_6903_1_1004 t i) (ec81416_6903_1_1167 r t v i)) (ec81416_6903_1_1165 r t v i)

private theorem ec81416_6903_1_1224 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) (Nat.add ec81416_6903_1_645 ec81416_6903_1_649) (Bool.or Bool.false Bool.false) :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_1086 r t v i ec81416_6903_1_645 ec81416_6903_1_649 Bool.false Bool.false (ec81416_6903_1_1083 r t v i ec81416_6903_1_643 Bool.false (nat_lit 1638399) (ec81416_6903_1_1082 r t v i (ec81416_6903_1_822 i) (ec81416_6903_1_823 i) ec81416_6903_1_537 ec81416_6903_1_555 (ec81416_6903_1_1078 r t v i ec81416_6903_1_348 (ec81416_6903_1_822 i) (ec81416_6903_1_1032 r t v i) (ec81416_6903_1_1142 r t v i)) (ec81416_6903_1_1080 r t v i ec81416_6903_1_379 (ec81416_6903_1_823 i) (ec81416_6903_1_1050 r t v i) (ec81416_6903_1_1134 r t v i)) (ec81416_6903_1_1036 r t v i genericMarker))) (ec81416_6903_1_1083 r t v i ec81416_6903_1_647 Bool.false (nat_lit 858993459199) (ec81416_6903_1_1081 r t v i (ec81416_6903_1_808 i) (ec81416_6903_1_814 i) ec81416_6903_1_497 ec81416_6903_1_589 (ec81416_6903_1_1078 r t v i ec81416_6903_1_179 (ec81416_6903_1_808 i) (ec81416_6903_1_968 i) (ec81416_6903_1_1151 r t v i)) (ec81416_6903_1_1080 r t v i ec81416_6903_1_437 (ec81416_6903_1_814 i) (ec81416_6903_1_1070 r t v i) (ec81416_6903_1_1079 r t v i)) (ec81416_6903_1_1030 i)))

private theorem ec81416_6903_1_1225 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) ec81416_6903_1_750 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) (Nat.add ec81416_6903_1_729 ec81416_6903_1_750) (Bool.or Bool.false Bool.false) :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_1086 r t v i ec81416_6903_1_729 ec81416_6903_1_750 Bool.false Bool.false (ec81416_6903_1_1224 r t v i genericMarker)

private theorem ec81416_6903_1_1226 :
    ∀ (r t v : Real) (i : Nat), @LE.le Real Real.instLE (ec81416_6903_1_840 v i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_6903_1_847 t i) ec81416_6903_1_365) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) (Nat.add ec81416_6903_1_549 ec81416_6903_1_626) Bool.false :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1084 r t v i (ec81416_6903_1_840 v i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_6903_1_847 t i) ec81416_6903_1_365) ec81416_6903_1_549 ec81416_6903_1_626 (ec81416_6903_1_1078 r t v i ec81416_6903_1_369 (ec81416_6903_1_840 v i) (ec81416_6903_1_1044 r t v i) (ec81416_6903_1_1137 r t v i)) (ec81416_6903_1_1184 r t v i)

private theorem ec81416_6903_1_1227 :
    ∀ (r t v : Real) (i n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 8307674973595276072245488611570483200) ec81416_6903_1_473 (Nat.add (Nat.add ec81416_6903_1_764 ec81416_6903_1_767) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 2) ec81416_6903_1_528) (ec81416_6903_1_482 ec81416_6903_1_251))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8307674973595276072245488611570483200) ec81416_6903_1_473 (ec81416_6903_1_1097 r t v i)) (Nat.add ec81416_6903_1_764 ec81416_6903_1_767) s → @LE.le Real Real.instLE (ec81416_6903_1_819 v i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec81416_6903_1_833 t i)) :=
  fun (r t v : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 8307674973595276072245488611570483200) ec81416_6903_1_473 (ec81416_6903_1_1097 r t v i) (Nat.add ec81416_6903_1_764 ec81416_6903_1_767) (ec81416_6903_1_819 v i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec81416_6903_1_833 t i)) (ec81416_6903_1_482 ec81416_6903_1_251) (Nat.mul (nat_lit 2) ec81416_6903_1_528) (ec81416_6903_1_1099 r t v i ec81416_6903_1_251 (ec81416_6903_1_819 v i) (ec81416_6903_1_1004 t i) (ec81416_6903_1_1167 r t v i)) (ec81416_6903_1_1108 r t v i (ec81416_6903_1_833 t i) ec81416_6903_1_528 (nat_lit 2) (ec81416_6903_1_1100 r t v i ec81416_6903_1_185 (ec81416_6903_1_833 t i) (ec81416_6903_1_949 i) (ec81416_6903_1_1168 r t v i)))

private theorem ec81416_6903_1_1228 :
    ∀ (r t v : Real) (i : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 8307674973595276072245488611570483200) ec81416_6903_1_473 (Nat.add (Nat.add ec81416_6903_1_764 ec81416_6903_1_767) (Nat.mul (Nat.succ (nat_lit 858993459199)) (Nat.add (Nat.mul (nat_lit 2) ec81416_6903_1_528) (ec81416_6903_1_482 ec81416_6903_1_251))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8307674973595276072245488611570483200) ec81416_6903_1_473 (ec81416_6903_1_1097 r t v i)) (Nat.add ec81416_6903_1_764 ec81416_6903_1_767) s → @LE.le Real Real.instLE (ec81416_6903_1_819 v i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec81416_6903_1_833 t i)) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1227 r t v i (nat_lit 858993459199)

private theorem ec81416_6903_1_1229 :
    ∀ (r t v : Real) (i : Nat) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8307674973595276072245488611570483200) ec81416_6903_1_473 (ec81416_6903_1_1097 r t v i)) (Nat.add ec81416_6903_1_764 ec81416_6903_1_767) s → @LE.le Real Real.instLE (ec81416_6903_1_819 v i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec81416_6903_1_833 t i)) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1228 r t v i ((by decide +kernel))

private theorem ec81416_6903_1_1230 :
    ∀ (r t v : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8307674973595276072245488611570483200) ec81416_6903_1_473 (ec81416_6903_1_1097 r t v i)) (Nat.add ec81416_6903_1_764 ec81416_6903_1_767) Bool.true → @LE.le Real Real.instLE (ec81416_6903_1_819 v i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec81416_6903_1_833 t i)) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1229 r t v i Bool.true

private theorem ec81416_6903_1_1231 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) (Nat.add ec81416_6903_1_635 ec81416_6903_1_663) (Bool.or Bool.true Bool.false) :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_1086 r t v i ec81416_6903_1_635 ec81416_6903_1_663 Bool.true Bool.false (ec81416_6903_1_1083 r t v i ec81416_6903_1_634 Bool.true (nat_lit 1638399) (ec81416_6903_1_1087 r t v i (ec81416_6903_1_783 r t v) (ec81416_6903_1_822 i) ec81416_6903_1_519 ec81416_6903_1_538 (ec81416_6903_1_1078 r t v i ec81416_6903_1_310 (ec81416_6903_1_783 r t v) (ec81416_6903_1_1012 t i) (ec81416_6903_1_1147 r t v i)) (ec81416_6903_1_1080 r t v i ec81416_6903_1_348 (ec81416_6903_1_822 i) (ec81416_6903_1_1032 r t v i) (ec81416_6903_1_1142 r t v i)) (ec81416_6903_1_1019 r t v i genericMarker))) (ec81416_6903_1_1083 r t v i ec81416_6903_1_658 Bool.false (nat_lit 858993459199) (ec81416_6903_1_1082 r t v i (ec81416_6903_1_814 i) (ec81416_6903_1_801 i) ec81416_6903_1_588 ec81416_6903_1_522 (ec81416_6903_1_1078 r t v i ec81416_6903_1_437 (ec81416_6903_1_814 i) (ec81416_6903_1_1070 r t v i) (ec81416_6903_1_1079 r t v i)) (ec81416_6903_1_1080 r t v i ec81416_6903_1_323 (ec81416_6903_1_801 i) (ec81416_6903_1_1017 r t v i) (ec81416_6903_1_1145 r t v i)) (ec81416_6903_1_881 i)))

private theorem ec81416_6903_1_1232 :
    ∀ (r t v : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_1101 r t v i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_6903_1_827 r t i) ec81416_6903_1_119) (Nat.add ec81416_6903_1_544 ec81416_6903_1_503) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1106 r t v i (ec81416_6903_1_827 r t i) ec81416_6903_1_119 ec81416_6903_1_544 ec81416_6903_1_503 (ec81416_6903_1_1165 r t v i) (ec81416_6903_1_1176 r t v i)

private theorem ec81416_6903_1_1233 :
    ∀ (r t v : Real) (i : Nat), @Eq Real (ec81416_6903_1_841 i) (ec81416_6903_1_808 i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) (Nat.add ec81416_6903_1_513 ec81416_6903_1_516) Bool.false :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1112 r t v i (ec81416_6903_1_841 i) (ec81416_6903_1_808 i) ec81416_6903_1_513 ec81416_6903_1_516 (ec81416_6903_1_1108 r t v i (ec81416_6903_1_821 i) ec81416_6903_1_505 (nat_lit 2) (ec81416_6903_1_1100 r t v i ec81416_6903_1_25 (ec81416_6903_1_821 i) ec81416_6903_1_252 (ec81416_6903_1_1171 r t v i))) (ec81416_6903_1_1099 r t v i ec81416_6903_1_99 (ec81416_6903_1_808 i) (ec81416_6903_1_890 i) (ec81416_6903_1_1169 r t v i))

private theorem ec81416_6903_1_1234 :
    ∀ (r t v : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) (Nat.add ec81416_6903_1_513 ec81416_6903_1_516) Bool.false :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1233 r t v i (ec81416_6903_1_982 i)

private theorem ec81416_6903_1_1235 :
    ∀ (r t v : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) (Nat.mul (Nat.succ (nat_lit 56294995342131199)) ec81416_6903_1_629) Bool.false :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1107 r t v i ec81416_6903_1_629 Bool.false (nat_lit 56294995342131199) (ec81416_6903_1_1234 r t v i)

private theorem ec81416_6903_1_1236 :
    ∀ (r t v : Real) (i : Nat), @LT.lt Real Real.instLT (ec81416_6903_1_855 i) (ec81416_6903_1_835 i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) (Nat.add ec81416_6903_1_551 ec81416_6903_1_606) Bool.true :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1087 r t v i (ec81416_6903_1_855 i) (ec81416_6903_1_835 i) ec81416_6903_1_551 ec81416_6903_1_606 (ec81416_6903_1_1091 r t v i (ec81416_6903_1_834 i) ec81416_6903_1_546 (nat_lit 65536) (ec81416_6903_1_1078 r t v i ec81416_6903_1_359 (ec81416_6903_1_834 i) (ec81416_6903_1_1039 r t v i) (ec81416_6903_1_1140 r t v i))) (ec81416_6903_1_1211 r t v i)

private theorem ec81416_6903_1_1237 :
    ∀ (r t v : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) (Nat.add ec81416_6903_1_625 ec81416_6903_1_673) (Bool.or Bool.false Bool.false) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1202 r t v i (ec81416_6903_1_1083 r t v i ec81416_6903_1_667 Bool.false (nat_lit 3276799) (ec81416_6903_1_1082 r t v i ec81416_6903_1_59 ec81416_6903_1_40 ec81416_6903_1_580 ec81416_6903_1_561 (ec81416_6903_1_1089 r t v i ec81416_6903_1_41 ec81416_6903_1_580 (ec81416_6903_1_1080 r t v i ec81416_6903_1_424 ec81416_6903_1_41 (ec81416_6903_1_1068 r t v i) (ec81416_6903_1_1122 r t v i))) (ec81416_6903_1_1080 r t v i ec81416_6903_1_392 ec81416_6903_1_40 (ec81416_6903_1_1054 r t v i) (ec81416_6903_1_1131 r t v i)) ec81416_6903_1_5))

private theorem ec81416_6903_1_1238 :
    ∀ (r t v : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) ec81416_6903_1_674 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) (Nat.add ec81416_6903_1_632 ec81416_6903_1_674) (Bool.or Bool.false Bool.false) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1109 r t v i ec81416_6903_1_632 ec81416_6903_1_674 Bool.false Bool.false (ec81416_6903_1_1235 r t v i)

private theorem ec81416_6903_1_1239 :
    ∀ (r t v : Real) (i : Nat), @LT.lt Real Real.instLT ec81416_6903_1_363 ec81416_6903_1_143 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) (Nat.add ec81416_6903_1_521 ec81416_6903_1_499) Bool.true :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1110 r t v i ec81416_6903_1_363 ec81416_6903_1_143 ec81416_6903_1_521 ec81416_6903_1_499 (ec81416_6903_1_1108 r t v i ec81416_6903_1_356 ec81416_6903_1_511 (nat_lit 100) (ec81416_6903_1_1100 r t v i ec81416_6903_1_43 ec81416_6903_1_356 (ec81416_6903_1_857 i) (ec81416_6903_1_1170 r t v i))) (ec81416_6903_1_1114 r t v i (nat_lit 70) (ec81416_6903_1_1175 r t v i))

private theorem ec81416_6903_1_1240 :
    ∀ (r t v : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) (Nat.add ec81416_6903_1_521 ec81416_6903_1_499) Bool.true :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1239 r t v i OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec81416_6903_1_1241 :
    ∀ (r t v : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) ec81416_6903_1_738 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) (Nat.add ec81416_6903_1_726 ec81416_6903_1_738) (Bool.or Bool.false Bool.false) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1086 r t v i ec81416_6903_1_726 ec81416_6903_1_738 Bool.false Bool.false (ec81416_6903_1_1237 r t v i)

private theorem ec81416_6903_1_1242 :
    ∀ (r t v : Real) (i : Nat), @LT.lt Real Real.instLT ec81416_6903_1_131 (ec81416_6903_1_821 i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) (Nat.add ec81416_6903_1_502 ec81416_6903_1_498) Bool.true :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1110 r t v i ec81416_6903_1_131 (ec81416_6903_1_821 i) ec81416_6903_1_502 ec81416_6903_1_498 (ec81416_6903_1_1108 r t v i ec81416_6903_1_70 ec81416_6903_1_488 (nat_lit 18446744073709551616) (ec81416_6903_1_1100 r t v i (nat_lit 1) ec81416_6903_1_70 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8307674973595276072245488611570483200)) (ec81416_6903_1_1173 r t v i))) (ec81416_6903_1_1174 r t v i)

private theorem ec81416_6903_1_1243 :
    ∀ (r t v : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec81416_6903_1_1101 r t v i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_6903_1_821 i) ec81416_6903_1_119) (Nat.add ec81416_6903_1_498 ec81416_6903_1_503) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1106 r t v i (ec81416_6903_1_821 i) ec81416_6903_1_119 ec81416_6903_1_498 ec81416_6903_1_503 (ec81416_6903_1_1174 r t v i) (ec81416_6903_1_1176 r t v i)

private theorem ec81416_6903_1_1244 :
    ∀ (r t v : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) (Nat.mul (Nat.succ (nat_lit 562951027195903)) ec81416_6903_1_628) Bool.true :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1107 r t v i ec81416_6903_1_628 Bool.true (nat_lit 562951027195903) (ec81416_6903_1_1240 r t v i)

private theorem ec81416_6903_1_1245 :
    ∀ (r t v : Real) (i : Nat), @LT.lt Real Real.instLT (ec81416_6903_1_801 i) (ec81416_6903_1_837 i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) (Nat.add ec81416_6903_1_554 ec81416_6903_1_656) Bool.true :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1110 r t v i (ec81416_6903_1_801 i) (ec81416_6903_1_837 i) ec81416_6903_1_554 ec81416_6903_1_656 (ec81416_6903_1_1100 r t v i ec81416_6903_1_351 (ec81416_6903_1_801 i) (ec81416_6903_1_1034 r t v i) (ec81416_6903_1_1154 r t v i)) (ec81416_6903_1_1186 r t v i)

private theorem ec81416_6903_1_1246 :
    ∀ (r t v : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) ec81416_6903_1_740 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) (Nat.add ec81416_6903_1_631 ec81416_6903_1_740) (Bool.or Bool.true Bool.true) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1109 r t v i ec81416_6903_1_631 ec81416_6903_1_740 Bool.true Bool.true (ec81416_6903_1_1244 r t v i)

private theorem ec81416_6903_1_1247 :
    ∀ (r t v : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) v → ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) (Nat.add ec81416_6903_1_665 ec81416_6903_1_550) Bool.false :=
  fun (r t v : Real) (hv : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) v) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_1082 r t v i (ec81416_6903_1_845 v i) (ec81416_6903_1_840 v i) ec81416_6903_1_665 ec81416_6903_1_550 (ec81416_6903_1_1090 r t v i (ec81416_6903_1_28 v) (ec81416_6903_1_816 i) ec81416_6903_1_564 ec81416_6903_1_572 (ec81416_6903_1_1078 r t v i ec81416_6903_1_403 (ec81416_6903_1_28 v) (ec81416_6903_1_1056 r t v i) (ec81416_6903_1_1130 r t v i)) (ec81416_6903_1_1078 r t v i ec81416_6903_1_407 (ec81416_6903_1_816 i) (ec81416_6903_1_1057 r t v i) (ec81416_6903_1_1128 r t v i))) (ec81416_6903_1_1080 r t v i ec81416_6903_1_369 (ec81416_6903_1_840 v i) (ec81416_6903_1_1044 r t v i) (ec81416_6903_1_1137 r t v i)) (ec81416_6903_1_1179 r t v hv i genericMarker)

private theorem ec81416_6903_1_1248 :
    ∀ (r t v : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) v → ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) (Nat.mul (Nat.succ (nat_lit 858993459199)) ec81416_6903_1_712) Bool.false :=
  fun (r t v : Real) (hv : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) v) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_1083 r t v i ec81416_6903_1_712 Bool.false (nat_lit 858993459199) (ec81416_6903_1_1247 r t v hv i genericMarker)

private theorem ec81416_6903_1_1249 :
    ∀ (r t v : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) v → ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) ec81416_6903_1_611 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) (Nat.add ec81416_6903_1_714 ec81416_6903_1_611) (Bool.or Bool.false Bool.true) :=
  fun (r t v : Real) (hv : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) v) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_1086 r t v i ec81416_6903_1_714 ec81416_6903_1_611 Bool.false Bool.true (ec81416_6903_1_1248 r t v hv i genericMarker)

private theorem ec81416_6903_1_1250 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) (Nat.add ec81416_6903_1_551 ec81416_6903_1_606) Bool.true :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_1236 r t v i (ec81416_6903_1_1126 r t v i genericMarker)

private theorem ec81416_6903_1_1251 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) (Nat.mul (Nat.succ (nat_lit 24)) ec81416_6903_1_680) Bool.true :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_1083 r t v i ec81416_6903_1_680 Bool.true (nat_lit 24) (ec81416_6903_1_1250 r t v i genericMarker)

private theorem ec81416_6903_1_1252 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) ec81416_6903_1_734 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) (Nat.add ec81416_6903_1_685 ec81416_6903_1_734) (Bool.or Bool.true Bool.true) :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_1086 r t v i ec81416_6903_1_685 ec81416_6903_1_734 Bool.true Bool.true (ec81416_6903_1_1251 r t v i genericMarker)

private theorem ec81416_6903_1_1253 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) (Nat.add ec81416_6903_1_676 ec81416_6903_1_675) (Bool.or Bool.false Bool.false) :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_1109 r t v i ec81416_6903_1_676 ec81416_6903_1_675 Bool.false Bool.false (ec81416_6903_1_1107 r t v i ec81416_6903_1_671 Bool.false (nat_lit 53688729599) (ec81416_6903_1_1104 r t v i (ec81416_6903_1_822 i) (ec81416_6903_1_823 i) ec81416_6903_1_567 ec81416_6903_1_578 (ec81416_6903_1_1100 r t v i ec81416_6903_1_362 (ec81416_6903_1_822 i) (ec81416_6903_1_1043 r t v i) (ec81416_6903_1_1148 r t v i)) (ec81416_6903_1_1099 r t v i ec81416_6903_1_400 (ec81416_6903_1_823 i) (ec81416_6903_1_1059 r t v i) (ec81416_6903_1_1141 r t v i)) (ec81416_6903_1_1036 r t v i genericMarker))) (ec81416_6903_1_1107 r t v i ec81416_6903_1_670 Bool.false (nat_lit 56294995342131199) (ec81416_6903_1_1112 r t v i (ec81416_6903_1_808 i) (ec81416_6903_1_814 i) ec81416_6903_1_520 ec81416_6903_1_609 (ec81416_6903_1_1100 r t v i ec81416_6903_1_99 (ec81416_6903_1_808 i) (ec81416_6903_1_890 i) (ec81416_6903_1_1169 r t v i)) (ec81416_6903_1_1099 r t v i ec81416_6903_1_462 (ec81416_6903_1_814 i) (ec81416_6903_1_1096 r t v i) (ec81416_6903_1_1102 r t v i)) (ec81416_6903_1_1030 i)))

private theorem ec81416_6903_1_1254 :
    ∀ (r t v : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) (Nat.add ec81416_6903_1_646 ec81416_6903_1_612) (Bool.or Bool.false Bool.false) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1086 r t v i ec81416_6903_1_646 ec81416_6903_1_612 Bool.false Bool.false (ec81416_6903_1_1083 r t v i ec81416_6903_1_642 Bool.false (nat_lit 819199) (ec81416_6903_1_1084 r t v i (ec81416_6903_1_81 v) (ec81416_6903_1_783 r t v) ec81416_6903_1_568 ec81416_6903_1_518 (ec81416_6903_1_1091 r t v i (ec81416_6903_1_39 v) ec81416_6903_1_565 (nat_lit 1048576) (ec81416_6903_1_1089 r t v i (ec81416_6903_1_28 v) ec81416_6903_1_565 (ec81416_6903_1_1080 r t v i ec81416_6903_1_403 (ec81416_6903_1_28 v) (ec81416_6903_1_1056 r t v i) (ec81416_6903_1_1130 r t v i)))) (ec81416_6903_1_1149 r t v i) (ec81416_6903_1_782 r t v))) (ec81416_6903_1_1208 r t v i)

private theorem ec81416_6903_1_1255 :
    ∀ (r t v : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) v → ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) (Nat.add ec81416_6903_1_686 ec81416_6903_1_575) Bool.false :=
  fun (r t v : Real) (hv : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) v) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_1189 r t v i (ec81416_6903_1_1179 r t v hv i genericMarker)

private theorem ec81416_6903_1_1256 :
    ∀ (r t v : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) v → ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) (Nat.mul (Nat.succ (nat_lit 56294995342131199)) ec81416_6903_1_719) Bool.false :=
  fun (r t v : Real) (hv : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) v) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_1107 r t v i ec81416_6903_1_719 Bool.false (nat_lit 56294995342131199) (ec81416_6903_1_1255 r t v hv i genericMarker)

private theorem ec81416_6903_1_1257 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) (Nat.add ec81416_6903_1_708 ec81416_6903_1_713) (Bool.or Bool.false Bool.false) :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_1185 r t v i genericMarker (ec81416_6903_1_1083 r t v i ec81416_6903_1_710 Bool.false (nat_lit 1638399) (ec81416_6903_1_1082 r t v i (ec81416_6903_1_846 i) (ec81416_6903_1_834 i) ec81416_6903_1_666 ec81416_6903_1_543 (ec81416_6903_1_1090 r t v i (ec81416_6903_1_830 i) ec81416_6903_1_40 ec81416_6903_1_574 ec81416_6903_1_562 (ec81416_6903_1_1078 r t v i ec81416_6903_1_413 (ec81416_6903_1_830 i) (ec81416_6903_1_1064 r t v i) (ec81416_6903_1_1124 r t v i)) (ec81416_6903_1_1133 r t v i)) (ec81416_6903_1_1080 r t v i ec81416_6903_1_359 (ec81416_6903_1_834 i) (ec81416_6903_1_1039 r t v i) (ec81416_6903_1_1140 r t v i)) (ec81416_6903_1_1121 r t v i genericMarker)))

private theorem ec81416_6903_1_1258 :
    ∀ (r t v : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) v → ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) ec81416_6903_1_735 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) (Nat.add ec81416_6903_1_721 ec81416_6903_1_735) (Bool.or Bool.false Bool.true) :=
  fun (r t v : Real) (hv : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) v) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_1109 r t v i ec81416_6903_1_721 ec81416_6903_1_735 Bool.false Bool.true (ec81416_6903_1_1256 r t v hv i genericMarker)

private theorem ec81416_6903_1_1259 :
    ∀ (r t v : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) (Nat.add ec81416_6903_1_664 ec81416_6903_1_672) (Bool.or Bool.false Bool.false) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1109 r t v i ec81416_6903_1_664 ec81416_6903_1_672 Bool.false Bool.false (ec81416_6903_1_1107 r t v i ec81416_6903_1_662 Bool.false (nat_lit 107377459199) (ec81416_6903_1_1112 r t v i ec81416_6903_1_41 ec81416_6903_1_356 ec81416_6903_1_598 ec81416_6903_1_509 (ec81416_6903_1_1100 r t v i ec81416_6903_1_439 ec81416_6903_1_41 (ec81416_6903_1_1076 r t v i) (ec81416_6903_1_1127 r t v i)) (ec81416_6903_1_1172 r t v i) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))) (ec81416_6903_1_1107 r t v i ec81416_6903_1_668 Bool.false (nat_lit 53687091199) (ec81416_6903_1_1113 r t v i (ec81416_6903_1_81 v) (ec81416_6903_1_783 r t v) ec81416_6903_1_586 ec81416_6903_1_548 (ec81416_6903_1_1108 r t v i (ec81416_6903_1_39 v) ec81416_6903_1_582 (nat_lit 1048576) (ec81416_6903_1_1111 r t v i (ec81416_6903_1_28 v) ec81416_6903_1_582 (ec81416_6903_1_1099 r t v i ec81416_6903_1_409 (ec81416_6903_1_28 v) (ec81416_6903_1_1065 r t v i) (ec81416_6903_1_1138 r t v i)))) (ec81416_6903_1_1162 r t v i) (ec81416_6903_1_782 r t v)))

private theorem ec81416_6903_1_1260 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) (Nat.add ec81416_6903_1_660 ec81416_6903_1_724) (Bool.or Bool.true Bool.false) :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_1206 r t v i genericMarker (ec81416_6903_1_1107 r t v i ec81416_6903_1_723 Bool.false (nat_lit 1717986918399) (ec81416_6903_1_1112 r t v i (ec81416_6903_1_827 r t i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add r (ec81416_6903_1_812 t i)) ec81416_6903_1_542 ec81416_6903_1_697 (ec81416_6903_1_1100 r t v i ec81416_6903_1_330 (ec81416_6903_1_827 r t i) (ec81416_6903_1_1020 r t v i) (ec81416_6903_1_1163 r t v i)) (ec81416_6903_1_1106 r t v i r (ec81416_6903_1_812 t i) ec81416_6903_1_601 ec81416_6903_1_605 (ec81416_6903_1_1099 r t v i ec81416_6903_1_450 r (ec81416_6903_1_1093 r t v i) (ec81416_6903_1_1123 r t v i)) (ec81416_6903_1_1099 r t v i ec81416_6903_1_456 (ec81416_6903_1_812 t i) (ec81416_6903_1_1095 r t v i) (ec81416_6903_1_1119 r t v i))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule r (ec81416_6903_1_812 t i))))

private theorem ec81416_6903_1_1261 :
    ∀ (r t v : Real) (i : Nat), @LT.lt Real Real.instLT (ec81416_6903_1_855 i) (ec81416_6903_1_835 i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) (Nat.add ec81416_6903_1_573 ec81416_6903_1_624) Bool.true :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1110 r t v i (ec81416_6903_1_855 i) (ec81416_6903_1_835 i) ec81416_6903_1_573 ec81416_6903_1_624 (ec81416_6903_1_1108 r t v i (ec81416_6903_1_834 i) ec81416_6903_1_570 (nat_lit 65536) (ec81416_6903_1_1100 r t v i ec81416_6903_1_375 (ec81416_6903_1_834 i) (ec81416_6903_1_1049 r t v i) (ec81416_6903_1_1146 r t v i))) (ec81416_6903_1_1243 r t v i)

private theorem ec81416_6903_1_1262 :
    ∀ (r t v : Real) (i : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec81416_6903_1_844 r t i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_6903_1_827 r t i) ec81416_6903_1_119) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) (Nat.add ec81416_6903_1_545 ec81416_6903_1_633) Bool.true :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1110 r t v i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec81416_6903_1_844 r t i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_6903_1_827 r t i) ec81416_6903_1_119) ec81416_6903_1_545 ec81416_6903_1_633 (ec81416_6903_1_1108 r t v i (ec81416_6903_1_844 r t i) ec81416_6903_1_539 (nat_lit 65536) (ec81416_6903_1_1100 r t v i ec81416_6903_1_277 (ec81416_6903_1_844 r t i) (ec81416_6903_1_1010 t v i) (ec81416_6903_1_1166 r t v i))) (ec81416_6903_1_1232 r t v i)

private theorem ec81416_6903_1_1263 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) (Nat.add ec81416_6903_1_464 ec81416_6903_1_477) Bool.true :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_1212 r t v i (ec81416_6903_1_1181 r t v i genericMarker)

private theorem ec81416_6903_1_1264 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) (Nat.mul (Nat.succ (nat_lit 858993459174)) ec81416_6903_1_608) Bool.true :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_1083 r t v i ec81416_6903_1_608 Bool.true (nat_lit 858993459174) (ec81416_6903_1_1263 r t v i genericMarker)

private theorem ec81416_6903_1_1265 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) (Nat.add ec81416_6903_1_529 ec81416_6903_1_639) Bool.true :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_1217 r t v i (ec81416_6903_1_1180 r t v i genericMarker)

private theorem ec81416_6903_1_1266 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) (Nat.mul (Nat.succ (nat_lit 858993459199)) ec81416_6903_1_702) Bool.true :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_1083 r t v i ec81416_6903_1_702 Bool.true (nat_lit 858993459199) (ec81416_6903_1_1265 r t v i genericMarker)

private theorem ec81416_6903_1_1267 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) ec81416_6903_1_737 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) (Nat.add ec81416_6903_1_703 ec81416_6903_1_737) (Bool.or Bool.true Bool.false) :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_1086 r t v i ec81416_6903_1_703 ec81416_6903_1_737 Bool.true Bool.false (ec81416_6903_1_1266 r t v i genericMarker)

private theorem ec81416_6903_1_1268 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) (Nat.add ec81416_6903_1_573 ec81416_6903_1_624) Bool.true :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_1261 r t v i (ec81416_6903_1_1126 r t v i genericMarker)

private theorem ec81416_6903_1_1269 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) (Nat.mul (Nat.succ (nat_lit 819224)) ec81416_6903_1_694) Bool.true :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_1107 r t v i ec81416_6903_1_694 Bool.true (nat_lit 819224) (ec81416_6903_1_1268 r t v i genericMarker)

private theorem ec81416_6903_1_1270 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) ec81416_6903_1_659 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) (Nat.add ec81416_6903_1_701 ec81416_6903_1_659) (Bool.or Bool.true Bool.true) :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_1109 r t v i ec81416_6903_1_701 ec81416_6903_1_659 Bool.true Bool.true (ec81416_6903_1_1269 r t v i genericMarker)

private theorem ec81416_6903_1_1271 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) (Nat.add ec81416_6903_1_507 ec81416_6903_1_638) Bool.false :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_1214 r t v i (ec81416_6903_1_1203 r t v i genericMarker)

private theorem ec81416_6903_1_1272 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) (Nat.mul (Nat.succ (nat_lit 858993459199)) ec81416_6903_1_696) Bool.false :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_1083 r t v i ec81416_6903_1_696 Bool.false (nat_lit 858993459199) (ec81416_6903_1_1271 r t v i genericMarker)

private theorem ec81416_6903_1_1273 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) ec81416_6903_1_693 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) (Nat.add ec81416_6903_1_700 ec81416_6903_1_693) (Bool.or Bool.false Bool.false) :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_1086 r t v i ec81416_6903_1_700 ec81416_6903_1_693 Bool.false Bool.false (ec81416_6903_1_1272 r t v i genericMarker)

private theorem ec81416_6903_1_1274 :
    ∀ (r t v : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) (Nat.add ec81416_6903_1_632 ec81416_6903_1_674) (Bool.or Bool.false Bool.false) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1238 r t v i (ec81416_6903_1_1107 r t v i ec81416_6903_1_669 Bool.false (nat_lit 1717986918399) (ec81416_6903_1_1112 r t v i (ec81416_6903_1_812 t i) (ec81416_6903_1_833 t i) ec81416_6903_1_604 ec81416_6903_1_525 (ec81416_6903_1_1100 r t v i ec81416_6903_1_456 (ec81416_6903_1_812 t i) (ec81416_6903_1_1095 r t v i) (ec81416_6903_1_1119 r t v i)) (ec81416_6903_1_1099 r t v i ec81416_6903_1_185 (ec81416_6903_1_833 t i) (ec81416_6903_1_949 i) (ec81416_6903_1_1168 r t v i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist t (ec81416_6903_1_794 i) (ec81416_6903_1_811 i) (ec81416_6903_1_812 t i) (ec81416_6903_1_833 t i) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec81416_6903_1_812 t i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec81416_6903_1_833 t i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sqrt_rule (ec81416_6903_1_770 i)))))

private theorem ec81416_6903_1_1275 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) (Nat.add ec81416_6903_1_502 ec81416_6903_1_498) Bool.true :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_1242 r t v i (ec81416_6903_1_1181 r t v i genericMarker)

private theorem ec81416_6903_1_1276 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) (Nat.add ec81416_6903_1_554 ec81416_6903_1_656) Bool.true :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_1245 r t v i (ec81416_6903_1_1180 r t v i genericMarker)

private theorem ec81416_6903_1_1277 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) (Nat.mul (Nat.succ (nat_lit 112589990683443174)) ec81416_6903_1_623) Bool.true :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_1107 r t v i ec81416_6903_1_623 Bool.true (nat_lit 112589990683443174) (ec81416_6903_1_1275 r t v i genericMarker)

private theorem ec81416_6903_1_1278 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) (Nat.mul (Nat.succ (nat_lit 56294995342131199)) ec81416_6903_1_709) Bool.true :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_1107 r t v i ec81416_6903_1_709 Bool.true (nat_lit 56294995342131199) (ec81416_6903_1_1276 r t v i genericMarker)

private theorem ec81416_6903_1_1279 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) ec81416_6903_1_711 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) (Nat.add ec81416_6903_1_627 ec81416_6903_1_711) (Bool.or Bool.true Bool.true) :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_1109 r t v i ec81416_6903_1_627 ec81416_6903_1_711 Bool.true Bool.true (ec81416_6903_1_1277 r t v i genericMarker)

private theorem ec81416_6903_1_1280 :
    ∀ (r t v : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) (Nat.add ec81416_6903_1_692 ec81416_6903_1_732) (Bool.or Bool.false Bool.false) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1109 r t v i ec81416_6903_1_692 ec81416_6903_1_732 Bool.false Bool.false (ec81416_6903_1_1107 r t v i ec81416_6903_1_690 Bool.false (nat_lit 107377459199) (ec81416_6903_1_1104 r t v i ec81416_6903_1_59 ec81416_6903_1_40 ec81416_6903_1_599 ec81416_6903_1_587 (ec81416_6903_1_1111 r t v i ec81416_6903_1_41 ec81416_6903_1_599 (ec81416_6903_1_1099 r t v i ec81416_6903_1_439 ec81416_6903_1_41 (ec81416_6903_1_1076 r t v i) (ec81416_6903_1_1127 r t v i))) (ec81416_6903_1_1099 r t v i ec81416_6903_1_414 ec81416_6903_1_40 (ec81416_6903_1_1066 r t v i) (ec81416_6903_1_1136 r t v i)) ec81416_6903_1_5)) (ec81416_6903_1_1259 r t v i)

private theorem ec81416_6903_1_1281 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) (Nat.add ec81416_6903_1_683 ec81416_6903_1_733) (Bool.or Bool.false Bool.false) :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_1109 r t v i ec81416_6903_1_683 ec81416_6903_1_733 Bool.false Bool.false (ec81416_6903_1_1107 r t v i ec81416_6903_1_678 Bool.false (nat_lit 1638399) (ec81416_6903_1_1113 r t v i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) r) (ec81416_6903_1_783 r t v) ec81416_6903_1_603 ec81416_6903_1_548 (ec81416_6903_1_1108 r t v i r ec81416_6903_1_602 (nat_lit 1048576) (ec81416_6903_1_1100 r t v i ec81416_6903_1_450 r (ec81416_6903_1_1093 r t v i) (ec81416_6903_1_1123 r t v i))) (ec81416_6903_1_1162 r t v i) (ec81416_6903_1_773 r t v r (ec81416_6903_1_479 r t v (ec81416_6903_1_11 r) (ec81416_6903_1_55 t) (ec81416_6903_1_780 r t v))).1)) (ec81416_6903_1_1253 r t v i genericMarker)

private theorem ec81416_6903_1_1282 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) (Nat.add ec81416_6903_1_654 ec81416_6903_1_742) (Bool.or Bool.false Bool.false) :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_1086 r t v i ec81416_6903_1_654 ec81416_6903_1_742 Bool.false Bool.false (ec81416_6903_1_1083 r t v i ec81416_6903_1_648 Bool.false (nat_lit 1638399) (ec81416_6903_1_1082 r t v i (ec81416_6903_1_829 i) (ec81416_6903_1_830 i) ec81416_6903_1_534 ec81416_6903_1_577 (ec81416_6903_1_1078 r t v i ec81416_6903_1_336 (ec81416_6903_1_829 i) (ec81416_6903_1_1023 r t v i) (ec81416_6903_1_1143 r t v i)) (ec81416_6903_1_1080 r t v i ec81416_6903_1_413 (ec81416_6903_1_830 i) (ec81416_6903_1_1064 r t v i) (ec81416_6903_1_1124 r t v i)) (ec81416_6903_1_1055 i))) (ec81416_6903_1_1257 r t v i genericMarker)

private theorem ec81416_6903_1_1283 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) ec81416_6903_1_754 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) (Nat.add ec81416_6903_1_745 ec81416_6903_1_754) (Bool.or Bool.false Bool.true) :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_1109 r t v i ec81416_6903_1_745 ec81416_6903_1_754 Bool.false Bool.true (ec81416_6903_1_1281 r t v i genericMarker)

private theorem ec81416_6903_1_1284 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) (Nat.add ec81416_6903_1_621 ec81416_6903_1_727) (Bool.or Bool.true Bool.true) :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_1216 r t v i (ec81416_6903_1_1231 r t v i genericMarker)

private theorem ec81416_6903_1_1285 :
    ∀ (r t v : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) (Nat.add ec81416_6903_1_644 ec81416_6903_1_715) (Bool.or Bool.false Bool.false) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1086 r t v i ec81416_6903_1_644 ec81416_6903_1_715 Bool.false Bool.false (ec81416_6903_1_1083 r t v i ec81416_6903_1_641 Bool.false (nat_lit 3276799) (ec81416_6903_1_1081 r t v i ec81416_6903_1_41 ec81416_6903_1_356 ec81416_6903_1_579 ec81416_6903_1_490 (ec81416_6903_1_1078 r t v i ec81416_6903_1_424 ec81416_6903_1_41 (ec81416_6903_1_1068 r t v i) (ec81416_6903_1_1122 r t v i)) (ec81416_6903_1_1156 r t v i) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))) (ec81416_6903_1_1254 r t v i)

private theorem ec81416_6903_1_1286 :
    ∀ (r t v : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) (Nat.add ec81416_6903_1_687 ec81416_6903_1_728) (Bool.or Bool.false Bool.false) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1109 r t v i ec81416_6903_1_687 ec81416_6903_1_728 Bool.false Bool.false (ec81416_6903_1_1107 r t v i ec81416_6903_1_684 Bool.false (nat_lit 56294995342131199) (ec81416_6903_1_1104 r t v i (ec81416_6903_1_814 i) (ec81416_6903_1_801 i) ec81416_6903_1_607 ec81416_6903_1_552 (ec81416_6903_1_1100 r t v i ec81416_6903_1_462 (ec81416_6903_1_814 i) (ec81416_6903_1_1096 r t v i) (ec81416_6903_1_1102 r t v i)) (ec81416_6903_1_1099 r t v i ec81416_6903_1_351 (ec81416_6903_1_801 i) (ec81416_6903_1_1034 r t v i) (ec81416_6903_1_1154 r t v i)) (ec81416_6903_1_881 i))) (ec81416_6903_1_1274 r t v i)

private theorem ec81416_6903_1_1287 :
    ∀ (r t v : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) ec81416_6903_1_746 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) (Nat.add ec81416_6903_1_744 ec81416_6903_1_746) (Bool.or Bool.false Bool.false) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1109 r t v i ec81416_6903_1_744 ec81416_6903_1_746 Bool.false Bool.false (ec81416_6903_1_1286 r t v i)

private theorem ec81416_6903_1_1288 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) (Nat.add ec81416_6903_1_631 ec81416_6903_1_740) (Bool.or Bool.true Bool.true) :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_1246 r t v i (ec81416_6903_1_1260 r t v i genericMarker)

private theorem ec81416_6903_1_1289 :
    ∀ (r t v : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) v → ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) (Nat.add ec81416_6903_1_714 ec81416_6903_1_611) (Bool.or Bool.false Bool.true) :=
  fun (r t v : Real) (hv : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) v) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_1249 r t v hv i genericMarker (ec81416_6903_1_1264 r t v i genericMarker)

private theorem ec81416_6903_1_1290 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) (Nat.add ec81416_6903_1_704 ec81416_6903_1_739) (Bool.or Bool.true Bool.true) :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_1221 r t v i (ec81416_6903_1_1284 r t v i genericMarker)

private theorem ec81416_6903_1_1291 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) ec81416_6903_1_755 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) (Nat.add ec81416_6903_1_751 ec81416_6903_1_755) (Bool.or Bool.true Bool.false) :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_1086 r t v i ec81416_6903_1_751 ec81416_6903_1_755 Bool.true Bool.false (ec81416_6903_1_1290 r t v i genericMarker)

private theorem ec81416_6903_1_1292 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) (Nat.add ec81416_6903_1_729 ec81416_6903_1_750) (Bool.or Bool.false Bool.false) :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_1225 r t v i genericMarker (ec81416_6903_1_1282 r t v i genericMarker)

private theorem ec81416_6903_1_1293 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) ec81416_6903_1_759 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) (Nat.add ec81416_6903_1_757 ec81416_6903_1_759) (Bool.or Bool.false Bool.true) :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_1086 r t v i ec81416_6903_1_757 ec81416_6903_1_759 Bool.false Bool.true (ec81416_6903_1_1292 r t v i genericMarker)

private theorem ec81416_6903_1_1294 :
    ∀ (r t v : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) (Nat.add ec81416_6903_1_726 ec81416_6903_1_738) (Bool.or Bool.false Bool.false) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1241 r t v i (ec81416_6903_1_1285 r t v i)

private theorem ec81416_6903_1_1295 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) (Nat.add ec81416_6903_1_627 ec81416_6903_1_711) (Bool.or Bool.true Bool.true) :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_1279 r t v i genericMarker (ec81416_6903_1_1278 r t v i genericMarker)

private theorem ec81416_6903_1_1296 :
    ∀ (r t v : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) v → ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) (Nat.add ec81416_6903_1_685 ec81416_6903_1_734) (Bool.or Bool.true Bool.true) :=
  fun (r t v : Real) (hv : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) v) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_1252 r t v i genericMarker (ec81416_6903_1_1289 r t v hv i genericMarker)

private theorem ec81416_6903_1_1297 :
    ∀ (r t v : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) v → ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) ec81416_6903_1_749 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) (Nat.add ec81416_6903_1_747 ec81416_6903_1_749) (Bool.or Bool.true Bool.true) :=
  fun (r t v : Real) (hv : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) v) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_1086 r t v i ec81416_6903_1_747 ec81416_6903_1_749 Bool.true Bool.true (ec81416_6903_1_1296 r t v hv i genericMarker)

private theorem ec81416_6903_1_1298 :
    ∀ (r t v : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) (Nat.add ec81416_6903_1_744 ec81416_6903_1_746) (Bool.or Bool.false Bool.false) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1287 r t v i (ec81416_6903_1_1280 r t v i)

private theorem ec81416_6903_1_1299 :
    ∀ (r t v : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) v → ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) (Nat.add ec81416_6903_1_721 ec81416_6903_1_735) (Bool.or Bool.false Bool.true) :=
  fun (r t v : Real) (hv : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) v) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_1258 r t v hv i genericMarker (ec81416_6903_1_1295 r t v i genericMarker)

private theorem ec81416_6903_1_1300 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) (Nat.add ec81416_6903_1_751 ec81416_6903_1_755) (Bool.or Bool.true Bool.false) :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_1291 r t v i genericMarker (ec81416_6903_1_1294 r t v i)

private theorem ec81416_6903_1_1301 :
    ∀ (r t v : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) ec81416_6903_1_765 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1075 r t v i) (Nat.add ec81416_6903_1_763 ec81416_6903_1_765) (Bool.or Bool.true Bool.true) :=
  fun (r t v : Real) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_1086 r t v i ec81416_6903_1_763 ec81416_6903_1_765 Bool.true Bool.true (ec81416_6903_1_1300 r t v i genericMarker)

private theorem ec81416_6903_1_1304 :
    ∀ (r t v : Real) (i k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) (Nat.mul (Nat.succ n) k) s :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1107 r t v i

private theorem ec81416_6903_1_1305 :
    ∀ (r t v : Real) (i k l : Nat) (s t_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) l t_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_6903_1_1101 r t v i) (Nat.add k l) (Bool.or s t_1) :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_1109 r t v i

private theorem ec81416_6903_1_1306 :
    ∀ (r t v : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) v → ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) v (ec81416_6903_1_804 i)) :=
  fun (r t v : Real) (hv : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) v) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ ec81416_6903_1_1178 r t v hv i genericMarker

private theorem ec81416_6903_1_1307 :
    ∀ (r t v : Real) (i : Nat), Not (ec81416_6903_1_33 (ec81416_6903_1_827 r t i) (ec81416_6903_1_819 v i)) → @LT.lt Real Real.instLT (ec81416_6903_1_1302 v i) (ec81416_6903_1_1303 r t i) :=
  fun (r t v : Real) (i : Nat) (h : Not (ec81416_6903_1_33 (ec81416_6903_1_827 r t i) (ec81416_6903_1_819 v i))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec81416_6903_1_1303 r t i) (ec81416_6903_1_1302 v i) h

private theorem ec81416_6903_1_1308 :
    ∀ (r t v : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) v → ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → Not (ec81416_6903_1_33 (ec81416_6903_1_827 r t i) (ec81416_6903_1_819 v i)) → False :=
  fun (r t v : Real) (hv : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) v) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) (h : Not (ec81416_6903_1_33 (ec81416_6903_1_827 r t i) (ec81416_6903_1_819 v i))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 63382530009566795712131943628800) ec81416_6903_1_449 (ec81416_6903_1_1073 r t v i) (Nat.add ec81416_6903_1_763 ec81416_6903_1_765) (ec81416_6903_1_1301 r t v i genericMarker (ec81416_6903_1_1293 r t v i genericMarker (ec81416_6903_1_1297 r t v hv i genericMarker (ec81416_6903_1_1267 r t v i genericMarker (ec81416_6903_1_1273 r t v i genericMarker (ec81416_6903_1_1083 r t v i ec81416_6903_1_691 Bool.false (nat_lit 858993459199) (ec81416_6903_1_1226 r t v i (ec81416_6903_1_51 (nat_lit 1) (ec81416_6903_1_1302 v i) (ec81416_6903_1_833 t i) (ec81416_6903_1_1306 r t v hv i genericMarker) (ec81416_6903_1_1230 r t v i (ec81416_6903_1_1305 r t v i ec81416_6903_1_764 ec81416_6903_1_767 Bool.true Bool.true (ec81416_6903_1_1305 r t v i ec81416_6903_1_756 ec81416_6903_1_758 Bool.true Bool.false (ec81416_6903_1_1305 r t v i ec81416_6903_1_698 ec81416_6903_1_748 Bool.true Bool.true (ec81416_6903_1_1305 r t v i ec81416_6903_1_640 ec81416_6903_1_514 Bool.true Bool.true (ec81416_6903_1_1304 r t v i ec81416_6903_1_636 Bool.true (nat_lit 858993459199) (ec81416_6903_1_1223 r t v i (ec81416_6903_1_1307 r t v i h))) (ec81416_6903_1_1304 r t v i ec81416_6903_1_496 Bool.true (nat_lit 2076918743398819016558286467867934719) (ec81416_6903_1_1110 r t v i OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec81416_6903_1_70 (nat_lit 0) ec81416_6903_1_493 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec81416_6903_1_1101 r t v i)) (ec81416_6903_1_1175 r t v i) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec81416_6903_1_1288 r t v i genericMarker)) (ec81416_6903_1_1298 r t v i)) (ec81416_6903_1_1305 r t v i ec81416_6903_1_760 ec81416_6903_1_762 Bool.true Bool.true (ec81416_6903_1_1283 r t v i genericMarker (ec81416_6903_1_1305 r t v i ec81416_6903_1_679 ec81416_6903_1_743 Bool.false Bool.true (ec81416_6903_1_1304 r t v i ec81416_6903_1_677 Bool.false (nat_lit 53688729599) (ec81416_6903_1_1104 r t v i (ec81416_6903_1_829 i) (ec81416_6903_1_830 i) ec81416_6903_1_557 ec81416_6903_1_596 (ec81416_6903_1_1100 r t v i ec81416_6903_1_355 (ec81416_6903_1_829 i) (ec81416_6903_1_1040 r t v i) (ec81416_6903_1_1152 r t v i)) (ec81416_6903_1_1099 r t v i ec81416_6903_1_434 (ec81416_6903_1_830 i) (ec81416_6903_1_1071 r t v i) (ec81416_6903_1_1129 r t v i)) (ec81416_6903_1_1055 i))) (ec81416_6903_1_1305 r t v i ec81416_6903_1_699 ec81416_6903_1_717 Bool.true Bool.false (ec81416_6903_1_1304 r t v i ec81416_6903_1_695 Bool.true (nat_lit 858993459199) (ec81416_6903_1_1262 r t v i ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec81416_6903_1_1303 r t i)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_6903_1_1303 r t i) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec81416_6903_1_1302 v i) (ec81416_6903_1_1303 r t i) ((ec81416_6903_1_852 v i).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero v hv) (ec81416_6903_1_807 i).1) (ec81416_6903_1_1307 r t v i h)))))) (ec81416_6903_1_1222 r t v i genericMarker)))) (ec81416_6903_1_1305 r t v i ec81416_6903_1_753 ec81416_6903_1_752 Bool.true Bool.true (ec81416_6903_1_1213 r t v i genericMarker (ec81416_6903_1_1270 r t v i genericMarker (ec81416_6903_1_1304 r t v i ec81416_6903_1_653 Bool.true (nat_lit 56294995342131199) (ec81416_6903_1_1188 r t v i (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec81416_6903_1_1302 v i) (ec81416_6903_1_1303 r t i) (ec81416_6903_1_1307 r t v i h) (ec81416_6903_1_1306 r t v hv i genericMarker)))))) (ec81416_6903_1_1299 r t v hv i genericMarker))))))))))))) ((by decide +kernel))

private theorem ec81416_6903_1_1309 :
    ∀ (r t v : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) v → ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i → ec81416_6903_1_33 (ec81416_6903_1_827 r t i) (ec81416_6903_1_819 v i) :=
  fun (r t v : Real) (hv : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) v) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_6903_1_26 (ec81416_6903_1_730 r t v) i) ↦ @Classical.byContradiction (ec81416_6903_1_33 (ec81416_6903_1_827 r t i) (ec81416_6903_1_819 v i)) (ec81416_6903_1_1308 r t v hv i genericMarker)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Extra digits pay for the final carry (and any bounded losses). -/
lemma eventually_extra_dominates (r t : ℝ) {v : ℝ} (hv : 0 < v) :
    ∀ᶠ m : ℕ in atTop, r + t * slack m ≤ v * extra m := by
  exact (@OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.enter Nat ec81416_6903_1_26 (fun (m : Nat) ↦ ec81416_6903_1_33 (ec81416_6903_1_129 r (ec81416_6903_1_124 t (Real.sqrt (ec81416_6903_1_1310 m)))) (ec81416_6903_1_151 v (ec81416_6903_1_27 (ec81416_6903_1_204 (ec81416_6903_1_1310 m))))) (ec81416_6903_1_730 r t v) (ec81416_6903_1_1309 r t v hv))

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_DigitSum_Invariant
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Primes_Digit_Box
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

/-- A field-independent bound per degree. -/
lemma log_card_widthBox_le (K : Type*) [Field K] [NumberField K] {h : ℝ} (hh : 0 ≤ h) :
    Real.log (Nat.card (WidthBox K h)) ≤ finrank ℚ K * (h + Real.log 3) := by
  rw [Real.log_le_iff_le_exp (Nat.cast_pos.mpr Nat.card_pos), Real.exp_nat_mul, Real.exp_add,
    Real.exp_log (by norm_num)]
  exact (box_bound K h).2.trans
    (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp h]) _)

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_DigitSum_Carry
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

private lemma carryWidth_nonneg (Q : DigitPrime K) (m : ℕ) :
    0 ≤ carryWidth Q m := by
  apply add_nonneg (slack_nonneg m)
  unfold carryOverhead
  have := Q.C_pos
  positivity

variable {y w : Fin n → E → 𝓞 K}

/-- Choose geometry so that the quota pays both for the full read
(normalized `H` cost upper bound) and for the carry alphabet,
with an arbitrarily large margin. -/
private lemma eventually_margin_q846_oai (Q : DigitPrime K) (D : ℕ) (R : ℝ) :
    ∀ᶠ s in Scale.large Q.q sa, ∃ r : ReadFrame, r.Good ∧
      R ≤ quota Q s D s.N - s.N * log Q.q * r.F.mass - log (Nat.card (Box Q s)) := by
  have hq := log_q_pos Q
  have hv : 0 < apertureMass * log Q.q / 100 := by
    have := apertureMass_pos
    positivity
  filter_upwards [Scale.tendsto_m.eventually (eventually_extra_dominates
    (R + 2 * penalty Q D + log Q.q + Module.finrank ℚ K * (carryOverhead Q + log 3))
    (Module.finrank ℚ K) hv)] with s hs
  have hN : (0 : ℝ) < s.N := by exact_mod_cast s.m_pos.trans_le s.m_le_N
  -- The mass outside the aperture can be made negligible.
  obtain ⟨r, hr, h⟩ := ReadFrame.exists_good (one_div_pos.mpr hN)
  refine ⟨r, hr, ?_⟩
  rw [← sub_le_iff_le_add', le_div_iff₀ hN] at h
  have hcard : log (Nat.card (Box Q s)) ≤
      Module.finrank ℚ K * (slack s.m + carryOverhead Q + log 3) :=
    log_card_widthBox_le K (carryWidth_nonneg _ _)
  rw [quota, credit_end]
  linear_combination hs + log Q.q * h + hcard

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.eventually_margin_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.eventually_margin_q846_oai
