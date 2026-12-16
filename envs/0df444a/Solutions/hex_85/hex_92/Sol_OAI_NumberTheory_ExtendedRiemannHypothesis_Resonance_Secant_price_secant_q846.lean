-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant.price_secant_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T15:43:07.204797+00:00
-- url     : https://prove2.me/submissions/fd3e33ec-32f9-4365-9457-a294c72efce9

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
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
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.Defs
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
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.UnitInterval
import Definitions.hex_a9.hex_e4.Def_OAIQ846ER033
import Definitions.hex_1b.hex_1e.Def_OAIQ846ER035
import Theorems.hex_1f.hex_51.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Secant_strip_cost_q846

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Angular_Defs
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instSigmaFiniteRealRayMeasure _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

lemma radial_def : radial = (angular.prod rayMeasure).map (fun x => x.2 • x.1) := by
  unfold radial
  rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Angular_Basic
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

lemma angular_apply {s : Set Plane} (hs : MeasurableSet s) :
    angular s = volume (Set.Ioo (0 : ℝ) 1 • (s ∩ Metric.sphere 0 1)) := by
  rw [angular_def, Measure.smul_apply, Measure.map_apply measurable_subtype_coe hs,
    Measure.toSphere_apply' volume (measurable_subtype_coe hs), smul_eq_mul,
    Set.image_preimage_eq_inter_range, Subtype.range_val, ← mul_assoc]
  simp [Plane]
  rw [ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

lemma measurePreserving_angular (g : Plane ≃ₗᵢ[ℝ] Plane) : MeasurePreserving g angular angular := by
  have hg := g.measurePreserving.measurable
  refine ⟨hg, ?_⟩
  ext s hs
  rw [Measure.map_apply hg hs, angular_apply (hg hs), angular_apply hs,
    ← g.measurePreserving.measure_preimage_emb g.toHomeomorph.measurableEmbedding
      (Set.Ioo (0 : ℝ) 1 • (s ∩ _))]
  congr 1
  ext x
  rw [Set.mem_smul, Set.mem_preimage, Set.mem_smul]
  constructor
  · rintro ⟨r, hr, y, ⟨hy, hy'⟩, rfl⟩
    exact ⟨r, hr, g y, ⟨hy, by simpa using hy'⟩, (map_smul _ _ _).symm⟩
  · rintro ⟨r, hr, y, h, e⟩
    obtain ⟨y, rfl⟩ := g.surjective y
    exact ⟨_, hr, _, by simpa using h, g.injective (by rwa [map_smul])⟩

private lemma angular_real_strip_fst {a : ℝ} (ha : 0 ≤ a) :
    angular.real {x | |x 0| ≤ a} ≤ 4 * a := by
  rw [Measure.real, angular_apply (measurableSet_le (by fun_prop) measurable_const)]
  let b : Fin 2 → ℝ := ![a, 1]
  have mbox : MeasurableSet (Set.univ.pi fun i => Set.Icc (-b i) (b i)) :=
    MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
  rw [show 4 * a = (a - -a) * (1 - -1) by ring]
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by linarith) (by norm_num)) ?_
  rw [ENNReal.ofReal_mul (by linarith)]
  calc
    _ ≤ volume (WithLp.ofLp ⁻¹' Set.univ.pi fun i => Set.Icc (-b i) (b i) : Set Plane) := by
      apply measure_mono
      intro x hx
      obtain ⟨r, ⟨hr, hr'⟩, y, ⟨hy, hy'⟩, rfl⟩ := Set.mem_smul.mp hx
      intro i _
      change -(b i) ≤ (r • y) i ∧ _
      rw [← abs_le, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hr]
      refine (mul_le_of_le_one_left (abs_nonneg _) hr'.le).trans ?_
      fin_cases i
      · exact hy
      · exact (y.norm_apply_le _).trans_eq (mem_sphere_zero_iff_norm.mp hy')
    _ = _ := by
      rw [(PiLp.volume_preserving_ofLp _).measure_preimage mbox.nullMeasurableSet, volume_pi_pi,
        Fin.prod_univ_two, Real.volume_Icc, Real.volume_Icc]
      rfl

lemma angular_real_strip_le {v : Plane} (hv : 1 ≤ ‖v‖) {a : ℝ} (ha : 0 ≤ a) :
    angular.real {x | |⟪v, x⟫| ≤ a} ≤ 4 * a := by
  let w : Plane := EuclideanSpace.single 0 ‖v‖
  let g := (ℝ ∙ (w - v))ᗮ.reflection
  have hg : g w = v := Submodule.reflection_sub (by simp [w])
  rw [← (measurePreserving_angular g).measureReal_preimage
    (measurableSet_le (by fun_prop) measurable_const).nullMeasurableSet]
  refine le_trans (measureReal_mono ?_) (angular_real_strip_fst ha)
  intro x hx
  change |⟪v, g x⟫| ≤ a at hx
  refine (le_mul_of_one_le_left (abs_nonneg _) hv).trans ?_
  rw [← hg, LinearIsometryEquiv.inner_map_map] at hx
  simpa [w, EuclideanSpace.inner_single_left, abs_mul] using hx

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Angular_Polar
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instSigmaFiniteRealRayMeasure _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

lemma radial_eq_density :
    radial = volume.withDensity (fun x => ENNReal.ofReal (2 * ‖x‖ ^ 3)⁻¹) := by
  rw [radial_def]
  refine (polar_density (g := fun r => (2 * r ^ 3)⁻¹) (by fun_prop) (by fun_prop) ?_).symm
  intro r hr
  field_simp

instance instSigmaFinitePlaneRadial : SigmaFinite radial := by
  rw [radial_eq_density]
  first | (set_option synthInstance.maxHeartbeats 20000 in infer_instance) | exact Measure.isProbabilityMeasure_map (by first | fun_prop | assumption | (apply Measurable.aemeasurable; solve_by_elim) | (apply Continuous.aemeasurable; solve_by_elim) | (apply MeasureTheory.MeasurePreserving.aemeasurable; solve_by_elim) | (apply MeasureTheory.Measure.QuasiMeasurePreserving.aemeasurable; solve_by_elim) | exact (continuous_eval_const _).aemeasurable | (apply Measurable.aemeasurable; measurability) | measurability)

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
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Angular_Radial
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Λ: ray integrals, tails and shells
-/

section

open MeasureTheory OAI.NumberTheory.Transcendence.Tensor
open scoped ENNReal

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

lemma ae_pos_ray : ∀ᵐ r ∂rayMeasure, 0 < r :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

lemma setIntegral_ray {s : Set ℝ} (hs : MeasurableSet s) (hpos : s ⊆ Set.Ioi 0)
    (f : ℝ → ℝ) :
    ∫ r in s, f r ∂rayMeasure = ∫ r in s, (r ^ 2)⁻¹ * f r := by
  rw [rayMeasure, setIntegral_withDensity_eq_setIntegral_toReal_smul (by fun_prop)
    (.of_forall fun _ => ENNReal.ofReal_lt_top) _ hs, Measure.restrict_restrict hs,
    Set.inter_eq_self_of_subset_left hpos]
  simp [ENNReal.toReal_ofReal (inv_nonneg.mpr (sq_nonneg _))]

lemma rayMeasure_Ioi {a : ℝ} (ha : 0 < a) :
    rayMeasure (Set.Ioi a) = ENNReal.ofReal a⁻¹ := by
  have h : rayMeasure.real (Set.Ioi a) = a⁻¹ := by
    have key := setIntegral_ray measurableSet_Ioi (Set.Ioi_subset_Ioi ha.le) (fun _ => 1)
    simp only [mul_one, setIntegral_const, smul_eq_mul] at key
    rw [key]
    convert! integral_Ioi_rpow_of_lt (a := -2) (by norm_num) ha using 1
    · refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      rw [Real.rpow_neg (ha.trans hx).le, Real.rpow_ofNat]
    · norm_num
      rw [Real.rpow_neg ha.le, Real.rpow_one]
  have fin : rayMeasure (Set.Ioi a) ≠ ∞ := by
    intro he
    rw [Measure.real, he, ENNReal.toReal_top] at h
    exact (inv_pos.mpr ha).ne h
  rw [← h, Measure.real, ENNReal.ofReal_toReal fin]

lemma integrable_radial_iff {f : Plane → ℝ} (hf : Measurable f) :
    Integrable f radial ↔
      (∀ᵐ θ ∂angular, Integrable (fun r => f (r • θ)) rayMeasure) ∧
      Integrable (fun θ => ∫ r, ‖f (r • θ)‖ ∂rayMeasure) angular := by
  rw [radial_def, integrable_map_measure hf.aestronglyMeasurable (by fun_prop),
    integrable_prod_iff (by exact (hf.comp (by fun_prop)).aestronglyMeasurable)]
  rfl

lemma integral_radial_aux {f : Plane → ℝ} (hf : Integrable f radial) :
    Integrable (fun θ => ∫ r, f (r • θ) ∂rayMeasure) angular ∧
      (∫ x, f x ∂radial) = ∫ θ, ∫ r, f (r • θ) ∂rayMeasure ∂angular := by
  rw [radial_def] at hf ⊢
  have h := (integrable_map_measure hf.aestronglyMeasurable (by fun_prop)).mp hf
  exact ⟨h.integral_prod_left,
    (integral_map (by fun_prop) hf.aestronglyMeasurable).trans (integral_prod _ h)⟩

lemma integral_radial {f : Plane → ℝ} (hf : Integrable f radial) :
    (∫ x, f x ∂radial) = ∫ θ, ∫ r, f (r • θ) ∂rayMeasure ∂angular :=
  (integral_radial_aux hf).2

lemma setIntegral_Icc_ray {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ r in Set.Icc a b, r ∂rayMeasure = Real.log b - Real.log a := by
  rw [setIntegral_ray measurableSet_Icc (fun r hr => ha.trans_le hr.1)]
  simp_rw [show ∀ r : ℝ, (r ^ 2)⁻¹ * r = r⁻¹ from fun r => by
    by_cases h : r = 0
    · simp [h]
    · field_simp]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    integral_inv_of_pos ha (ha.trans_le hab), Real.log_div (ha.trans_le hab).ne' ha.ne']

lemma integrableOn_Icc_ray {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (fun r => r) (Set.Icc a b) rayMeasure := by
  refine IntegrableOn.of_bound ?_ (by fun_prop) b ?_
  · have : Set.Icc a b ⊆ Set.Ioi (a / 2) := fun _ h => (half_lt_self ha).trans_le h.1
    refine (measure_mono this).trans_lt ?_
    rw [rayMeasure_Ioi (half_pos ha)]
    exact ENNReal.ofReal_lt_top
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    simpa [Real.norm_of_nonneg (ha.le.trans hr.1)] using hr.2

private lemma shell_ray {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {ρ f : Plane → ℝ}
    (hρ : ∀ r : ℝ, 0 < r → ∀ x, ρ (r • x) = r * ρ x)
    (hf : ∀ r : ℝ, 0 < r → ∀ x, f (r • x) = r * f x)
    (hf0 : ∀ x, ρ x ≤ 0 → f x = 0)
    (x : Plane) :
    let g := (ρ ⁻¹' Set.Icc a b).indicator f
    Integrable (fun r => g (r • x)) rayMeasure ∧
      (∫ r, g (r • x) ∂rayMeasure) = (Real.log b - Real.log a) * f x := by
  classical
  intro g
  obtain h | h := le_or_gt (ρ x) 0
  · have he : (fun r => g (r • x)) =ᵐ[rayMeasure] 0 := by
      filter_upwards [ae_pos_ray] with r hr
      simp [g, Set.indicator_apply, hf r hr, hf0 x h]
    refine ⟨(integrable_zero _ _ _).congr he.symm, ?_⟩
    rw [integral_congr_ae he, hf0 x h]
    simp
  · have he : (fun r => g (r • x)) =ᵐ[rayMeasure]
        (Set.Icc (a / ρ x) (b / ρ x)).indicator (fun r => r * f x) := by
      filter_upwards [ae_pos_ray] with r hr
      simp [g, Set.indicator_apply, hρ r hr, hf r hr, div_le_iff₀ h, le_div_iff₀ h]
    constructor
    · refine Integrable.congr ((integrable_indicator_iff measurableSet_Icc).mpr ?_) he.symm
      exact (integrableOn_Icc_ray (div_pos ha h)).mul_const _
    · rw [integral_congr_ae he, integral_indicator measurableSet_Icc,
        integral_mul_const, setIntegral_Icc_ray (div_pos ha h)
          (div_le_div_of_nonneg_right hab h.le),
        Real.log_div (ha.trans_le hab).ne' h.ne', Real.log_div ha.ne' h.ne',
        sub_sub_sub_cancel_right]

/-- Integration on a shell, for degree-one functions.

No positivity lower bound on the gauge is needed. -/
lemma shell_integral_of_integrable {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {ρ f : Plane → ℝ} (mρ : Measurable ρ) (mf : Measurable f) (if' : Integrable f angular)
    (hρ : ∀ r : ℝ, 0 < r → ∀ x, ρ (r • x) = r * ρ x)
    (hf : ∀ r : ℝ, 0 < r → ∀ x, f (r • x) = r * f x)
    (hf0 : ∀ x, ρ x ≤ 0 → f x = 0) :
    IntegrableOn f (ρ ⁻¹' Set.Icc a b) radial ∧
      (∫ x in ρ ⁻¹' Set.Icc a b, f x ∂radial) =
        (Real.log b - Real.log a) * ∫ x, f x ∂angular := by
  let h := shell_ray ha hab hρ hf hf0
  have ms := mρ (measurableSet_Icc (a := a) (b := b))
  have hi : Integrable ((ρ ⁻¹' Set.Icc a b).indicator f) radial := by
    rw [integrable_radial_iff (mf.indicator ms)]
    refine ⟨.of_forall fun x => (h x).1, ?_⟩
    refine (if'.norm.const_mul (Real.log b - Real.log a)).congr (.of_forall fun x => ?_)
    simpa only [norm_indicator_eq_indicator_norm] using (shell_ray ha hab (f := fun x => ‖f x‖) hρ
      (fun r hr x => by rw [hf r hr, norm_mul, Real.norm_of_nonneg hr.le])
      (fun x hx => by rw [hf0 x hx, norm_zero]) x).2.symm
  refine ⟨(integrable_indicator_iff ms).mp hi, ?_⟩
  rw [← integral_indicator ms, integral_radial hi, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun x => (h x).2)

lemma shell_integral {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {ρ f : Plane → ℝ}
    (cρ : Continuous ρ) (cf : Continuous f)
    (hρ : ∀ r : ℝ, 0 < r → ∀ x, ρ (r • x) = r * ρ x)
    (hf : ∀ r : ℝ, 0 < r → ∀ x, f (r • x) = r * f x)
    (hf0 : ∀ x, ρ x ≤ 0 → f x = 0) :
    IntegrableOn f (ρ ⁻¹' Set.Icc a b) radial ∧
      (∫ x in ρ ⁻¹' Set.Icc a b, f x ∂radial) =
        (Real.log b - Real.log a) * ∫ x, f x ∂angular :=
  shell_integral_of_integrable ha hab cρ.measurable cf.measurable cf.integrable_angular hρ hf hf0

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Angular_Transform
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Orthogonal maps and rescaling for Λ
-/

section

open MeasureTheory OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable (f : Plane → ℝ)

lemma integral_radial_eq_volume :
    (∫ x, f x ∂radial) = ∫ x, (2 * ‖x‖ ^ 3)⁻¹ * f x := by
  rw [radial_eq_density, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

lemma integral_comp_radial (g : Plane ≃ₗᵢ[ℝ] Plane) :
    (∫ x, f (g x) ∂radial) = ∫ x, f x ∂radial := by
  rw [integral_radial_eq_volume, integral_radial_eq_volume]
  conv_rhs =>
    rw [← g.measurePreserving.integral_comp g.toHomeomorph.measurableEmbedding]
  simp

lemma integral_rescale_radial {r : ℝ} (hr : 0 < r) :
    (∫ x, r * f (r⁻¹ • x) ∂radial) = ∫ x, f x ∂radial := by
  rw [integral_radial_eq_volume, integral_radial_eq_volume]
  apply mul_left_cancel₀ (pow_pos hr (Module.finrank ℝ Plane)).ne'
  rw [← integral_const_mul, ← smul_eq_mul,
    ← Measure.integral_comp_inv_smul_of_nonneg _ _ hr.le,
    show Module.finrank ℝ Plane = 2 by simp [Plane]]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
  field_simp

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
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instSigmaFinitePlaneRadial _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

private lemma horizontal_mass : ∫ x : Plane, max (x 0) 0 ∂angular = 1 := by
  simpa only [axis_inner, norm_axis] using integral_posPart_inner_angular axis

lemma apertureMass_le_one : apertureMass ≤ 1 := by
  calc
    apertureMass = 1 * apertureMass := (one_mul _).symm
    _ ≤ ∫ x : Plane, max (x 0) 0 ∂angular := by
      apply mul_apertureMass_le
      · exact Continuous.integrable_angular (by fun_prop)
      · exact fun _ => le_max_right ..
      · simp
    _ = 1 := horizontal_mass

end OAI.NumberTheory.ExtendedRiemannHypothesis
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

theorem W_pos : 0 < p.W := pow_pos p.B_pos _

end Params
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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
local prefix:75 "-ₗ " => RealTerm.neg
local infix:70 " ⋆ₗ " => RealTerm.scale

private theorem L_small (hx : 0 ≤ x) : 4 * L b x < x + 8 := by
  rcases eq_or_lt_of_le hx with h|h
  · simp [← h, L_eq]
  have hlog := Real.log_le_sub_one_of_pos (show 0 < x / 2 ^ 3 by positivity)
  rw [Real.log_div h.ne' (by norm_num), Real.log_pow] at hlog
  rw [L_eq]
  rw [← mul_div_assoc]
  apply (div_lt_iff₀ (den_pos _)).mpr
  push_cast at hlog
  nlinarith [den_ge b, Real.log_two_lt_d9]

-- The shape of the following lemmas is used by a light-weight rule parser.
section

theorem weak_growth (b : Bool) (x : ℝ) :
    (0 ≤ x → 4 ⋆ₗ L b x < x +ₗ (8 ⋆ₗ 1)) ∧
    (x ≤ 0 → 4 ⋆ₗ L b x < (-ₗ x) +ₗ (8 ⋆ₗ 1)) := by
  constructor <;> intro h
  · simpa [RealTerm.add, RealTerm.scale] using L_small (b := b) h
  · simpa [RealTerm.add, RealTerm.scale, RealTerm.neg, L_neg] using
      L_small (b := b) (neg_nonneg.mpr h)

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

theorem log_two_false :
    69 ⋆ₗ 1 < 100 ⋆ₗ L false 2 ∧ 100 ⋆ₗ L false 2 < 70 ⋆ₗ 1 := by
  simp [RealTerm.scale, L_eq, den]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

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
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Secant_Budget
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instFintypeBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instInhabitedBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instSigmaFinitePlaneRadial _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Window.trims_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.mem_retained _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The two costs: integrands and pointwise comparison

This follows t:sat, with the extra input wall W(−T,−1) used to simplify
accounting. Our taper lies inside the band. The conditioning probe bill,
reflected and scaled, thus lies inside the q-adic shell. The available
`depth` on b should cover both this bill and a secant `gain` on the aperture.
We put the gain in only on the inner band. There the output probe, when
scaled to c(1+σ), can get its full depth transmitted to b by transferred
depth for o−b. Later we will compare costs in order to charge for this
transmission.

Pointwise on the shell:

```
  completion deficit + reflected bill + gain ≤ major
```

where `major` is homogeneous, with angular integral close to that of
the mirror integrand (r−s on 0 < s < r). Thus, combined with a mirror
lower bound on the copy cost, this should require payment for (almost)
the integral of the gain.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant

variable {q : ℕ} (p : Params q)

/-!
## The horizontal probing profile

We taper ψ to zero *inside* the trim budget, both on the conditioning probe
and on the output probe. In particular the conditioning probe is supported
on the exact horizontal band [1,q].
-/

section

lemma kpos : (0 : ℝ) < p.k := Nat.cast_pos.mpr p.k_pos

include p in
lemma qtwo : (2 : ℝ) ≤ q := by exact_mod_cast p.q_ge

include p in
lemma qone : (1 : ℝ) ≤ q := le_trans (by norm_num) (qtwo p)

variable {a s : ℝ}

lemma taper_nonneg : 0 ≤ taper p a s := le_max_right _ _

lemma taper_pos (h : 0 < taper p a s) :
    1 + a < s ∧ s < q - a ∧ taper p a s ≤ p.psi s := by
  have ht := (lt_max_iff.mp h).resolve_right (lt_irrefl _)
  have hm := pos_of_mul_pos_right (lt_min_iff.mp ht).2 (pow_nonneg p.B_pos.le _)
  exact ⟨sub_pos.mp (lt_min_iff.mp hm).1, sub_pos.mp (lt_min_iff.mp hm).2,
    (max_eq_left ht.le).le.trans (min_le_left _ _)⟩

lemma taper_lipschitz (a : ℝ) :
    LipschitzWith ⟨p.B ^ 4, pow_nonneg p.B_pos.le _⟩ (taper p a) := by
  have left := LipschitzWith.id.sub (.const (1 + a))
  have right := (LipschitzWith.const (q - a)).sub .id
  have edge := (lipschitzWith_smul (p.B ^ 4)).comp (left.min right)
  refine ((p.psi_lipschitz.min edge).max (.const 0)).weaken ?_
  rw [add_zero, zero_add, max_self, mul_one]
  refine max_le (max_le ?_ ?_) bot_le
  · change (1 : ℝ) ≤ p.B ^ 4
    exact one_le_pow₀ (le_trans (by norm_num) p.B_ge)
  · change ‖p.B ^ 4‖ ≤ p.B ^ 4
    rw [Real.norm_of_nonneg (pow_nonneg p.B_pos.le _)]

@[fun_prop] lemma continuous_taper (a : ℝ) : Continuous (taper p a) :=
  (taper_lipschitz p a).continuous

end

/-! ## The conditioning bill -/

/-! ## The shell, available depth and completion deficit -/

/-! ## Elementary facts -/

private lemma B_ge : 1 ≤ p.B := le_trans (by norm_num) p.B_ge

lemma T_ge : 3 ≤ p.T :=
  (le_trans (by norm_num) p.B_ge).trans (le_self_pow₀ (B_ge p) (by decide))

lemma sigma_le : p.sigma ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (B_ge p))

lemma c_le : p.c ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (B_ge p))

lemma beta_nonneg : 0 ≤ beta p := by
  rw [beta, Params.eta, sub_nonneg, ← div_eq_mul_inv, div_le_one (pow_pos p.B_pos _)]
  exact le_trans (by linarith [p.q_bound, qtwo p]) (le_self_pow₀ (B_ge p) (by decide))

lemma beta_le : beta p ≤ 1 :=
  sub_le_self _ (mul_nonneg (by positivity) p.eta_pos.le)

lemma endpoints : 1 + 2 * p.eta ≤ q - 2 * p.eta := by
  have : p.eta ≤ 4⁻¹ := inv_anti₀ (by norm_num)
    (le_trans (le_trans (by norm_num) p.B_ge) (le_self_pow₀ (B_ge p) (by decide)))
  linarith [qtwo p]

variable {P : Plane}

lemma band_subset : band p ⊆ Set.Icc 1 q :=
  Set.Icc_subset_Icc (by linarith [p.eta_pos]) (by linarith [p.eta_pos])

lemma rho_pos (h : P ≠ 0) : 0 < rho p P := by
  suffices 0 < max |P 0| (|P 1| / (p.T + 1)) from div_pos this (kpos p)
  rw [lt_max_iff, abs_pos, div_pos_iff_of_pos_right (by linarith [T_ge p]), abs_pos]
  contrapose! h
  ext i
  fin_cases i
  · exact h.1
  · exact h.2

private lemma rho_eq (hs : 0 ≤ P 0) (hr : 0 ≤ P 1)
    (h : P 1 ≤ P 0 * (p.T + 1)) :
    rho p P = P 0 / p.k := by
  rw [rho, abs_of_nonneg hs, abs_of_nonneg hr,
    max_eq_left ((div_le_iff₀ (by linarith [T_ge p])).mpr h)]

lemma rho_smul (a : ℝ) (ha : 0 ≤ a) (P : Plane) : rho p (a • P) = a * rho p P := by
  simp only [rho, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ha,
    mul_div_assoc, ← mul_max_of_nonneg _ _ ha]

lemma gain_nonneg : 0 ≤ gain p P :=
  Set.indicator_nonneg (fun _ h =>
    mul_nonneg (mul_nonneg (mul_nonneg p.c_pos.le p.sigma_pos.le) (beta_nonneg p))
      h.2.1.le) _

lemma wall_nonneg : 0 ≤ wall p P := le_max_right _ _

lemma reclaim_nonneg : 0 ≤ reclaim p P := le_max_right _ _

lemma reclaim_le : reclaim p P ≤ baseline p P :=
  max_le (sub_le_self _ (le_max_right _ _))
    (mul_nonneg (mul_nonneg p.c_pos.le (kpos p).le) (taper_nonneg p))

private lemma reclaim_pos (h : 0 < reclaim p P) :
    0 < P 0 ∧ P ∈ shell p ∧ reclaim p P ≤ p.c * P 0 - max (P 0 - P 1) 0 := by
  -- Where reclamation is positive, the horizontal coordinate lies in the band.
  have ht := pos_of_mul_pos_right (h.trans_le (reclaim_le p))
    (mul_nonneg p.c_pos.le (kpos p).le)
  obtain ⟨hs₁, hs₂, hle⟩ := taper_pos p ht
  rw [add_zero] at hs₁
  rw [sub_zero] at hs₂
  have ht₀ : 0 < P 0 / p.k := by positivity
  have hs := (div_pos_iff_of_pos_right (kpos p)).mp ht₀
  have hbase : baseline p P ≤ p.c * P 0 := by
    rw [baseline, mul_assoc, mul_comm (p.k : ℝ)]
    exact mul_le_mul_of_nonneg_left
      ((le_div_iff₀ (kpos p)).mp (hle.trans (p.psi_upper ht₀.le))) p.c_pos.le
  -- Also both reflected walls are small, controlling the vertical coordinate.
  have hx := (lt_max_iff.mp h).resolve_right (lt_irrefl _)
  refine ⟨hs, ?_, ?_⟩
  · have hb := hbase.trans (mul_le_of_le_one_left hs.le (c_le p))
    obtain ⟨hlo, hhi⟩ := max_lt_iff.mp (max_lt_iff.mp ((sub_pos.mp hx).trans_le hb)).1
    change rho p P ∈ Set.Icc 1 (q : ℝ)
    rw [rho_eq p hs.le (by linarith only [hlo]) (by linarith only [hhi])]
    exact ⟨hs₁.le, hs₂.le⟩
  · rw [reclaim, max_eq_left hx.le]
    exact sub_le_sub hbase (max_le_max (le_max_left _ _) le_rfl)

lemma reclaim_support : Function.support (reclaim p) ⊆ shell p :=
  fun _ h => (reclaim_pos p (lt_of_le_of_ne (reclaim_nonneg p) (Ne.symm h))).2.1

/-! ## Pointwise comparison -/

lemma reclaim_gain_le : reclaim p P + gain p P ≤ major p P := by
  -- Drop the mirror term of the majorant.
  apply le_max_of_le_right
  by_cases ht : P ∈ target p
  · obtain ⟨hs, hr, -⟩ := ht.2
    have hc := mul_nonneg p.c_pos.le hs.le
    have d : max (P 0 - P 1) 0 = 0 := max_eq_right (by linarith)
    have hgain : gain p P ≤ p.c * P 0 := by
      rw [gain, Set.indicator_of_mem ht, mul_assoc p.c]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right p.c_pos.le
        ((mul_le_of_le_one_left (beta_nonneg p) (sigma_le p)).trans (beta_le p))) hs.le
    apply le_max_of_le_left
    rcases le_or_gt (reclaim p P) 0 with h | h
    · linarith
    · linarith [(reclaim_pos p h).2.2]
  · rw [gain, Set.indicator_of_notMem ht, add_zero]
    rcases le_or_gt (reclaim p P) 0 with h | h
    · exact le_max_of_le_right h
    obtain ⟨hs, -, hb⟩ := reclaim_pos p h
    apply le_max_of_le_left
    linarith [mul_nonneg p.c_pos.le hs.le]

lemma deficit_le (P : Plane) : deficit p P ≤ major p P - (reclaim p P + gain p P) := by
  refine max_le ?_ (sub_nonneg.mpr (reclaim_gain_le p))
  rw [depth, add_assoc, ← sub_sub]
  exact sub_le_sub (le_max_left _ _) le_rfl

/-! ## Pieces for certifying the depth -/

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Secant_Accounting
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instFintypeBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instInhabitedBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Window.trims_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.mem_retained _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integration for the two-cost comparison

We change variables (vertical reflection and scaling) so that the
conditioning cost cancels against part of the saving on the
completion side, and integrate a homogeneous majorant for their
sum plus the gain. This implements the crucial D₀ cancellation in
the manuscript without needing a symbol for D₀.

Use the two-cost comparison to get a lower bound for E(c(1+σ)). An affine
line which goes through this bound and the upper bound for E(c) also gives
a lower bound further right, by convexity.
-/

noncomputable section

open MeasureTheory OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant

variable {q : ℕ} (p : Params q)

/-!
## Majorant estimate

The majorant only needs two errors relative to mirror data, near the
vertical and the diagonal. The latter costs O(c²): this precision is
possible because the excess here is itself O(c).
-/

private lemma continuous_major : Continuous (major p) := by
  unfold major wall
  fun_prop

private lemma major_smul (r : ℝ) (hr : 0 < r) (P : Plane) :
    major p (r • P) = r * major p P := by
  simp only [major, wall, PiLp.smul_apply, smul_eq_mul,
    mul_max_of_nonneg _ _ hr.le, mul_sub, mul_zero]
  rw [mul_left_comm (-p.W), mul_left_comm (2 * p.c)]

private lemma strip_est {P : Plane} (hP : ‖P‖ = 1) :
    major p P ≤ mirrorTerm P + ((vert p).indicator (fun _ => 2) P +
      (diag p).indicator (fun _ => 2 * p.c) P) := by
  have hs := abs_le.mp ((P.norm_apply_le 0).trans_eq hP)
  have hr := abs_le.mp ((P.norm_apply_le 1).trans_eq hP)
  have hm : 0 ≤ mirrorTerm P :=
    Set.indicator_nonneg (fun _ h => sub_nonneg.mpr h.2.le) _
  have hm' (h : 0 < P 0) : P 1 - P 0 ≤ mirrorTerm P := by
    rcases le_or_gt (P 1) (P 0) with e | e
    · exact le_trans (sub_nonpos.mpr e) hm
    · rw [mirrorTerm, Set.indicator_of_mem (show P ∈ cone from ⟨h, e⟩)]
  have hc : 0 ≤ 2 * p.c := by have := p.c_pos; positivity
  have hv : 0 ≤ (vert p).indicator (fun _ => (2 : ℝ)) P :=
    Set.indicator_nonneg (fun _ _ => by norm_num) _
  have hd : 0 ≤ (diag p).indicator (fun _ => 2 * p.c) P :=
    Set.indicator_nonneg (fun _ _ => hc) _
  refine max_le ?_ (max_le ?_ (add_nonneg hm (add_nonneg hv hd)))
  · -- Exceeding mirror with the first term forces the vertical strip.
    rcases le_or_gt (P 1 - P 0 - wall p P) (mirrorTerm P) with h | h
    · exact h.trans (le_add_of_nonneg_right (add_nonneg hv hd))
    have hw := wall_nonneg p (P := P)
    have hx : P ∈ vert p := by
      have hn : P 0 ≤ 0 := le_of_not_gt fun he =>
        h.not_ge ((sub_le_self _ hw).trans (hm' he))
      rw [vert, Set.mem_ofPred, abs_of_nonpos hn, le_div_iff₀ p.W_pos]
      have : -p.W * P 0 ≤ wall p P := le_max_left _ _
      linarith only [this, h, hm, hr.2, hs.1]
    rw [Set.indicator_of_mem hx]
    linarith only [hm, hr.2, hs.1, hw, hd]
  · -- Likewise for the diagonal.
    rcases le_or_gt (2 * p.c * P 0 - max (P 0 - P 1) 0) (mirrorTerm P) with h | h
    · exact h.trans (le_add_of_nonneg_right (add_nonneg hv hd))
    have hn := le_max_right (P 0 - P 1) 0
    have hb := mul_le_of_le_one_right hc hs.2
    have hx : P ∈ diag p := by
      have hs0 : 0 < P 0 := pos_of_mul_pos_right (by linarith only [h, hm, hn]) hc
      rw [diag, Set.mem_ofPred]
      exact abs_le.mpr ⟨by linarith only [h, hb, hn, hm' hs0],
        by linarith only [h, hb, hm, le_max_left (P 0 - P 1) 0]⟩
    rw [Set.indicator_of_mem hx]
    linarith only [hm, hb, hn, hv]

private lemma major_est :
    (∫ P, major p P ∂angular) ≤ coneIntegral + (16 / p.W + 16 * p.c ^ 2) := by
  have mv : MeasurableSet (vert p) := measurableSet_le (by fun_prop) measurable_const
  have md : MeasurableSet (diag p) := measurableSet_le (by fun_prop) measurable_const
  have mc : MeasurableSet cone := (measurableSet_lt measurable_const (by fun_prop)).inter
    (measurableSet_lt (by fun_prop) (by fun_prop))
  have im : Integrable mirrorTerm angular :=
    (Continuous.integrable_angular (by fun_prop)).indicator mc
  have iv := (integrable_const (μ := angular) (2 : ℝ)).indicator mv
  have idg := (integrable_const (μ := angular) (2 * p.c)).indicator md
  refine (integral_mono_ae (continuous_major p).integrable_angular
    (im.add (iv.add idg)) (ae_norm_angular.mono fun _ h => strip_est p h)).trans ?_
  rw [integral_add' im (iv.add idg), integral_add' iv idg, mirrorTerm,
    integral_indicator mc, integral_indicator mv, integral_indicator md,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
  refine add_le_add le_rfl (add_le_add ?_ ?_)
  · have hw := p.W_pos
    have : angular.real (vert p) ≤ 4 * (2 / p.W) := by
      simpa [vert] using angular_real_strip_le (v := axis) (by simp)
        (a := 2 / p.W) (by positivity)
    rw [div_eq_mul_inv] at this ⊢
    linarith only [this]
  · have hc : 0 ≤ 2 * p.c := by have := p.c_pos; positivity
    have : angular.real (diag p) ≤ 4 * (2 * p.c) := by
      let v : Plane := !₂[1, -1]
      have hv : 1 ≤ ‖v‖ := by simpa [v] using v.norm_apply_le 0
      simpa [diag, plane_inner, v, sub_eq_add_neg] using angular_real_strip_le hv hc
    linarith only [mul_le_mul_of_nonneg_right this hc]

/-! ## Cancellation and gain -/

private lemma measurable_reclaim : Measurable (reclaim p) := by
  apply Continuous.measurable
  unfold reclaim baseline
  fun_prop

private lemma continuous_rho : Continuous (rho p) := by
  unfold rho
  fun_prop

open Reflection.Mirror in
private lemma cancellation :
    (∫ P in shell p, reclaim p P ∂radial) = ∫ P, bill p P ∂radial := by
  have h := kpos p
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun P hn =>
    by_contradiction fun ne => hn (reclaim_support p ne)),
    ← integral_rescale_radial (bill p) h, ← integral_comp_radial
      (fun x => p.k * bill p ((p.k : ℝ)⁻¹ • x)) reflY]
  refine integral_congr_ae (.of_forall fun P => ?_)
  simp only [bill, seed, yWall, PiLp.smul_apply, reflY_zero, reflY_one, smul_eq_mul,
    mul_max_of_nonneg _ _ h.le, mul_sub, mul_add, mul_zero, mul_inv_cancel_left₀ h.ne']
  rw [mul_left_comm (p.k : ℝ) (-p.T), mul_inv_cancel_left₀ h.ne',
    reclaim, baseline, div_eq_inv_mul, mul_comm p.c (p.k : ℝ), mul_assoc,
    neg_mul, sub_neg_eq_add, add_comm (-(p.T * _))]
  simp only [sub_eq_add_neg]

private lemma rho_zero {P : Plane} (h : rho p P ≤ 0) : P = 0 :=
  by_contradiction fun ne => (rho_pos p ne).not_ge h

private lemma gain_integral :
    IntegrableOn (gain p) (shell p) radial ∧
    (∫ P in shell p, gain p P ∂radial) = p.c * p.sigma * (apertureMass * slope p) := by
  have ma := measurableSet_aperture
  let f := aperture.indicator (fun P => p.c * p.sigma * beta p * P 0)
  have gain_eq : gain p = (rho p ⁻¹' band p).indicator f :=
    (Set.indicator_indicator ..).symm
  have mf : Measurable f := .indicator (by fun_prop) ma
  have ii : Integrable f angular :=
    (Continuous.integrable_angular (by fun_prop)).indicator ma
  have hh (r : ℝ) (hr : 0 < r) (P : Plane) : f (r • P) = r * f P := by
    classical
    have hap : r • P ∈ aperture ↔ P ∈ aperture := by
      simp only [aperture, Set.mem_ofPred, PiLp.smul_apply, smul_eq_mul]
      rw [mul_pos_iff_of_pos_left hr, mul_left_comm 2, mul_left_comm 3,
        mul_le_mul_iff_right₀ hr, mul_le_mul_iff_right₀ hr]
    simp [f, Set.indicator_apply, hap, mul_ite, mul_left_comm r]
  have hz (P : Plane) (h : rho p P ≤ 0) : f P = 0 := by
    rw [rho_zero p h]
    exact Set.indicator_of_notMem (fun h => (lt_irrefl 0) h.1) _
  have ms : MeasurableSet (rho p ⁻¹' band p) := (continuous_rho p).measurable measurableSet_Icc
  obtain ⟨hi, he⟩ := shell_integral_of_integrable (by linarith [p.eta_pos]) (endpoints p)
    (continuous_rho p).measurable mf ii (fun r hr => rho_smul p r hr.le) hh hz
  rw [gain_eq]
  constructor
  · exact ((integrable_indicator_iff ms).mpr hi).integrableOn
  · rw [setIntegral_indicator ms, shell, Set.inter_eq_right.mpr
      (Set.preimage_mono (band_subset p)), band, he]
    unfold f slope apertureMass
    rw [integral_indicator ma, integral_const_mul]
    ring

/-! ## Combining -/

private lemma account :
    finish p ≤ Real.log q * (coneIntegral + (16 / p.W + 16 * p.c ^ 2)) -
      (charge p + p.c * p.sigma * (apertureMass * slope p)) := by
  have hz (P : Plane) (h : rho p P ≤ 0) : major p P = 0 := by
    rw [rho_zero p h]
    simp [major, wall]
  obtain ⟨im, hm⟩ := shell_integral zero_lt_one (qone p)
    (continuous_rho p) (continuous_major p) (fun r hr => rho_smul p r hr.le) (major_smul p) hz
  change Integrable (major p) (radial.restrict (shell p)) at im
  obtain ⟨ig, hg⟩ := gain_integral p
  have ir : Integrable (reclaim p) (radial.restrict (shell p)) :=
    im.mono_nonneg (measurable_reclaim p).aestronglyMeasurable
      (.of_forall fun _ => reclaim_nonneg p)
      (.of_forall fun _ => (le_add_of_nonneg_right (gain_nonneg p)).trans (reclaim_gain_le p))
  refine (integral_mono_of_nonneg (.of_forall fun _ => le_max_right _ _)
    (im.sub (ir.add ig)) (.of_forall (deficit_le p))).trans ?_
  rw [integral_sub' im (ir.add ig), integral_add' ir ig, cancellation p, hg, shell, hm,
    Real.log_one, sub_zero]
  exact sub_le_sub (mul_le_mul_of_nonneg_left (major_est p) (Real.log_nonneg (qone p))) le_rfl

/-! ## Price secant -/

private theorem ec73359_12287_1_2 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B_ge q p

private theorem ec73359_12287_1_25 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec73359_12287_1_7 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12287_1_7 q p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12287_1_7 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec73359_12287_1_7 q p))) (And (@LT.lt Real Real.instLT (ec73359_12287_1_7 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec73359_12287_1_7 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12287_1_7 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec73359_12287_1_7 q p))) (@LE.le Real Real.instLE (ec73359_12287_1_7 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec73359_12287_1_7 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec73359_12287_1_7 q p)

private theorem ec73359_12287_1_35 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec73359_12287_1_39 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec73359_12287_1_7 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12287_1_7 q p))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec73359_12287_1_25 q p).1

private theorem ec73359_12287_1_58 :
    ∀ (q : Nat), @Eq Real (ec73359_12287_1_49 q) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12287_1_49 q) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (q : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec73359_12287_1_49 q)

private theorem ec73359_12287_1_70 :
    ∀ (q : Nat) (a b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12287_1_49 q) a) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12287_1_49 q) c) :=
  fun (q : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec73359_12287_1_49 q)

private theorem ec73359_12287_1_76 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 625) (nat_lit 4) (nat_lit 5) (@Eq.refl Bool Bool.true)

private theorem ec73359_12287_1_95 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec73359_12287_1_30) (@Nat.cast Real Real.instNatCast q) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec73359_12287_1_30 q (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.q_ge q p)

private theorem ec73359_12287_1_112 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)

private theorem ec73359_12287_1_114 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)).1

private theorem ec73359_12287_1_119 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12287_1_7 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec73359_12287_1_7 q p) ec73359_12287_1_30)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec73359_12287_1_7 q p) ec73359_12287_1_30)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec73359_12287_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12287_1_7 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12287_1_7 q p) → @LE.le Real Real.instLE (ec73359_12287_1_7 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec73359_12287_1_7 q p) ec73359_12287_1_30) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec73359_12287_1_7 q p) ec73359_12287_1_30 (@Eq.refl Bool Bool.true)).2

private theorem ec73359_12287_1_121 :
    ∀ (q : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12287_1_18 q) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec73359_12287_1_18 q) ec73359_12287_1_30)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec73359_12287_1_18 q) ec73359_12287_1_30)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec73359_12287_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12287_1_18 q)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12287_1_18 q) → @LE.le Real Real.instLE (ec73359_12287_1_18 q) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec73359_12287_1_18 q) ec73359_12287_1_30) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec73359_12287_1_18 q) ec73359_12287_1_30 (@Eq.refl Bool Bool.true)).2

private theorem ec73359_12287_1_122 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec73359_12287_1_7 q p) ec73359_12287_1_30)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec73359_12287_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12287_1_7 q p))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec73359_12287_1_119 q p).2.1

private theorem ec73359_12287_1_154 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec73359_12287_1_145 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12287_1_145 q p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12287_1_145 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec73359_12287_1_145 q p))) (And (@LT.lt Real Real.instLT (ec73359_12287_1_145 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec73359_12287_1_145 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12287_1_145 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec73359_12287_1_145 q p))) (@LE.le Real Real.instLE (ec73359_12287_1_145 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec73359_12287_1_145 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec73359_12287_1_145 q p)

private theorem ec73359_12287_1_157 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec73359_12287_1_145 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12287_1_145 q p))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec73359_12287_1_154 q p).1

private theorem ec73359_12287_1_169 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec73359_12287_1_166 q p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12287_1_166 q p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec73359_12287_1_166 q p)

private theorem ec73359_12287_1_193 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec73359_12287_1_136 ec73359_12287_1_31) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec73359_12287_1_31) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec73359_12287_1_31) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec73359_12287_1_136 ec73359_12287_1_31 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

private theorem ec73359_12287_1_202 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12287_1_49 q) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12287_1_166 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12287_1_49 q) (ec73359_12287_1_166 q p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12287_1_49 q) → @LT.lt Real Real.instLT (ec73359_12287_1_166 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12287_1_49 q) (ec73359_12287_1_166 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec73359_12287_1_49 q) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12287_1_166 q p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12287_1_49 q) (ec73359_12287_1_166 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec73359_12287_1_49 q) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec73359_12287_1_166 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12287_1_49 q) (ec73359_12287_1_166 q p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12287_1_49 q) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12287_1_166 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12287_1_49 q) (ec73359_12287_1_166 q p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12287_1_49 q) → @LE.le Real Real.instLE (ec73359_12287_1_166 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12287_1_49 q) (ec73359_12287_1_166 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec73359_12287_1_49 q) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12287_1_166 q p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12287_1_49 q) (ec73359_12287_1_166 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec73359_12287_1_49 q) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec73359_12287_1_166 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12287_1_49 q) (ec73359_12287_1_166 q p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12287_1_49 q) → @LE.le Real Real.instLE (ec73359_12287_1_49 q) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12287_1_49 q) (ec73359_12287_1_166 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12287_1_166 q p) → @LE.le Real Real.instLE (ec73359_12287_1_166 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12287_1_49 q) (ec73359_12287_1_166 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12287_1_49 q) (ec73359_12287_1_166 q p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12287_1_49 q) (ec73359_12287_1_166 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12287_1_49 q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12287_1_166 q p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12287_1_49 q) (ec73359_12287_1_166 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12287_1_49 q) (ec73359_12287_1_166 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12287_1_49 q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12287_1_166 q p)))))))))))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec73359_12287_1_49 q) (ec73359_12287_1_166 q p)

private theorem ec73359_12287_1_206 :
    ∀ (q : Nat), @Eq Real (ec73359_12287_1_198 q) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12287_1_198 q) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (q : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec73359_12287_1_198 q)

private theorem ec73359_12287_1_233 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (ec73359_12287_1_224 q p)) (ec73359_12287_1_224 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec73359_12287_1_224 q p)

private theorem ec73359_12287_1_245 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73359_12287_1_34 ec73359_12287_1_221 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec73359_12287_1_34 ec73359_12287_1_221) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12287_1_34 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec73359_12287_1_34 ec73359_12287_1_221

private theorem ec73359_12287_1_246 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73359_12287_1_34 ec73359_12287_1_221 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec73359_12287_1_34 ec73359_12287_1_221) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12287_1_34 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec73359_12287_1_34 ec73359_12287_1_221

private theorem ec73359_12287_1_248 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73359_12287_1_34 ec73359_12287_1_221 ec73359_12287_1_34 ec73359_12287_1_221 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec73359_12287_1_34 ec73359_12287_1_221

private theorem ec73359_12287_1_249 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12287_1_222 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12287_1_18 q) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12287_1_222 q p) (ec73359_12287_1_18 q))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12287_1_222 q p) → @LT.lt Real Real.instLT (ec73359_12287_1_18 q) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12287_1_222 q p) (ec73359_12287_1_18 q)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec73359_12287_1_222 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12287_1_18 q) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12287_1_222 q p) (ec73359_12287_1_18 q)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec73359_12287_1_222 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec73359_12287_1_18 q) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12287_1_222 q p) (ec73359_12287_1_18 q))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12287_1_222 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12287_1_18 q) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12287_1_222 q p) (ec73359_12287_1_18 q))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12287_1_222 q p) → @LE.le Real Real.instLE (ec73359_12287_1_18 q) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12287_1_222 q p) (ec73359_12287_1_18 q)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec73359_12287_1_222 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12287_1_18 q) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12287_1_222 q p) (ec73359_12287_1_18 q)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec73359_12287_1_222 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec73359_12287_1_18 q) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12287_1_222 q p) (ec73359_12287_1_18 q))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12287_1_222 q p) → @LE.le Real Real.instLE (ec73359_12287_1_222 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12287_1_222 q p) (ec73359_12287_1_18 q)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_12287_1_18 q) → @LE.le Real Real.instLE (ec73359_12287_1_18 q) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12287_1_222 q p) (ec73359_12287_1_18 q)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12287_1_222 q p) (ec73359_12287_1_18 q)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12287_1_222 q p) (ec73359_12287_1_18 q))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12287_1_222 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12287_1_18 q)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12287_1_222 q p) (ec73359_12287_1_18 q)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12287_1_222 q p) (ec73359_12287_1_18 q))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12287_1_222 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12287_1_18 q)))))))))))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec73359_12287_1_222 q p) (ec73359_12287_1_18 q)

private theorem ec73359_12287_1_255 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec73359_12287_1_32 ec73359_12287_1_228 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec73359_12287_1_32 ec73359_12287_1_228) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12287_1_32 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 676) ec73359_12287_1_32 ec73359_12287_1_228

private theorem ec73359_12287_1_257 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec73359_12287_1_32 ec73359_12287_1_228 ec73359_12287_1_32 ec73359_12287_1_228 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 676) ec73359_12287_1_32 ec73359_12287_1_228

private theorem ec73359_12287_1_258 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec73359_12287_1_32 ec73359_12287_1_228 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec73359_12287_1_32 ec73359_12287_1_228) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12287_1_32 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 676) ec73359_12287_1_32 ec73359_12287_1_228

private theorem ec73359_12287_1_262 :
    ∀ (q : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec73359_12287_1_134 (ec73359_12287_1_151 q)) (ec73359_12287_1_151 q) Bool.false (nat_lit 1000) (nat_lit 1) :=
  fun (q : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec73359_12287_1_134 (ec73359_12287_1_151 q) Bool.false (nat_lit 1000) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000))

private theorem ec73359_12287_1_302 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12287_1_50 q p) ec73359_12287_1_155) (ec73359_12287_1_50 q p) Bool.false (nat_lit 1) (nat_lit 4) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec73359_12287_1_50 q p) ec73359_12287_1_155 Bool.false (nat_lit 1) (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec73359_12287_1_132 Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 4)))

private theorem ec73359_12287_1_306 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec73359_12287_1_37 (ec73359_12287_1_282 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec73359_12287_1_37 (ec73359_12287_1_282 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12287_1_37 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20) ec73359_12287_1_37 (ec73359_12287_1_282 q p)

private theorem ec73359_12287_1_307 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec73359_12287_1_37 (ec73359_12287_1_282 q p) ec73359_12287_1_37 (ec73359_12287_1_282 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) ec73359_12287_1_37 (ec73359_12287_1_282 q p)

private theorem ec73359_12287_1_310 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec73359_12287_1_37 (ec73359_12287_1_282 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec73359_12287_1_37 (ec73359_12287_1_282 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12287_1_37 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20) ec73359_12287_1_37 (ec73359_12287_1_282 q p)

private theorem ec73359_12287_1_312 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec73359_12287_1_28 ec73359_12287_1_285 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec73359_12287_1_28 ec73359_12287_1_285) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12287_1_28 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40004) ec73359_12287_1_28 ec73359_12287_1_285

private theorem ec73359_12287_1_314 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec73359_12287_1_28 ec73359_12287_1_285 ec73359_12287_1_28 ec73359_12287_1_285 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40004) ec73359_12287_1_28 ec73359_12287_1_285

private theorem ec73359_12287_1_315 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec73359_12287_1_28 ec73359_12287_1_285 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec73359_12287_1_28 ec73359_12287_1_285) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12287_1_28 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40004) ec73359_12287_1_28 ec73359_12287_1_285

private theorem ec73359_12287_1_339 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec73359_12287_1_225) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec73359_12287_1_225 Bool.false (nat_lit 10000) (nat_lit 1) ec73359_12287_1_193

private theorem ec73359_12287_1_373 :
    ∀ (q d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec73359_12287_1_27 (ec73359_12287_1_356 q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec73359_12287_1_27 (ec73359_12287_1_356 q)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12287_1_27 d) :=
  fun (q : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4004) ec73359_12287_1_27 (ec73359_12287_1_356 q)

private theorem ec73359_12287_1_376 :
    ∀ (q d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec73359_12287_1_27 (ec73359_12287_1_356 q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec73359_12287_1_27 (ec73359_12287_1_356 q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12287_1_27 d) :=
  fun (q : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4004) ec73359_12287_1_27 (ec73359_12287_1_356 q)

private theorem ec73359_12287_1_377 :
    ∀ (q : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec73359_12287_1_27 (ec73359_12287_1_356 q) ec73359_12287_1_27 (ec73359_12287_1_356 q) :=
  fun (q : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4004) ec73359_12287_1_27 (ec73359_12287_1_356 q)

private theorem ec73359_12287_1_398 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 3) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec73359_12287_1_219 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec73359_12287_1_50 q p))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec73359_12287_1_219 q p) (ec73359_12287_1_50 q p) Bool.false (nat_lit 1) (nat_lit 3) (ec73359_12287_1_302 q p)

private theorem ec73359_12287_1_406 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73359_12287_1_34 ec73359_12287_1_221 ec73359_12287_1_12 ec73359_12287_1_104 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec73359_12287_1_34 ec73359_12287_1_221 ec73359_12287_1_12 ec73359_12287_1_139 ec73359_12287_1_104 ec73359_12287_1_248

private theorem ec73359_12287_1_411 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec73359_12287_1_32 ec73359_12287_1_228 ec73359_12287_1_4 ec73359_12287_1_102 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 676) ec73359_12287_1_32 ec73359_12287_1_228 ec73359_12287_1_4 ec73359_12287_1_146 ec73359_12287_1_102 ec73359_12287_1_257

private theorem ec73359_12287_1_442 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec73359_12287_1_37 (ec73359_12287_1_282 q p) ec73359_12287_1_11 (ec73359_12287_1_239 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20) ec73359_12287_1_37 (ec73359_12287_1_282 q p) ec73359_12287_1_11 (ec73359_12287_1_50 q p) (ec73359_12287_1_239 q p) (ec73359_12287_1_307 q p)

private theorem ec73359_12287_1_445 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec73359_12287_1_28 ec73359_12287_1_285 ec73359_12287_1_8 ec73359_12287_1_103 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40004) ec73359_12287_1_28 ec73359_12287_1_285 ec73359_12287_1_8 ec73359_12287_1_225 ec73359_12287_1_103 ec73359_12287_1_314

private theorem ec73359_12287_1_480 :
    ∀ (q : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec73359_12287_1_27 (ec73359_12287_1_356 q) ec73359_12287_1_14 (ec73359_12287_1_286 q) :=
  fun (q : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4004) ec73359_12287_1_27 (ec73359_12287_1_356 q) ec73359_12287_1_14 (ec73359_12287_1_151 q) (ec73359_12287_1_286 q) (ec73359_12287_1_377 q)

private theorem ec73359_12287_1_488 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 430276) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 430276) ec73359_12287_1_162 (ec73359_12287_1_484 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 430276) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 430276) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 430276) ec73359_12287_1_162 (ec73359_12287_1_484 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 430276) ec73359_12287_1_162 (ec73359_12287_1_484 q p)

private theorem ec73359_12287_1_489 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 430276) ec73359_12287_1_162 (ec73359_12287_1_484 q p) ec73359_12287_1_162 (ec73359_12287_1_484 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 430276) ec73359_12287_1_162 (ec73359_12287_1_484 q p)

private theorem ec73359_12287_1_491 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 430276) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 430276) ec73359_12287_1_162 (ec73359_12287_1_484 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 430276) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 430276) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 430276) ec73359_12287_1_162 (ec73359_12287_1_484 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12287_1_162 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 430276) ec73359_12287_1_162 (ec73359_12287_1_484 q p)

private theorem ec73359_12287_1_492 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 430276) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 430276) ec73359_12287_1_162 (ec73359_12287_1_484 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 430276) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 430276) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 430276) ec73359_12287_1_162 (ec73359_12287_1_484 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12287_1_162 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 430276) ec73359_12287_1_162 (ec73359_12287_1_484 q p)

private theorem ec73359_12287_1_493 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_490 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_490 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_490 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec73359_12287_1_490 q p)

private theorem ec73359_12287_1_494 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_490 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_490 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec73359_12287_1_490 q p)

private theorem ec73359_12287_1_495 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_490 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_490 q p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_490 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec73359_12287_1_490 q p)

private theorem ec73359_12287_1_496 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_490 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_490 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec73359_12287_1_490 q p)

private theorem ec73359_12287_1_497 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_490 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_490 q p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_490 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec73359_12287_1_490 q p)

private theorem ec73359_12287_1_498 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_490 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_490 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec73359_12287_1_490 q p)

private theorem ec73359_12287_1_499 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_490 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_490 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_490 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec73359_12287_1_490 q p)

private theorem ec73359_12287_1_508 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_490 q p) ec73359_12287_1_146 ec73359_12287_1_199 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_490 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec73359_12287_1_146) (Nat.mul n ec73359_12287_1_199) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_498 q p ec73359_12287_1_146 ec73359_12287_1_199

private theorem ec73359_12287_1_520 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 980) ec73359_12287_1_127 (ec73359_12287_1_517 q p) ec73359_12287_1_127 (ec73359_12287_1_517 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 980) ec73359_12287_1_127 (ec73359_12287_1_517 q p)

private theorem ec73359_12287_1_522 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 980) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 980) ec73359_12287_1_127 (ec73359_12287_1_517 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 980) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 980) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 980) ec73359_12287_1_127 (ec73359_12287_1_517 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12287_1_127 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 980) ec73359_12287_1_127 (ec73359_12287_1_517 q p)

private theorem ec73359_12287_1_523 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 980) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 980) ec73359_12287_1_127 (ec73359_12287_1_517 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 980) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 980) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 980) ec73359_12287_1_127 (ec73359_12287_1_517 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 980) ec73359_12287_1_127 (ec73359_12287_1_517 q p)

private theorem ec73359_12287_1_524 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 980) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 980) ec73359_12287_1_127 (ec73359_12287_1_517 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 980) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 980) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 980) ec73359_12287_1_127 (ec73359_12287_1_517 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12287_1_127 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 980) ec73359_12287_1_127 (ec73359_12287_1_517 q p)

private theorem ec73359_12287_1_525 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_521 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_521 q p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_521 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec73359_12287_1_521 q p)

private theorem ec73359_12287_1_526 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_521 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_521 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec73359_12287_1_521 q p)

private theorem ec73359_12287_1_527 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_521 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_521 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec73359_12287_1_521 q p)

private theorem ec73359_12287_1_528 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_521 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_521 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_521 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec73359_12287_1_521 q p)

private theorem ec73359_12287_1_529 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_521 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_521 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_521 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec73359_12287_1_521 q p)

private theorem ec73359_12287_1_530 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_521 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_521 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec73359_12287_1_521 q p)

private theorem ec73359_12287_1_546 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 430276) ec73359_12287_1_162 (ec73359_12287_1_484 q p) ec73359_12287_1_153 (ec73359_12287_1_482 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_488 q p ec73359_12287_1_153 ec73359_12287_1_20 (ec73359_12287_1_482 q p) (ec73359_12287_1_489 q p)

private theorem ec73359_12287_1_553 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73359_12287_1_139 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec73359_12287_1_34 ec73359_12287_1_221 (Nat.add ec73359_12287_1_113 ec73359_12287_1_142) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73359_12287_1_139 (nat_lit 0) (ec73359_12287_1_57 ec73359_12287_1_12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec73359_12287_1_247) (ec73359_12287_1_245 ec73359_12287_1_12 ec73359_12287_1_139 ec73359_12287_1_104 ec73359_12287_1_248) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec73359_12287_1_247 ec73359_12287_1_113 ec73359_12287_1_142 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec73359_12287_1_247 ec73359_12287_1_78 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec73359_12287_1_247 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73359_12287_1_46 (nat_lit 0) ec73359_12287_1_67 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec73359_12287_1_247) (ec73359_12287_1_246 (nat_lit 1) ec73359_12287_1_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec73359_12287_1_406) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec73359_12287_1_247 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec73359_12287_1_46) ec73359_12287_1_139 ec73359_12287_1_82 ec73359_12287_1_84 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec73359_12287_1_247 ec73359_12287_1_46 ec73359_12287_1_68 (nat_lit 2) (ec73359_12287_1_245 (nat_lit 1) ec73359_12287_1_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec73359_12287_1_406)) (ec73359_12287_1_246 ec73359_12287_1_12 ec73359_12287_1_139 ec73359_12287_1_104 ec73359_12287_1_248) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec73359_12287_1_139 ec73359_12287_1_46 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))

private theorem ec73359_12287_1_555 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15484204) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15484204) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15484204) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12287_1_266 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p)

private theorem ec73359_12287_1_556 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15484204) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15484204) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15484204) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p)

private theorem ec73359_12287_1_557 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15484204) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15484204) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15484204) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12287_1_266 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p)

private theorem ec73359_12287_1_558 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p) ec73359_12287_1_266 (ec73359_12287_1_550 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p)

private theorem ec73359_12287_1_559 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec73359_12287_1_554 q p)

private theorem ec73359_12287_1_560 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec73359_12287_1_554 q p)

private theorem ec73359_12287_1_561 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec73359_12287_1_554 q p)

private theorem ec73359_12287_1_562 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec73359_12287_1_554 q p)

private theorem ec73359_12287_1_563 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec73359_12287_1_554 q p)

private theorem ec73359_12287_1_564 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec73359_12287_1_554 q p)

private theorem ec73359_12287_1_565 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec73359_12287_1_554 q p)

private theorem ec73359_12287_1_566 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec73359_12287_1_554 q p)

private theorem ec73359_12287_1_567 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec73359_12287_1_554 q p)

private theorem ec73359_12287_1_568 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec73359_12287_1_554 q p)

private theorem ec73359_12287_1_569 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec73359_12287_1_554 q p)

private theorem ec73359_12287_1_570 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73359_12287_1_18 q) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73359_12287_1_139 (ec73359_12287_1_18 q) ec73359_12287_1_553 (ec73359_12287_1_95 q p)

private theorem ec73359_12287_1_571 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec73359_12287_1_18 q) ec73359_12287_1_30) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec73359_12287_1_121 q).1 (ec73359_12287_1_570 q p)

private theorem ec73359_12287_1_572 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) ec73359_12287_1_146 ec73359_12287_1_290 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec73359_12287_1_146) (Nat.mul n ec73359_12287_1_290) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_565 q p ec73359_12287_1_146 ec73359_12287_1_290

private theorem ec73359_12287_1_573 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_12287_1_21) ec73359_12287_1_361 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec73359_12287_1_21)) (Nat.mul n ec73359_12287_1_361) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_568 q p ec73359_12287_1_21 ec73359_12287_1_361

private theorem ec73359_12287_1_574 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_12287_1_22) ec73359_12287_1_386 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec73359_12287_1_22)) (Nat.mul n ec73359_12287_1_386) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_568 q p ec73359_12287_1_22 ec73359_12287_1_386

private theorem ec73359_12287_1_575 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 430276) ec73359_12287_1_162 (ec73359_12287_1_484 q p) ec73359_12287_1_140 (ec73359_12287_1_472 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_488 q p ec73359_12287_1_140 (ec73359_12287_1_156 q p) (ec73359_12287_1_472 q p) (ec73359_12287_1_546 q p)

private theorem ec73359_12287_1_576 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73359_12287_1_225 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40004) ec73359_12287_1_28 ec73359_12287_1_285 (Nat.add ec73359_12287_1_109 ec73359_12287_1_143) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73359_12287_1_225 (nat_lit 0) (ec73359_12287_1_41 ec73359_12287_1_8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec73359_12287_1_313) (ec73359_12287_1_315 ec73359_12287_1_8 ec73359_12287_1_225 ec73359_12287_1_103 ec73359_12287_1_314) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec73359_12287_1_313 ec73359_12287_1_109 ec73359_12287_1_143 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec73359_12287_1_313 ec73359_12287_1_94 Bool.true (nat_lit 9999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec73359_12287_1_313 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73359_12287_1_46 (nat_lit 0) ec73359_12287_1_71 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec73359_12287_1_313) (ec73359_12287_1_312 (nat_lit 1) ec73359_12287_1_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec73359_12287_1_445) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec73359_12287_1_313 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) ec73359_12287_1_46) ec73359_12287_1_225 ec73359_12287_1_87 ec73359_12287_1_89 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec73359_12287_1_313 ec73359_12287_1_46 ec73359_12287_1_60 (nat_lit 10000) (ec73359_12287_1_315 (nat_lit 1) ec73359_12287_1_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec73359_12287_1_445)) (ec73359_12287_1_312 ec73359_12287_1_8 ec73359_12287_1_225 ec73359_12287_1_103 ec73359_12287_1_314) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec73359_12287_1_225 ec73359_12287_1_46 Bool.false (nat_lit 10000) (nat_lit 0) ec73359_12287_1_193)))

private theorem ec73359_12287_1_577 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 980) ec73359_12287_1_127 (ec73359_12287_1_517 q p) ec73359_12287_1_125 (ec73359_12287_1_511 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_523 q p ec73359_12287_1_125 (ec73359_12287_1_322 q p) (ec73359_12287_1_511 q p) (ec73359_12287_1_520 q p)

private theorem ec73359_12287_1_578 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec73359_12287_1_225) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12287_1_7 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec73359_12287_1_225 (ec73359_12287_1_7 q p) (ec73359_12287_1_2 q p) ec73359_12287_1_576

private theorem ec73359_12287_1_579 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73359_12287_1_7 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73359_12287_1_225 (ec73359_12287_1_7 q p) ec73359_12287_1_576 (ec73359_12287_1_2 q p)

private theorem ec73359_12287_1_580 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec73359_12287_1_7 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec73359_12287_1_25 q p).2.1 (ec73359_12287_1_579 q p)

private theorem ec73359_12287_1_581 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec73359_12287_1_145 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec73359_12287_1_154 q p).2.1 ((ec73359_12287_1_119 q p).1 (ec73359_12287_1_579 q p))

private theorem ec73359_12287_1_583 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 430276) ec73359_12287_1_162 (ec73359_12287_1_484 q p) ec73359_12287_1_126 (ec73359_12287_1_448 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_488 q p ec73359_12287_1_126 (ec73359_12287_1_174 q p) (ec73359_12287_1_448 q p) (ec73359_12287_1_575 q p)

private theorem ec73359_12287_1_585 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73359_12287_1_49 q) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73359_12287_1_146 (ec73359_12287_1_49 q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 676) ec73359_12287_1_32 ec73359_12287_1_228 (Nat.add ec73359_12287_1_111 ec73359_12287_1_148) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73359_12287_1_146 (nat_lit 0) (ec73359_12287_1_43 ec73359_12287_1_4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec73359_12287_1_256) (ec73359_12287_1_255 ec73359_12287_1_4 ec73359_12287_1_146 ec73359_12287_1_102 ec73359_12287_1_257) (nat_lit 99) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec73359_12287_1_256 ec73359_12287_1_111 ec73359_12287_1_148 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec73359_12287_1_256 ec73359_12287_1_90 Bool.false (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec73359_12287_1_256 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73359_12287_1_46 (nat_lit 0) ec73359_12287_1_59 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec73359_12287_1_256) (ec73359_12287_1_258 (nat_lit 1) ec73359_12287_1_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec73359_12287_1_411) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73359_12287_1_46 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec73359_12287_1_256 ec73359_12287_1_77 ec73359_12287_1_159 ec73359_12287_1_81 ec73359_12287_1_97 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec73359_12287_1_256 ec73359_12287_1_46 ec73359_12287_1_62 (nat_lit 69) (ec73359_12287_1_255 (nat_lit 1) ec73359_12287_1_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec73359_12287_1_411)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec73359_12287_1_256 ec73359_12287_1_146 ec73359_12287_1_86 (nat_lit 100) (ec73359_12287_1_258 ec73359_12287_1_4 ec73359_12287_1_146 ec73359_12287_1_102 ec73359_12287_1_257)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1))) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec73359_12287_1_139 (ec73359_12287_1_18 q) (ec73359_12287_1_95 q p) ec73359_12287_1_553)

private theorem ec73359_12287_1_586 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 430276) ec73359_12287_1_162 (ec73359_12287_1_484 q p) ec73359_12287_1_124 (ec73359_12287_1_435 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_488 q p ec73359_12287_1_124 ec73359_12287_1_22 (ec73359_12287_1_435 q p) (ec73359_12287_1_583 q p)

private theorem ec73359_12287_1_587 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 980) ec73359_12287_1_127 (ec73359_12287_1_517 q p) ec73359_12287_1_116 (ec73359_12287_1_505 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_523 q p ec73359_12287_1_116 (ec73359_12287_1_343 q p) (ec73359_12287_1_505 q p) (ec73359_12287_1_577 q p)

private theorem ec73359_12287_1_588 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 430276) ec73359_12287_1_162 (ec73359_12287_1_484 q p) ec73359_12287_1_115 (ec73359_12287_1_397 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_488 q p ec73359_12287_1_115 ec73359_12287_1_234 (ec73359_12287_1_397 q p) (ec73359_12287_1_586 q p)

private theorem ec73359_12287_1_589 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73359_12287_1_219 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 20) ec73359_12287_1_37 (ec73359_12287_1_282 q p) (Nat.add ec73359_12287_1_98 ec73359_12287_1_135) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73359_12287_1_219 q p) (nat_lit 0) (ec73359_12287_1_45 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec73359_12287_1_309 q p)) (ec73359_12287_1_310 q p (nat_lit 1) (ec73359_12287_1_219 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec73359_12287_1_442 q p)) (nat_lit 3) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec73359_12287_1_309 q p) ec73359_12287_1_98 ec73359_12287_1_135 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec73359_12287_1_309 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73359_12287_1_50 q p) (nat_lit 0) ec73359_12287_1_93 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec73359_12287_1_309 q p)) (ec73359_12287_1_306 q p ec73359_12287_1_11 (ec73359_12287_1_50 q p) (ec73359_12287_1_239 q p) (ec73359_12287_1_307 q p)) (ec73359_12287_1_580 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec73359_12287_1_309 q p) (ec73359_12287_1_50 q p) (ec73359_12287_1_229 q p) ec73359_12287_1_80 ec73359_12287_1_91 (ec73359_12287_1_310 q p ec73359_12287_1_11 (ec73359_12287_1_50 q p) (ec73359_12287_1_239 q p) (ec73359_12287_1_307 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec73359_12287_1_309 q p) (ec73359_12287_1_219 q p) ec73359_12287_1_66 (nat_lit 4) (ec73359_12287_1_306 q p (nat_lit 1) (ec73359_12287_1_219 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec73359_12287_1_442 q p))) (ec73359_12287_1_398 q p)))

private theorem ec73359_12287_1_590 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 430276) ec73359_12287_1_162 (ec73359_12287_1_484 q p) ec73359_12287_1_101 (ec73359_12287_1_363 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_488 q p ec73359_12287_1_101 ec73359_12287_1_23 (ec73359_12287_1_363 q p) (ec73359_12287_1_588 q p)

private theorem ec73359_12287_1_591 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p) ec73359_12287_1_260 (ec73359_12287_1_548 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_556 q p ec73359_12287_1_260 (ec73359_12287_1_156 q p) (ec73359_12287_1_548 q p) (ec73359_12287_1_558 q p)

private theorem ec73359_12287_1_592 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 980) ec73359_12287_1_127 (ec73359_12287_1_517 q p) ec73359_12287_1_107 (ec73359_12287_1_502 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_523 q p ec73359_12287_1_107 (ec73359_12287_1_50 q p) (ec73359_12287_1_502 q p) (ec73359_12287_1_587 q p)

private theorem ec73359_12287_1_593 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 430276) ec73359_12287_1_162 (ec73359_12287_1_484 q p) ec73359_12287_1_88 (ec73359_12287_1_331 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_488 q p ec73359_12287_1_88 ec73359_12287_1_21 (ec73359_12287_1_331 q p) (ec73359_12287_1_590 q p)

private theorem ec73359_12287_1_594 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 430276) ec73359_12287_1_162 (ec73359_12287_1_484 q p)) ec73359_12287_1_146 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12287_1_162 ec73359_12287_1_63) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_492 q p ec73359_12287_1_63 ec73359_12287_1_146 (ec73359_12287_1_223 q p) (ec73359_12287_1_593 q p)

private theorem ec73359_12287_1_595 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 430276) ec73359_12287_1_162 (ec73359_12287_1_484 q p) ec73359_12287_1_63 (ec73359_12287_1_223 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_488 q p ec73359_12287_1_63 ec73359_12287_1_146 (ec73359_12287_1_223 q p) (ec73359_12287_1_593 q p)

private theorem ec73359_12287_1_596 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 430276) ec73359_12287_1_162 (ec73359_12287_1_484 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_12287_1_146) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12287_1_162 ec73359_12287_1_63) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_491 q p ec73359_12287_1_63 ec73359_12287_1_146 (ec73359_12287_1_223 q p) (ec73359_12287_1_593 q p)

private theorem ec73359_12287_1_597 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_12287_1_49 q) (ec73359_12287_1_166 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec73359_12287_1_202 q p).1 (ec73359_12287_1_585 q p) (ec73359_12287_1_581 q p)

private theorem ec73359_12287_1_598 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 980) ec73359_12287_1_127 (ec73359_12287_1_517 q p)) (ec73359_12287_1_424 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12287_1_127 ec73359_12287_1_85) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_524 q p ec73359_12287_1_85 (ec73359_12287_1_424 q p) (ec73359_12287_1_457 q p) (ec73359_12287_1_592 q p)

private theorem ec73359_12287_1_599 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 980) ec73359_12287_1_127 (ec73359_12287_1_517 q p) ec73359_12287_1_85 (ec73359_12287_1_457 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_523 q p ec73359_12287_1_85 (ec73359_12287_1_424 q p) (ec73359_12287_1_457 q p) (ec73359_12287_1_592 q p)

private theorem ec73359_12287_1_600 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 430276) ec73359_12287_1_162 (ec73359_12287_1_484 q p)) (ec73359_12287_1_29 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12287_1_162 ec73359_12287_1_36) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_492 q p ec73359_12287_1_36 (ec73359_12287_1_29 q p) (ec73359_12287_1_172 q p) (ec73359_12287_1_595 q p)

private theorem ec73359_12287_1_601 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 430276) ec73359_12287_1_162 (ec73359_12287_1_484 q p) ec73359_12287_1_36 (ec73359_12287_1_172 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_488 q p ec73359_12287_1_36 (ec73359_12287_1_29 q p) (ec73359_12287_1_172 q p) (ec73359_12287_1_595 q p)

private theorem ec73359_12287_1_602 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 430276) ec73359_12287_1_162 (ec73359_12287_1_484 q p) ec73359_12287_1_10 ec73359_12287_1_105 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_488 q p ec73359_12287_1_10 (ec73359_12287_1_73 q p) ec73359_12287_1_105 (ec73359_12287_1_601 q p)

private theorem ec73359_12287_1_603 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 980) ec73359_12287_1_127 (ec73359_12287_1_517 q p) ec73359_12287_1_69 (ec73359_12287_1_417 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_523 q p ec73359_12287_1_69 (ec73359_12287_1_219 q p) (ec73359_12287_1_417 q p) (ec73359_12287_1_599 q p)

private theorem ec73359_12287_1_604 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p) ec73359_12287_1_251 (ec73359_12287_1_547 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_556 q p ec73359_12287_1_251 (ec73359_12287_1_174 q p) (ec73359_12287_1_547 q p) (ec73359_12287_1_591 q p)

private theorem ec73359_12287_1_605 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 980) ec73359_12287_1_127 (ec73359_12287_1_517 q p) ec73359_12287_1_33 (ec73359_12287_1_399 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_523 q p ec73359_12287_1_33 (ec73359_12287_1_166 q p) (ec73359_12287_1_399 q p) (ec73359_12287_1_603 q p)

private theorem ec73359_12287_1_606 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 980) ec73359_12287_1_127 (ec73359_12287_1_517 q p)) (ec73359_12287_1_166 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12287_1_127 ec73359_12287_1_33) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_524 q p ec73359_12287_1_33 (ec73359_12287_1_166 q p) (ec73359_12287_1_399 q p) (ec73359_12287_1_603 q p)

private theorem ec73359_12287_1_607 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 980) ec73359_12287_1_127 (ec73359_12287_1_517 q p) ec73359_12287_1_6 (ec73359_12287_1_284 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_523 q p ec73359_12287_1_6 (ec73359_12287_1_275 q p) (ec73359_12287_1_284 q p) (ec73359_12287_1_605 q p)

private theorem ec73359_12287_1_608 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_12287_1_22) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12287_1_266 ec73359_12287_1_243) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_555 q p ec73359_12287_1_243 ec73359_12287_1_22 (ec73359_12287_1_545 q p) (ec73359_12287_1_604 q p)

private theorem ec73359_12287_1_609 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p) ec73359_12287_1_243 (ec73359_12287_1_545 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_556 q p ec73359_12287_1_243 ec73359_12287_1_22 (ec73359_12287_1_545 q p) (ec73359_12287_1_604 q p)

private theorem ec73359_12287_1_610 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p) ec73359_12287_1_238 (ec73359_12287_1_544 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_556 q p ec73359_12287_1_238 ec73359_12287_1_19 (ec73359_12287_1_544 q p) (ec73359_12287_1_609 q p)

private theorem ec73359_12287_1_611 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec73359_12287_1_424 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12287_1_343 q p) (ec73359_12287_1_322 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_521 q p) (Nat.add ec73359_12287_1_188 ec73359_12287_1_330) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_525 q p (ec73359_12287_1_424 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12287_1_343 q p) (ec73359_12287_1_322 q p)) ec73359_12287_1_188 ec73359_12287_1_330 (ec73359_12287_1_522 q p ec73359_12287_1_85 (ec73359_12287_1_424 q p) (ec73359_12287_1_457 q p) (ec73359_12287_1_592 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec73359_12287_1_521 q p) (ec73359_12287_1_343 q p) (ec73359_12287_1_322 q p) ec73359_12287_1_203 ec73359_12287_1_209 (ec73359_12287_1_524 q p ec73359_12287_1_116 (ec73359_12287_1_343 q p) (ec73359_12287_1_505 q p) (ec73359_12287_1_577 q p)) (ec73359_12287_1_524 q p ec73359_12287_1_125 (ec73359_12287_1_322 q p) (ec73359_12287_1_511 q p) (ec73359_12287_1_520 q p)))

private theorem ec73359_12287_1_612 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (ec73359_12287_1_219 q p) (ec73359_12287_1_424 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_521 q p) (Nat.add ec73359_12287_1_176 ec73359_12287_1_183) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_529 q p (ec73359_12287_1_219 q p) (ec73359_12287_1_424 q p) ec73359_12287_1_176 ec73359_12287_1_183 (ec73359_12287_1_522 q p ec73359_12287_1_69 (ec73359_12287_1_219 q p) (ec73359_12287_1_417 q p) (ec73359_12287_1_599 q p)) (ec73359_12287_1_598 q p)

private theorem ec73359_12287_1_613 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) ec73359_12287_1_23 ec73359_12287_1_370 → @Eq Real ec73359_12287_1_23 ec73359_12287_1_47 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_389 ec73359_12287_1_370) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_560 q p ec73359_12287_1_47 ec73359_12287_1_23 ec73359_12287_1_389 ec73359_12287_1_370 (ec73359_12287_1_574 q p (nat_lit 4) (ec73359_12287_1_608 q p))

private theorem ec73359_12287_1_614 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) ec73359_12287_1_19 ec73359_12287_1_383 → @Eq Real ec73359_12287_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec73359_12287_1_22) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_387 ec73359_12287_1_383) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_560 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec73359_12287_1_22) ec73359_12287_1_19 ec73359_12287_1_387 ec73359_12287_1_383 (ec73359_12287_1_574 q p (nat_lit 3) (ec73359_12287_1_608 q p))

private theorem ec73359_12287_1_615 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_521 q p) (Nat.add ec73359_12287_1_188 ec73359_12287_1_330) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_611 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec73359_12287_1_343 q p) (ec73359_12287_1_322 q p))

private theorem ec73359_12287_1_616 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec73359_12287_1_174 q p) (ec73359_12287_1_158 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_390 ec73359_12287_1_395) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_559 q p (ec73359_12287_1_174 q p) (ec73359_12287_1_158 q p) ec73359_12287_1_390 ec73359_12287_1_395 (ec73359_12287_1_555 q p ec73359_12287_1_251 (ec73359_12287_1_174 q p) (ec73359_12287_1_547 q p) (ec73359_12287_1_591 q p)) (ec73359_12287_1_555 q p ec73359_12287_1_260 (ec73359_12287_1_156 q p) (ec73359_12287_1_548 q p) (ec73359_12287_1_558 q p))

private theorem ec73359_12287_1_617 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_390 ec73359_12287_1_395) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_616 q p (ec73359_12287_1_157 q p)

private theorem ec73359_12287_1_618 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT ec73359_12287_1_77 ec73359_12287_1_159 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_490 q p) (Nat.add ec73359_12287_1_185 ec73359_12287_1_207) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_499 q p ec73359_12287_1_77 ec73359_12287_1_159 ec73359_12287_1_185 ec73359_12287_1_207 (ec73359_12287_1_494 q p ec73359_12287_1_46 ec73359_12287_1_179 (nat_lit 69) (ec73359_12287_1_491 q p (nat_lit 1) ec73359_12287_1_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 430276)) (ec73359_12287_1_602 q p))) (ec73359_12287_1_508 q p (nat_lit 100) (ec73359_12287_1_594 q p))

private theorem ec73359_12287_1_619 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_490 q p) (Nat.add ec73359_12287_1_185 ec73359_12287_1_207) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_618 q p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

private theorem ec73359_12287_1_620 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (ec73359_12287_1_178 q p) (ec73359_12287_1_50 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_521 q p) (Nat.add ec73359_12287_1_173 ec73359_12287_1_196) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_529 q p (ec73359_12287_1_178 q p) (ec73359_12287_1_50 q p) ec73359_12287_1_173 ec73359_12287_1_196 (ec73359_12287_1_526 q p (ec73359_12287_1_166 q p) ec73359_12287_1_160 (nat_lit 128) (ec73359_12287_1_522 q p ec73359_12287_1_33 (ec73359_12287_1_166 q p) (ec73359_12287_1_399 q p) (ec73359_12287_1_603 q p))) (ec73359_12287_1_524 q p ec73359_12287_1_107 (ec73359_12287_1_50 q p) (ec73359_12287_1_502 q p) (ec73359_12287_1_587 q p))

private theorem ec73359_12287_1_621 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_490 q p) (Nat.mul (Nat.succ (nat_lit 3199)) ec73359_12287_1_303) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_496 q p ec73359_12287_1_303 Bool.false (nat_lit 3199) (ec73359_12287_1_495 q p (ec73359_12287_1_56 q p) (ec73359_12287_1_73 q p) ec73359_12287_1_195 ec73359_12287_1_186 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec73359_12287_1_490 q p) (ec73359_12287_1_29 q p) ec73359_12287_1_195 (ec73359_12287_1_600 q p)) (ec73359_12287_1_492 q p ec73359_12287_1_10 (ec73359_12287_1_73 q p) ec73359_12287_1_105 (ec73359_12287_1_601 q p)) (ec73359_12287_1_39 q p))

private theorem ec73359_12287_1_622 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_490 q p) (Nat.mul (Nat.succ (nat_lit 200)) ec73359_12287_1_320) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_496 q p ec73359_12287_1_320 Bool.true (nat_lit 200) (ec73359_12287_1_619 q p)

private theorem ec73359_12287_1_623 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec73359_12287_1_343 q p) (ec73359_12287_1_274 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_521 q p) (Nat.add ec73359_12287_1_204 ec73359_12287_1_150) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_525 q p (ec73359_12287_1_343 q p) (ec73359_12287_1_274 q p) ec73359_12287_1_204 ec73359_12287_1_150 (ec73359_12287_1_522 q p ec73359_12287_1_116 (ec73359_12287_1_343 q p) (ec73359_12287_1_505 q p) (ec73359_12287_1_577 q p)) (ec73359_12287_1_527 q p (ec73359_12287_1_265 q p) ec73359_12287_1_144 (nat_lit 3) (ec73359_12287_1_524 q p (nat_lit 1) (ec73359_12287_1_265 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 980)) (ec73359_12287_1_607 q p)))

private theorem ec73359_12287_1_624 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_490 q p) ec73359_12287_1_384 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_490 q p) (Nat.add ec73359_12287_1_317 ec73359_12287_1_384) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_493 q p ec73359_12287_1_317 ec73359_12287_1_384 Bool.false Bool.false (ec73359_12287_1_621 q p)

private theorem ec73359_12287_1_625 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_521 q p) (Nat.mul (Nat.succ (nat_lit 15)) ec73359_12287_1_393) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_530 q p ec73359_12287_1_393 Bool.false (nat_lit 15) (ec73359_12287_1_615 q p)

private theorem ec73359_12287_1_626 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_490 q p) ec73359_12287_1_431 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_490 q p) (Nat.add ec73359_12287_1_325 ec73359_12287_1_431) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_493 q p ec73359_12287_1_325 ec73359_12287_1_431 Bool.true Bool.false (ec73359_12287_1_622 q p)

private theorem ec73359_12287_1_627 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_521 q p) ec73359_12287_1_308 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_521 q p) (Nat.add ec73359_12287_1_396 ec73359_12287_1_308) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_528 q p ec73359_12287_1_396 ec73359_12287_1_308 Bool.false Bool.false (ec73359_12287_1_625 q p)

private theorem ec73359_12287_1_628 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.mul (Nat.succ (nat_lit 102399)) ec73359_12287_1_460) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_562 q p ec73359_12287_1_460 Bool.false (nat_lit 102399) (ec73359_12287_1_617 q p)

private theorem ec73359_12287_1_629 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_12287_1_75 q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12287_1_266 ec73359_12287_1_227) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_555 q p ec73359_12287_1_227 (ec73359_12287_1_75 q) (ec73359_12287_1_543 q p) (ec73359_12287_1_610 q p)

private theorem ec73359_12287_1_630 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p) ec73359_12287_1_227 (ec73359_12287_1_543 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_556 q p ec73359_12287_1_227 (ec73359_12287_1_75 q) (ec73359_12287_1_543 q p) (ec73359_12287_1_610 q p)

private theorem ec73359_12287_1_631 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p)) (ec73359_12287_1_75 q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12287_1_266 ec73359_12287_1_227) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_557 q p ec73359_12287_1_227 (ec73359_12287_1_75 q) (ec73359_12287_1_543 q p) (ec73359_12287_1_610 q p)

private theorem ec73359_12287_1_632 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec73359_12287_1_75 q))) (Nat.mul (nat_lit 4) ec73359_12287_1_378) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_568 q p (ec73359_12287_1_75 q) ec73359_12287_1_378 (nat_lit 4) (ec73359_12287_1_629 q p)

private theorem ec73359_12287_1_633 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (ec73359_12287_1_174 q p) ec73359_12287_1_391 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12287_1_75 q) (ec73359_12287_1_174 q p)) (Nat.add ec73359_12287_1_374 ec73359_12287_1_391) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_569 q p (ec73359_12287_1_75 q) (ec73359_12287_1_174 q p) ec73359_12287_1_374 ec73359_12287_1_391 (ec73359_12287_1_631 q p)

private theorem ec73359_12287_1_634 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 430276) ec73359_12287_1_162 (Nat.add (Nat.add ec73359_12287_1_501 ec73359_12287_1_516) (Nat.mul (Nat.succ n) (Nat.add (ec73359_12287_1_170 ec73359_12287_1_10) (Nat.add ec73359_12287_1_241 ec73359_12287_1_211))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 430276) ec73359_12287_1_162 (ec73359_12287_1_484 q p)) (Nat.add ec73359_12287_1_501 ec73359_12287_1_516) Bool.true → @LT.lt Real Real.instLT (ec73359_12287_1_270 q p) (ec73359_12287_1_73 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 430276) ec73359_12287_1_162 (ec73359_12287_1_484 q p) (Nat.add ec73359_12287_1_501 ec73359_12287_1_516) (ec73359_12287_1_270 q p) (ec73359_12287_1_73 q p) (Nat.add ec73359_12287_1_241 ec73359_12287_1_211) (ec73359_12287_1_170 ec73359_12287_1_10) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec73359_12287_1_490 q p) (ec73359_12287_1_174 q p) ec73359_12287_1_167 ec73359_12287_1_241 ec73359_12287_1_211 (ec73359_12287_1_492 q p ec73359_12287_1_126 (ec73359_12287_1_174 q p) (ec73359_12287_1_448 q p) (ec73359_12287_1_575 q p)) (ec73359_12287_1_508 q p (nat_lit 7) (ec73359_12287_1_594 q p))) (ec73359_12287_1_491 q p ec73359_12287_1_10 (ec73359_12287_1_73 q p) ec73359_12287_1_105 (ec73359_12287_1_601 q p))

private theorem ec73359_12287_1_635 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 430276) ec73359_12287_1_162 (Nat.add (Nat.add ec73359_12287_1_501 ec73359_12287_1_516) (Nat.mul (Nat.succ (nat_lit 3199)) (Nat.add (ec73359_12287_1_170 ec73359_12287_1_10) (Nat.add ec73359_12287_1_241 ec73359_12287_1_211))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 430276) ec73359_12287_1_162 (ec73359_12287_1_484 q p)) (Nat.add ec73359_12287_1_501 ec73359_12287_1_516) Bool.true → @LT.lt Real Real.instLT (ec73359_12287_1_270 q p) (ec73359_12287_1_73 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_634 q p (nat_lit 3199)

private theorem ec73359_12287_1_636 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 430276) ec73359_12287_1_162 (ec73359_12287_1_484 q p)) (Nat.add ec73359_12287_1_501 ec73359_12287_1_516) Bool.true → @LT.lt Real Real.instLT (ec73359_12287_1_270 q p) (ec73359_12287_1_73 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_635 q p (@Eq.refl Bool Bool.true)

private theorem ec73359_12287_1_637 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 980) ec73359_12287_1_127 (Nat.add (Nat.add ec73359_12287_1_483 ec73359_12287_1_463) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 4) ec73359_12287_1_137) ec73359_12287_1_183)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 980) ec73359_12287_1_127 (ec73359_12287_1_517 q p)) (Nat.add ec73359_12287_1_483 ec73359_12287_1_463) s → @LE.le Real Real.instLE (ec73359_12287_1_424 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec73359_12287_1_265 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 980) ec73359_12287_1_127 (ec73359_12287_1_517 q p) (Nat.add ec73359_12287_1_483 ec73359_12287_1_463) (ec73359_12287_1_424 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec73359_12287_1_265 q p)) ec73359_12287_1_183 (Nat.mul (nat_lit 4) ec73359_12287_1_137) (ec73359_12287_1_598 q p) (ec73359_12287_1_526 q p (ec73359_12287_1_265 q p) ec73359_12287_1_137 (nat_lit 4) (ec73359_12287_1_522 q p (nat_lit 1) (ec73359_12287_1_265 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 980)) (ec73359_12287_1_607 q p)))

private theorem ec73359_12287_1_638 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 980) ec73359_12287_1_127 (Nat.add (Nat.add ec73359_12287_1_483 ec73359_12287_1_463) (Nat.mul (Nat.succ (nat_lit 11)) (Nat.add (Nat.mul (nat_lit 4) ec73359_12287_1_137) ec73359_12287_1_183)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 980) ec73359_12287_1_127 (ec73359_12287_1_517 q p)) (Nat.add ec73359_12287_1_483 ec73359_12287_1_463) s → @LE.le Real Real.instLE (ec73359_12287_1_424 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec73359_12287_1_265 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_637 q p (nat_lit 11)

private theorem ec73359_12287_1_639 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 980) ec73359_12287_1_127 (ec73359_12287_1_517 q p)) (Nat.add ec73359_12287_1_483 ec73359_12287_1_463) s → @LE.le Real Real.instLE (ec73359_12287_1_424 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec73359_12287_1_265 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_638 q p (@Eq.refl Bool Bool.true)

private theorem ec73359_12287_1_640 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 980) ec73359_12287_1_127 (ec73359_12287_1_517 q p)) (Nat.add ec73359_12287_1_483 ec73359_12287_1_463) Bool.true → @LE.le Real Real.instLE (ec73359_12287_1_424 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec73359_12287_1_265 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_639 q p Bool.true

private theorem ec73359_12287_1_641 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_521 q p) (Nat.add ec73359_12287_1_204 ec73359_12287_1_150) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_623 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec73359_12287_1_222 q p) (ec73359_12287_1_198 q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec73359_12287_1_18 q)) (ec73359_12287_1_343 q p) (ec73359_12287_1_274 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec73359_12287_1_250 q p (ec73359_12287_1_198 q)) (ec73359_12287_1_343 q p) (ec73359_12287_1_379 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec73359_12287_1_222 q p) (ec73359_12287_1_198 q) (ec73359_12287_1_273 q p) (ec73359_12287_1_253 q) (ec73359_12287_1_379 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec73359_12287_1_49 q) (ec73359_12287_1_166 q p) (ec73359_12287_1_133 q) (ec73359_12287_1_224 q p) (ec73359_12287_1_273 q p) (ec73359_12287_1_58 q) (ec73359_12287_1_169 q p) (ec73359_12287_1_70 q ec73359_12287_1_46 (ec73359_12287_1_224 q p) (ec73359_12287_1_224 q p) (ec73359_12287_1_233 q p))) (ec73359_12287_1_206 q) (ec73359_12287_1_70 q (ec73359_12287_1_224 q p) (ec73359_12287_1_253 q) (ec73359_12287_1_347 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec73359_12287_1_198 q) (ec73359_12287_1_224 q p) ec73359_12287_1_46 (ec73359_12287_1_224 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec73359_12287_1_224 q p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec73359_12287_1_318 q p) (ec73359_12287_1_49 q) (ec73359_12287_1_347 q p) (ec73359_12287_1_133 q) (ec73359_12287_1_379 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec73359_12287_1_198 q) (ec73359_12287_1_166 q p) (ec73359_12287_1_253 q) (ec73359_12287_1_224 q p) (ec73359_12287_1_347 q p) (ec73359_12287_1_206 q) (ec73359_12287_1_169 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec73359_12287_1_198 q) ec73359_12287_1_46 (ec73359_12287_1_224 q p) (ec73359_12287_1_224 q p) (ec73359_12287_1_233 q p))) (ec73359_12287_1_58 q) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec73359_12287_1_49 q) (ec73359_12287_1_347 q p) ec73359_12287_1_46 (ec73359_12287_1_347 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec73359_12287_1_347 q p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec73359_12287_1_222 q p) (nat_lit 3) (ec73359_12287_1_18 q) (ec73359_12287_1_265 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec73359_12287_1_265 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec73359_12287_1_198 q) (ec73359_12287_1_18 q) Bool.false (nat_lit 3) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec73359_12287_1_138 (ec73359_12287_1_18 q) Bool.false (nat_lit 3) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 3)))))

private theorem ec73359_12287_1_642 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec73359_12287_1_275 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec73359_12287_1_166 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_521 q p) (Nat.add ec73359_12287_1_147 ec73359_12287_1_177) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_525 q p (ec73359_12287_1_275 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec73359_12287_1_166 q p)) ec73359_12287_1_147 ec73359_12287_1_177 (ec73359_12287_1_522 q p ec73359_12287_1_6 (ec73359_12287_1_275 q p) (ec73359_12287_1_284 q p) (ec73359_12287_1_605 q p)) (ec73359_12287_1_527 q p (ec73359_12287_1_166 q p) ec73359_12287_1_165 (nat_lit 4) (ec73359_12287_1_606 q p))

private theorem ec73359_12287_1_643 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_521 q p) (Nat.add ec73359_12287_1_147 ec73359_12287_1_177) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_642 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec73359_12287_1_275 q p) (ec73359_12287_1_166 q p) Bool.false (nat_lit 4) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec73359_12287_1_132 (ec73359_12287_1_166 q p) Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 4))))

private theorem ec73359_12287_1_644 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p)) ec73359_12287_1_23 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12287_1_266 ec73359_12287_1_218) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_557 q p ec73359_12287_1_218 ec73359_12287_1_23 (ec73359_12287_1_541 q p) (ec73359_12287_1_630 q p)

private theorem ec73359_12287_1_645 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p) ec73359_12287_1_218 (ec73359_12287_1_541 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_556 q p ec73359_12287_1_218 ec73359_12287_1_23 (ec73359_12287_1_541 q p) (ec73359_12287_1_630 q p)

private theorem ec73359_12287_1_646 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_12287_1_23) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12287_1_266 ec73359_12287_1_218) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_555 q p ec73359_12287_1_218 ec73359_12287_1_23 (ec73359_12287_1_541 q p) (ec73359_12287_1_630 q p)

private theorem ec73359_12287_1_647 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_521 q p) (Nat.mul (Nat.succ (nat_lit 15)) ec73359_12287_1_287) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_530 q p ec73359_12287_1_287 Bool.false (nat_lit 15) (ec73359_12287_1_641 q p)

private theorem ec73359_12287_1_648 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_521 q p) (Nat.mul (Nat.succ (nat_lit 15)) ec73359_12287_1_263) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_530 q p ec73359_12287_1_263 Bool.false (nat_lit 15) (ec73359_12287_1_643 q p)

private theorem ec73359_12287_1_649 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12287_1_49 q) ec73359_12287_1_74) ec73359_12287_1_410 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec73359_12287_1_75 q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12287_1_49 q) ec73359_12287_1_74) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_381 ec73359_12287_1_410) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_563 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec73359_12287_1_75 q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12287_1_49 q) ec73359_12287_1_74) ec73359_12287_1_381 ec73359_12287_1_410 (ec73359_12287_1_632 q p)

private theorem ec73359_12287_1_650 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_521 q p) ec73359_12287_1_299 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_521 q p) (Nat.add ec73359_12287_1_277 ec73359_12287_1_299) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_528 q p ec73359_12287_1_277 ec73359_12287_1_299 Bool.false Bool.false (ec73359_12287_1_648 q p)

private theorem ec73359_12287_1_651 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_490 q p) (Nat.add ec73359_12287_1_355 ec73359_12287_1_197) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_493 q p ec73359_12287_1_355 ec73359_12287_1_197 Bool.false Bool.true (ec73359_12287_1_496 q p ec73359_12287_1_350 Bool.false (nat_lit 49) (ec73359_12287_1_497 q p ec73359_12287_1_163 ec73359_12287_1_54 ec73359_12287_1_212 ec73359_12287_1_242 (ec73359_12287_1_494 q p ec73359_12287_1_146 ec73359_12287_1_205 (nat_lit 594) (ec73359_12287_1_596 q p)) (ec73359_12287_1_498 q p ec73359_12287_1_22 ec73359_12287_1_236 (nat_lit 256) (ec73359_12287_1_492 q p ec73359_12287_1_124 ec73359_12287_1_22 (ec73359_12287_1_435 q p) (ec73359_12287_1_583 q p))) ec73359_12287_1_114)) (ec73359_12287_1_496 q p ec73359_12287_1_189 Bool.true (nat_lit 13868) (ec73359_12287_1_499 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73359_12287_1_46 (nat_lit 0) ec73359_12287_1_181 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec73359_12287_1_490 q p)) (ec73359_12287_1_492 q p (nat_lit 1) ec73359_12287_1_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 430276)) (ec73359_12287_1_602 q p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec73359_12287_1_652 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_490 q p) (Nat.add ec73359_12287_1_380 ec73359_12287_1_408) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_493 q p ec73359_12287_1_380 ec73359_12287_1_408 Bool.false Bool.false (ec73359_12287_1_496 q p ec73359_12287_1_366 Bool.false (nat_lit 3199) (ec73359_12287_1_495 q p ec73359_12287_1_20 ec73359_12287_1_234 ec73359_12287_1_261 ec73359_12287_1_231 (ec73359_12287_1_491 q p ec73359_12287_1_153 ec73359_12287_1_20 (ec73359_12287_1_482 q p) (ec73359_12287_1_489 q p)) (ec73359_12287_1_492 q p ec73359_12287_1_115 ec73359_12287_1_234 (ec73359_12287_1_397 q p) (ec73359_12287_1_586 q p)) ec73359_12287_1_339)) (ec73359_12287_1_496 q p ec73359_12287_1_407 Bool.false (nat_lit 3199) (ec73359_12287_1_495 q p ec73359_12287_1_108 ec73359_12287_1_20 ec73359_12287_1_340 ec73359_12287_1_259 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec73359_12287_1_490 q p) ec73359_12287_1_44 ec73359_12287_1_23 ec73359_12287_1_220 ec73359_12287_1_216 (ec73359_12287_1_494 q p ec73359_12287_1_21 ec73359_12287_1_214 (nat_lit 4) (ec73359_12287_1_491 q p ec73359_12287_1_88 ec73359_12287_1_21 (ec73359_12287_1_331 q p) (ec73359_12287_1_590 q p))) (ec73359_12287_1_491 q p ec73359_12287_1_101 ec73359_12287_1_23 (ec73359_12287_1_363 q p) (ec73359_12287_1_588 q p))) (ec73359_12287_1_492 q p ec73359_12287_1_153 ec73359_12287_1_20 (ec73359_12287_1_482 q p) (ec73359_12287_1_489 q p)) ec73359_12287_1_112))

private theorem ec73359_12287_1_653 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_490 q p) (Nat.add ec73359_12287_1_317 ec73359_12287_1_384) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_624 q p (ec73359_12287_1_496 q p ec73359_12287_1_372 Bool.false (nat_lit 3199) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec73359_12287_1_490 q p) (ec73359_12287_1_174 q p) (ec73359_12287_1_158 q p) ec73359_12287_1_240 ec73359_12287_1_254 (ec73359_12287_1_491 q p ec73359_12287_1_126 (ec73359_12287_1_174 q p) (ec73359_12287_1_448 q p) (ec73359_12287_1_575 q p)) (ec73359_12287_1_491 q p ec73359_12287_1_140 (ec73359_12287_1_156 q p) (ec73359_12287_1_472 q p) (ec73359_12287_1_546 q p)) (ec73359_12287_1_157 q p)))

private theorem ec73359_12287_1_654 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_490 q p) ec73359_12287_1_469 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_490 q p) (Nat.add ec73359_12287_1_403 ec73359_12287_1_469) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_493 q p ec73359_12287_1_403 ec73359_12287_1_469 Bool.true Bool.true (ec73359_12287_1_651 q p)

private theorem ec73359_12287_1_655 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p)) ec73359_12287_1_21 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12287_1_266 ec73359_12287_1_213) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_557 q p ec73359_12287_1_213 ec73359_12287_1_21 (ec73359_12287_1_540 q p) (ec73359_12287_1_645 q p)

private theorem ec73359_12287_1_656 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p) ec73359_12287_1_213 (ec73359_12287_1_540 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_556 q p ec73359_12287_1_213 ec73359_12287_1_21 (ec73359_12287_1_540 q p) (ec73359_12287_1_645 q p)

private theorem ec73359_12287_1_657 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_12287_1_21) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12287_1_266 ec73359_12287_1_213) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_555 q p ec73359_12287_1_213 ec73359_12287_1_21 (ec73359_12287_1_540 q p) (ec73359_12287_1_645 q p)

private theorem ec73359_12287_1_658 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec73359_12287_1_21)) (Nat.mul (nat_lit 4) ec73359_12287_1_361) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_573 q p (nat_lit 4) (ec73359_12287_1_657 q p)

private theorem ec73359_12287_1_659 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec73359_12287_1_21) (Nat.mul (nat_lit 2) ec73359_12287_1_364) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_565 q p ec73359_12287_1_21 ec73359_12287_1_364 (nat_lit 2) (ec73359_12287_1_655 q p)

private theorem ec73359_12287_1_660 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec73359_12287_1_21)) (Nat.mul (nat_lit 3) ec73359_12287_1_361) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_573 q p (nat_lit 3) (ec73359_12287_1_657 q p)

private theorem ec73359_12287_1_661 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_490 q p) (Nat.add ec73359_12287_1_360 ec73359_12287_1_338) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_493 q p ec73359_12287_1_360 ec73359_12287_1_338 Bool.false Bool.false (ec73359_12287_1_496 q p ec73359_12287_1_352 Bool.false (nat_lit 3199) (ec73359_12287_1_495 q p ec73359_12287_1_47 ec73359_12287_1_23 ec73359_12287_1_244 ec73359_12287_1_217 (ec73359_12287_1_494 q p ec73359_12287_1_22 ec73359_12287_1_237 (nat_lit 4) (ec73359_12287_1_491 q p ec73359_12287_1_124 ec73359_12287_1_22 (ec73359_12287_1_435 q p) (ec73359_12287_1_583 q p))) (ec73359_12287_1_492 q p ec73359_12287_1_101 ec73359_12287_1_23 (ec73359_12287_1_363 q p) (ec73359_12287_1_588 q p)) ec73359_12287_1_76)) (ec73359_12287_1_496 q p ec73359_12287_1_333 Bool.false (nat_lit 3199) (ec73359_12287_1_497 q p ec73359_12287_1_234 (ec73359_12287_1_29 q p) ec73359_12287_1_226 ec73359_12287_1_195 (ec73359_12287_1_491 q p ec73359_12287_1_115 ec73359_12287_1_234 (ec73359_12287_1_397 q p) (ec73359_12287_1_586 q p)) (ec73359_12287_1_600 q p) (ec73359_12287_1_578 q p)))

private theorem ec73359_12287_1_662 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p) ec73359_12287_1_201 (ec73359_12287_1_539 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_556 q p ec73359_12287_1_201 (ec73359_12287_1_29 q p) (ec73359_12287_1_539 q p) (ec73359_12287_1_656 q p)

private theorem ec73359_12287_1_663 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p)) (ec73359_12287_1_29 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12287_1_266 ec73359_12287_1_201) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_557 q p ec73359_12287_1_201 (ec73359_12287_1_29 q p) (ec73359_12287_1_539 q p) (ec73359_12287_1_656 q p)

private theorem ec73359_12287_1_664 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_12287_1_29 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12287_1_266 ec73359_12287_1_201) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_555 q p ec73359_12287_1_201 (ec73359_12287_1_29 q p) (ec73359_12287_1_539 q p) (ec73359_12287_1_656 q p)

private theorem ec73359_12287_1_665 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_12287_1_23) ec73359_12287_1_367 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec73359_12287_1_44 ec73359_12287_1_23)) (Nat.add ec73359_12287_1_368 ec73359_12287_1_367) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_566 q p ec73359_12287_1_44 ec73359_12287_1_23 ec73359_12287_1_368 ec73359_12287_1_367 (ec73359_12287_1_658 q p)

private theorem ec73359_12287_1_666 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_12287_1_19) ec73359_12287_1_382 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec73359_12287_1_42 ec73359_12287_1_19)) (Nat.add ec73359_12287_1_369 ec73359_12287_1_382) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_566 q p ec73359_12287_1_42 ec73359_12287_1_19 ec73359_12287_1_369 ec73359_12287_1_382 (ec73359_12287_1_660 q p)

private theorem ec73359_12287_1_667 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12287_1_75 q) (ec73359_12287_1_174 q p)) (Nat.add ec73359_12287_1_374 ec73359_12287_1_391) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_633 q p (ec73359_12287_1_557 q p ec73359_12287_1_251 (ec73359_12287_1_174 q p) (ec73359_12287_1_547 q p) (ec73359_12287_1_591 q p))

private theorem ec73359_12287_1_668 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_12287_1_29 q p))) ec73359_12287_1_359 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_567 q p (ec73359_12287_1_29 q p) ec73359_12287_1_359 (ec73359_12287_1_663 q p)

private theorem ec73359_12287_1_669 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec73359_12287_1_29 q p))) (Nat.mul (nat_lit 2) ec73359_12287_1_358) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_568 q p (ec73359_12287_1_29 q p) ec73359_12287_1_358 (nat_lit 2) (ec73359_12287_1_664 q p)

private theorem ec73359_12287_1_670 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_12287_1_17) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12287_1_266 ec73359_12287_1_192) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_555 q p ec73359_12287_1_192 ec73359_12287_1_17 (ec73359_12287_1_538 q p) (ec73359_12287_1_662 q p)

private theorem ec73359_12287_1_671 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p)) ec73359_12287_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12287_1_266 ec73359_12287_1_192) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_557 q p ec73359_12287_1_192 ec73359_12287_1_17 (ec73359_12287_1_538 q p) (ec73359_12287_1_662 q p)

private theorem ec73359_12287_1_672 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p) ec73359_12287_1_192 (ec73359_12287_1_538 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_556 q p ec73359_12287_1_192 ec73359_12287_1_17 (ec73359_12287_1_538 q p) (ec73359_12287_1_662 q p)

private theorem ec73359_12287_1_673 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec73359_12287_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec73359_12287_1_22) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_387 ec73359_12287_1_383) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_614 q p (ec73359_12287_1_557 q p ec73359_12287_1_238 ec73359_12287_1_19 (ec73359_12287_1_544 q p) (ec73359_12287_1_609 q p))

private theorem ec73359_12287_1_674 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_387 ec73359_12287_1_383) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_673 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 125) (nat_lit 3) (nat_lit 5) (@Eq.refl Bool Bool.true))

private theorem ec73359_12287_1_675 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (ec73359_12287_1_73 q p) ec73359_12287_1_348 → @Eq Real (ec73359_12287_1_73 q p) (ec73359_12287_1_56 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_359 ec73359_12287_1_348) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_560 q p (ec73359_12287_1_56 q p) (ec73359_12287_1_73 q p) ec73359_12287_1_359 ec73359_12287_1_348 (ec73359_12287_1_668 q p)

private theorem ec73359_12287_1_676 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (ec73359_12287_1_156 q p) ec73359_12287_1_392 → @Eq Real (ec73359_12287_1_156 q p) (ec73359_12287_1_72 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_362 ec73359_12287_1_392) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_560 q p (ec73359_12287_1_72 q p) (ec73359_12287_1_156 q p) ec73359_12287_1_362 ec73359_12287_1_392 (ec73359_12287_1_669 q p)

private theorem ec73359_12287_1_677 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_12287_1_17)) ec73359_12287_1_354 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_567 q p ec73359_12287_1_17 ec73359_12287_1_354 (ec73359_12287_1_671 q p)

private theorem ec73359_12287_1_678 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec73359_12287_1_21) ec73359_12287_1_365 → @Eq Real ec73359_12287_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec73359_12287_1_21) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_353 ec73359_12287_1_365) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_559 q p ec73359_12287_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec73359_12287_1_21) ec73359_12287_1_353 ec73359_12287_1_365 (ec73359_12287_1_670 q p)

private theorem ec73359_12287_1_679 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p)) (ec73359_12287_1_73 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12287_1_266 ec73359_12287_1_187) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_557 q p ec73359_12287_1_187 (ec73359_12287_1_73 q p) (ec73359_12287_1_537 q p) (ec73359_12287_1_672 q p)

private theorem ec73359_12287_1_680 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_12287_1_73 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12287_1_266 ec73359_12287_1_187) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_555 q p ec73359_12287_1_187 (ec73359_12287_1_73 q p) (ec73359_12287_1_537 q p) (ec73359_12287_1_672 q p)

private theorem ec73359_12287_1_681 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p) ec73359_12287_1_187 (ec73359_12287_1_537 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_556 q p ec73359_12287_1_187 (ec73359_12287_1_73 q p) (ec73359_12287_1_537 q p) (ec73359_12287_1_672 q p)

private theorem ec73359_12287_1_682 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_521 q p) (Nat.add ec73359_12287_1_396 ec73359_12287_1_308) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_627 q p (ec73359_12287_1_530 q p ec73359_12287_1_293 Bool.false (nat_lit 15) (ec73359_12287_1_525 q p (ec73359_12287_1_322 q p) (ec73359_12287_1_275 q p) ec73359_12287_1_208 ec73359_12287_1_149 (ec73359_12287_1_522 q p ec73359_12287_1_125 (ec73359_12287_1_322 q p) (ec73359_12287_1_511 q p) (ec73359_12287_1_520 q p)) (ec73359_12287_1_524 q p ec73359_12287_1_6 (ec73359_12287_1_275 q p) (ec73359_12287_1_284 q p) (ec73359_12287_1_605 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec73359_12287_1_322 q p) (ec73359_12287_1_275 q p) Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec73359_12287_1_46 (ec73359_12287_1_275 q p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one))))

private theorem ec73359_12287_1_683 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.mul (Nat.succ (nat_lit 63999)) ec73359_12287_1_455) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_562 q p ec73359_12287_1_455 Bool.false (nat_lit 63999) (ec73359_12287_1_674 q p)

private theorem ec73359_12287_1_684 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) ec73359_12287_1_16 ec73359_12287_1_346 → @Eq Real ec73359_12287_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_12287_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_354 ec73359_12287_1_346) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_560 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_12287_1_17) ec73359_12287_1_16 ec73359_12287_1_354 ec73359_12287_1_346 (ec73359_12287_1_677 q p)

private theorem ec73359_12287_1_685 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_12287_1_16) ec73359_12287_1_345 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12287_1_73 q p) ec73359_12287_1_16)) (Nat.add ec73359_12287_1_351 ec73359_12287_1_345) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_566 q p (ec73359_12287_1_73 q p) ec73359_12287_1_16 ec73359_12287_1_351 ec73359_12287_1_345 (ec73359_12287_1_680 q p)

private theorem ec73359_12287_1_686 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_490 q p) (Nat.add ec73359_12287_1_357 ec73359_12287_1_466) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_493 q p ec73359_12287_1_357 ec73359_12287_1_466 Bool.false Bool.false (ec73359_12287_1_496 q p ec73359_12287_1_349 Bool.false (nat_lit 3199) (ec73359_12287_1_495 q p (ec73359_12287_1_72 q p) (ec73359_12287_1_156 q p) ec73359_12287_1_200 ec73359_12287_1_252 (ec73359_12287_1_494 q p (ec73359_12287_1_29 q p) ec73359_12287_1_194 (nat_lit 2) (ec73359_12287_1_491 q p ec73359_12287_1_36 (ec73359_12287_1_29 q p) (ec73359_12287_1_172 q p) (ec73359_12287_1_595 q p))) (ec73359_12287_1_492 q p ec73359_12287_1_140 (ec73359_12287_1_156 q p) (ec73359_12287_1_472 q p) (ec73359_12287_1_546 q p)) (ec73359_12287_1_122 q p))) (ec73359_12287_1_652 q p)

private theorem ec73359_12287_1_687 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p) ec73359_12287_1_182 (ec73359_12287_1_536 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_556 q p ec73359_12287_1_182 ec73359_12287_1_16 (ec73359_12287_1_536 q p) (ec73359_12287_1_681 q p)

private theorem ec73359_12287_1_688 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p)) ec73359_12287_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12287_1_266 ec73359_12287_1_182) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_557 q p ec73359_12287_1_182 ec73359_12287_1_16 (ec73359_12287_1_536 q p) (ec73359_12287_1_681 q p)

private theorem ec73359_12287_1_689 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_12287_1_16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12287_1_266 ec73359_12287_1_182) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_555 q p ec73359_12287_1_182 ec73359_12287_1_16 (ec73359_12287_1_536 q p) (ec73359_12287_1_681 q p)

private theorem ec73359_12287_1_690 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec73359_12287_1_156 q p) (ec73359_12287_1_72 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_362 ec73359_12287_1_392) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_676 q p (ec73359_12287_1_557 q p ec73359_12287_1_260 (ec73359_12287_1_156 q p) (ec73359_12287_1_548 q p) (ec73359_12287_1_558 q p))

private theorem ec73359_12287_1_691 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_362 ec73359_12287_1_392) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_690 q p (ec73359_12287_1_122 q p)

private theorem ec73359_12287_1_692 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_490 q p) ec73359_12287_1_473 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_490 q p) (Nat.add ec73359_12287_1_485 ec73359_12287_1_473) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_493 q p ec73359_12287_1_485 ec73359_12287_1_473 Bool.false Bool.false (ec73359_12287_1_686 q p)

private theorem ec73359_12287_1_693 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec73359_12287_1_23 ec73359_12287_1_47 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_389 ec73359_12287_1_370) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_613 q p (ec73359_12287_1_644 q p)

private theorem ec73359_12287_1_694 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_389 ec73359_12287_1_370) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_693 q p ec73359_12287_1_76

private theorem ec73359_12287_1_695 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_12287_1_49 q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12287_1_266 ec73359_12287_1_164) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_555 q p ec73359_12287_1_164 (ec73359_12287_1_49 q) (ec73359_12287_1_533 q p) (ec73359_12287_1_687 q p)

private theorem ec73359_12287_1_696 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p)) (ec73359_12287_1_49 q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12287_1_266 ec73359_12287_1_164) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_557 q p ec73359_12287_1_164 (ec73359_12287_1_49 q) (ec73359_12287_1_533 q p) (ec73359_12287_1_687 q p)

private theorem ec73359_12287_1_697 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p) ec73359_12287_1_164 (ec73359_12287_1_533 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_556 q p ec73359_12287_1_164 (ec73359_12287_1_49 q) (ec73359_12287_1_533 q p) (ec73359_12287_1_687 q p)

private theorem ec73359_12287_1_698 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.mul (Nat.succ (nat_lit 102399)) ec73359_12287_1_451) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_562 q p ec73359_12287_1_451 Bool.false (nat_lit 102399) (ec73359_12287_1_691 q p)

private theorem ec73359_12287_1_699 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.mul (Nat.succ (nat_lit 38399)) ec73359_12287_1_450) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_562 q p ec73359_12287_1_450 Bool.false (nat_lit 38399) (ec73359_12287_1_694 q p)

private theorem ec73359_12287_1_700 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec73359_12287_1_49 q))) (Nat.mul (nat_lit 2) ec73359_12287_1_342) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_568 q p (ec73359_12287_1_49 q) ec73359_12287_1_342 (nat_lit 2) (ec73359_12287_1_695 q p)

private theorem ec73359_12287_1_701 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) ec73359_12287_1_74 ec73359_12287_1_281 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12287_1_49 q) ec73359_12287_1_74) (Nat.add ec73359_12287_1_341 ec73359_12287_1_281) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_569 q p (ec73359_12287_1_49 q) ec73359_12287_1_74 ec73359_12287_1_341 ec73359_12287_1_281 (ec73359_12287_1_696 q p)

private theorem ec73359_12287_1_702 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_12287_1_24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12287_1_266 ec73359_12287_1_152) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_555 q p ec73359_12287_1_152 ec73359_12287_1_24 (ec73359_12287_1_519 q p) (ec73359_12287_1_697 q p)

private theorem ec73359_12287_1_703 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p)) ec73359_12287_1_24 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12287_1_266 ec73359_12287_1_152) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_557 q p ec73359_12287_1_152 ec73359_12287_1_24 (ec73359_12287_1_519 q p) (ec73359_12287_1_697 q p)

private theorem ec73359_12287_1_704 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p) ec73359_12287_1_152 (ec73359_12287_1_519 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_556 q p ec73359_12287_1_152 ec73359_12287_1_24 (ec73359_12287_1_519 q p) (ec73359_12287_1_697 q p)

private theorem ec73359_12287_1_705 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) ec73359_12287_1_507 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_454 ec73359_12287_1_507) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_561 q p ec73359_12287_1_454 ec73359_12287_1_507 Bool.false Bool.false (ec73359_12287_1_698 q p)

private theorem ec73359_12287_1_706 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_490 q p) (Nat.add ec73359_12287_1_325 ec73359_12287_1_431) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_626 q p (ec73359_12287_1_653 q p)

private theorem ec73359_12287_1_707 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_490 q p) (Nat.add ec73359_12287_1_335 ec73359_12287_1_434) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_493 q p ec73359_12287_1_335 ec73359_12287_1_434 Bool.false Bool.false (ec73359_12287_1_496 q p ec73359_12287_1_329 Bool.false (nat_lit 12799) (ec73359_12287_1_495 q p ec73359_12287_1_146 ec73359_12287_1_21 ec73359_12287_1_205 ec73359_12287_1_210 (ec73359_12287_1_596 q p) (ec73359_12287_1_492 q p ec73359_12287_1_88 ec73359_12287_1_21 (ec73359_12287_1_331 q p) (ec73359_12287_1_590 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))) (ec73359_12287_1_661 q p)

private theorem ec73359_12287_1_708 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) ec73359_12287_1_458 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_453 ec73359_12287_1_458) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_561 q p ec73359_12287_1_453 ec73359_12287_1_458 Bool.false Bool.false (ec73359_12287_1_699 q p)

private theorem ec73359_12287_1_709 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (ec73359_12287_1_161 q) ec73359_12287_1_334 → @Eq Real (ec73359_12287_1_161 q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec73359_12287_1_49 q)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_344 ec73359_12287_1_334) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_560 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec73359_12287_1_49 q)) (ec73359_12287_1_161 q) ec73359_12287_1_344 ec73359_12287_1_334 (ec73359_12287_1_700 q p)

private theorem ec73359_12287_1_710 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec73359_12287_1_42 ec73359_12287_1_19)) (Nat.add ec73359_12287_1_369 ec73359_12287_1_382) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_666 q p (ec73359_12287_1_555 q p ec73359_12287_1_238 ec73359_12287_1_19 (ec73359_12287_1_544 q p) (ec73359_12287_1_609 q p))

private theorem ec73359_12287_1_711 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p) ec73359_12287_1_131 (ec73359_12287_1_513 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_556 q p ec73359_12287_1_131 (ec73359_12287_1_161 q) (ec73359_12287_1_513 q p) (ec73359_12287_1_704 q p)

private theorem ec73359_12287_1_712 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p)) (ec73359_12287_1_161 q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12287_1_266 ec73359_12287_1_131) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_557 q p ec73359_12287_1_131 (ec73359_12287_1_161 q) (ec73359_12287_1_513 q p) (ec73359_12287_1_704 q p)

private theorem ec73359_12287_1_713 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_12287_1_161 q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12287_1_266 ec73359_12287_1_131) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_555 q p ec73359_12287_1_131 (ec73359_12287_1_161 q) (ec73359_12287_1_513 q p) (ec73359_12287_1_704 q p)

private theorem ec73359_12287_1_714 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_521 q p) (Nat.add ec73359_12287_1_277 ec73359_12287_1_299) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_650 q p (ec73359_12287_1_647 q p)

private theorem ec73359_12287_1_715 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) ec73359_12287_1_24 ec73359_12287_1_337 → @Eq Real ec73359_12287_1_24 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec73359_12287_1_42 ec73359_12287_1_19) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_447 ec73359_12287_1_337) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_560 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec73359_12287_1_42 ec73359_12287_1_19) ec73359_12287_1_24 ec73359_12287_1_447 ec73359_12287_1_337 (ec73359_12287_1_710 q p)

private theorem ec73359_12287_1_716 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_12287_1_24) ec73359_12287_1_336 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12287_1_161 q) ec73359_12287_1_24)) (Nat.add ec73359_12287_1_332 ec73359_12287_1_336) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_566 q p (ec73359_12287_1_161 q) ec73359_12287_1_24 ec73359_12287_1_332 ec73359_12287_1_336 (ec73359_12287_1_713 q p)

private theorem ec73359_12287_1_717 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_521 q p) ec73359_12287_1_371 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_521 q p) (Nat.add ec73359_12287_1_400 ec73359_12287_1_371) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_528 q p ec73359_12287_1_400 ec73359_12287_1_371 Bool.false Bool.true (ec73359_12287_1_714 q p)

private theorem ec73359_12287_1_718 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_12287_1_20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12287_1_266 ec73359_12287_1_128) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_555 q p ec73359_12287_1_128 ec73359_12287_1_20 (ec73359_12287_1_512 q p) (ec73359_12287_1_711 q p)

private theorem ec73359_12287_1_719 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p)) ec73359_12287_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12287_1_266 ec73359_12287_1_128) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_557 q p ec73359_12287_1_128 ec73359_12287_1_20 (ec73359_12287_1_512 q p) (ec73359_12287_1_711 q p)

private theorem ec73359_12287_1_720 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p) ec73359_12287_1_128 (ec73359_12287_1_512 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_556 q p ec73359_12287_1_128 ec73359_12287_1_20 (ec73359_12287_1_512 q p) (ec73359_12287_1_711 q p)

private theorem ec73359_12287_1_721 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) ec73359_12287_1_234 ec73359_12287_1_304 → @Eq Real ec73359_12287_1_234 ec73359_12287_1_20 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_327 ec73359_12287_1_304) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_560 q p ec73359_12287_1_20 ec73359_12287_1_234 ec73359_12287_1_327 ec73359_12287_1_304 (ec73359_12287_1_718 q p)

private theorem ec73359_12287_1_722 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p)) (ec73359_12287_1_427 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12287_1_266 ec73359_12287_1_123) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_557 q p ec73359_12287_1_123 (ec73359_12287_1_427 q p) (ec73359_12287_1_486 q p) (ec73359_12287_1_720 q p)

private theorem ec73359_12287_1_723 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_12287_1_427 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12287_1_266 ec73359_12287_1_123) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_555 q p ec73359_12287_1_123 (ec73359_12287_1_427 q p) (ec73359_12287_1_486 q p) (ec73359_12287_1_720 q p)

private theorem ec73359_12287_1_724 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p) ec73359_12287_1_123 (ec73359_12287_1_486 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_556 q p ec73359_12287_1_123 (ec73359_12287_1_427 q p) (ec73359_12287_1_486 q p) (ec73359_12287_1_720 q p)

private theorem ec73359_12287_1_725 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec73359_12287_1_44 ec73359_12287_1_23)) (Nat.add ec73359_12287_1_368 ec73359_12287_1_367) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_665 q p (ec73359_12287_1_646 q p)

private theorem ec73359_12287_1_726 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p)) (ec73359_12287_1_232 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12287_1_266 ec73359_12287_1_117) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_557 q p ec73359_12287_1_117 (ec73359_12287_1_232 q p) (ec73359_12287_1_481 q p) (ec73359_12287_1_724 q p)

private theorem ec73359_12287_1_727 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p) ec73359_12287_1_117 (ec73359_12287_1_481 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_556 q p ec73359_12287_1_117 (ec73359_12287_1_232 q p) (ec73359_12287_1_481 q p) (ec73359_12287_1_724 q p)

private theorem ec73359_12287_1_728 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_12287_1_232 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12287_1_266 ec73359_12287_1_117) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_555 q p ec73359_12287_1_117 (ec73359_12287_1_232 q p) (ec73359_12287_1_481 q p) (ec73359_12287_1_724 q p)

private theorem ec73359_12287_1_729 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12287_1_271 q p) ec73359_12287_1_168) ec73359_12287_1_401 → @LE.le Real Real.instLE (ec73359_12287_1_427 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12287_1_271 q p) ec73359_12287_1_168) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_324 ec73359_12287_1_401) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_564 q p (ec73359_12287_1_427 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12287_1_271 q p) ec73359_12287_1_168) ec73359_12287_1_324 ec73359_12287_1_401 (ec73359_12287_1_723 q p)

private theorem ec73359_12287_1_730 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) ec73359_12287_1_20 ec73359_12287_1_328 → @Eq Real ec73359_12287_1_20 ec73359_12287_1_108 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_444 ec73359_12287_1_328) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_560 q p ec73359_12287_1_108 ec73359_12287_1_20 ec73359_12287_1_444 ec73359_12287_1_328 (ec73359_12287_1_725 q p)

private theorem ec73359_12287_1_731 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p) ec73359_12287_1_106 (ec73359_12287_1_462 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_556 q p ec73359_12287_1_106 (ec73359_12287_1_269 q) (ec73359_12287_1_462 q p) (ec73359_12287_1_727 q p)

private theorem ec73359_12287_1_732 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_12287_1_269 q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12287_1_266 ec73359_12287_1_106) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_555 q p ec73359_12287_1_106 (ec73359_12287_1_269 q) (ec73359_12287_1_462 q p) (ec73359_12287_1_727 q p)

private theorem ec73359_12287_1_733 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p)) (ec73359_12287_1_269 q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12287_1_266 ec73359_12287_1_106) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_557 q p ec73359_12287_1_106 (ec73359_12287_1_269 q) (ec73359_12287_1_462 q p) (ec73359_12287_1_727 q p)

private theorem ec73359_12287_1_734 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (ec73359_12287_1_427 q p) ec73359_12287_1_323 → @LT.lt Real Real.instLT (ec73359_12287_1_232 q p) (ec73359_12287_1_427 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_321 ec73359_12287_1_323) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_563 q p (ec73359_12287_1_232 q p) (ec73359_12287_1_427 q p) ec73359_12287_1_321 ec73359_12287_1_323 (ec73359_12287_1_728 q p)

private theorem ec73359_12287_1_735 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_12287_1_234) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12287_1_266 ec73359_12287_1_92) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_555 q p ec73359_12287_1_92 ec73359_12287_1_234 (ec73359_12287_1_423 q p) (ec73359_12287_1_731 q p)

private theorem ec73359_12287_1_736 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p)) ec73359_12287_1_234 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12287_1_266 ec73359_12287_1_92) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_557 q p ec73359_12287_1_92 ec73359_12287_1_234 (ec73359_12287_1_423 q p) (ec73359_12287_1_731 q p)

private theorem ec73359_12287_1_737 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p) ec73359_12287_1_92 (ec73359_12287_1_423 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_556 q p ec73359_12287_1_92 ec73359_12287_1_234 (ec73359_12287_1_423 q p) (ec73359_12287_1_731 q p)

private theorem ec73359_12287_1_738 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (ec73359_12287_1_29 q p) ec73359_12287_1_359 → @LE.le Real Real.instLE (ec73359_12287_1_269 q) (ec73359_12287_1_29 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_316 ec73359_12287_1_359) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_564 q p (ec73359_12287_1_269 q) (ec73359_12287_1_29 q p) ec73359_12287_1_316 ec73359_12287_1_359 (ec73359_12287_1_732 q p)

private theorem ec73359_12287_1_739 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_12287_1_235 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12287_1_266 ec73359_12287_1_65) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_555 q p ec73359_12287_1_65 (ec73359_12287_1_235 q p) (ec73359_12287_1_394 q p) (ec73359_12287_1_737 q p)

private theorem ec73359_12287_1_740 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p) ec73359_12287_1_65 (ec73359_12287_1_394 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_556 q p ec73359_12287_1_65 (ec73359_12287_1_235 q p) (ec73359_12287_1_394 q p) (ec73359_12287_1_737 q p)

private theorem ec73359_12287_1_741 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p)) (ec73359_12287_1_235 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12287_1_266 ec73359_12287_1_65) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_557 q p ec73359_12287_1_65 (ec73359_12287_1_235 q p) (ec73359_12287_1_394 q p) (ec73359_12287_1_737 q p)

private theorem ec73359_12287_1_742 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (ec73359_12287_1_29 q p) ec73359_12287_1_359 → @LE.le Real Real.instLE ec73359_12287_1_234 (ec73359_12287_1_29 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_305 ec73359_12287_1_359) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_564 q p ec73359_12287_1_234 (ec73359_12287_1_29 q p) ec73359_12287_1_305 ec73359_12287_1_359 (ec73359_12287_1_735 q p)

private theorem ec73359_12287_1_743 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec73359_12287_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec73359_12287_1_21) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_353 ec73359_12287_1_365) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_678 q p (ec73359_12287_1_659 q p)

private theorem ec73359_12287_1_744 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_353 ec73359_12287_1_365) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_743 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 4) (nat_lit 2) (nat_lit 2) (@Eq.refl Bool Bool.true))

private theorem ec73359_12287_1_745 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_12287_1_146) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12287_1_266 ec73359_12287_1_26) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_555 q p ec73359_12287_1_26 ec73359_12287_1_146 (ec73359_12287_1_326 q p) (ec73359_12287_1_740 q p)

private theorem ec73359_12287_1_746 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p) ec73359_12287_1_26 (ec73359_12287_1_326 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_556 q p ec73359_12287_1_26 ec73359_12287_1_146 (ec73359_12287_1_326 q p) (ec73359_12287_1_740 q p)

private theorem ec73359_12287_1_747 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p)) ec73359_12287_1_146 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12287_1_266 ec73359_12287_1_26) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_557 q p ec73359_12287_1_26 ec73359_12287_1_146 (ec73359_12287_1_326 q p) (ec73359_12287_1_740 q p)

private theorem ec73359_12287_1_748 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (ec73359_12287_1_49 q) ec73359_12287_1_341 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12287_1_235 q p) (ec73359_12287_1_49 q)) (Nat.add ec73359_12287_1_294 ec73359_12287_1_341) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_569 q p (ec73359_12287_1_235 q p) (ec73359_12287_1_49 q) ec73359_12287_1_294 ec73359_12287_1_341 (ec73359_12287_1_741 q p)

private theorem ec73359_12287_1_749 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12287_1_75 q) (ec73359_12287_1_174 q p)) ec73359_12287_1_452 → @Eq Real (ec73359_12287_1_235 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12287_1_75 q) (ec73359_12287_1_174 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_297 ec73359_12287_1_452) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_559 q p (ec73359_12287_1_235 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12287_1_75 q) (ec73359_12287_1_174 q p)) ec73359_12287_1_297 ec73359_12287_1_452 (ec73359_12287_1_739 q p)

private theorem ec73359_12287_1_750 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.mul (Nat.succ (nat_lit 102399)) ec73359_12287_1_440) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_562 q p ec73359_12287_1_440 Bool.false (nat_lit 102399) (ec73359_12287_1_744 q p)

private theorem ec73359_12287_1_751 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p)) (ec73359_12287_1_271 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12287_1_266 ec73359_12287_1_3) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_557 q p ec73359_12287_1_3 (ec73359_12287_1_271 q p) ec73359_12287_1_96 (ec73359_12287_1_746 q p)

private theorem ec73359_12287_1_752 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p) ec73359_12287_1_3 ec73359_12287_1_96 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_556 q p ec73359_12287_1_3 (ec73359_12287_1_271 q p) ec73359_12287_1_96 (ec73359_12287_1_746 q p)

private theorem ec73359_12287_1_753 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_12287_1_271 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12287_1_266 ec73359_12287_1_3) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_555 q p ec73359_12287_1_3 (ec73359_12287_1_271 q p) ec73359_12287_1_96 (ec73359_12287_1_746 q p)

private theorem ec73359_12287_1_754 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec73359_12287_1_146) (Nat.mul (nat_lit 100) ec73359_12287_1_290) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_572 q p (nat_lit 100) (ec73359_12287_1_747 q p)

private theorem ec73359_12287_1_755 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec73359_12287_1_146)) (Nat.mul (nat_lit 594) ec73359_12287_1_289) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_568 q p ec73359_12287_1_146 ec73359_12287_1_289 (nat_lit 594) (ec73359_12287_1_745 q p)

private theorem ec73359_12287_1_756 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec73359_12287_1_146) (Nat.mul (nat_lit 2) ec73359_12287_1_290) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_572 q p (nat_lit 2) (ec73359_12287_1_747 q p)

private theorem ec73359_12287_1_757 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) ec73359_12287_1_21 ec73359_12287_1_364 → @Eq Real ec73359_12287_1_21 ec73359_12287_1_146 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_289 ec73359_12287_1_364) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_560 q p ec73359_12287_1_146 ec73359_12287_1_21 ec73359_12287_1_289 ec73359_12287_1_364 (ec73359_12287_1_745 q p)

private theorem ec73359_12287_1_758 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p)) ec73359_12287_1_46 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12287_1_266 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_557 q p (nat_lit 1) ec73359_12287_1_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 15484204)) (ec73359_12287_1_752 q p)

private theorem ec73359_12287_1_759 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_12287_1_46) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12287_1_266 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_555 q p (nat_lit 1) ec73359_12287_1_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 15484204)) (ec73359_12287_1_752 q p)

private theorem ec73359_12287_1_760 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) ec73359_12287_1_168 ec73359_12287_1_296 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12287_1_271 q p) ec73359_12287_1_168) (Nat.add ec73359_12287_1_278 ec73359_12287_1_296) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_569 q p (ec73359_12287_1_271 q p) ec73359_12287_1_168 ec73359_12287_1_278 ec73359_12287_1_296 (ec73359_12287_1_751 q p)

private theorem ec73359_12287_1_761 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) ec73359_12287_1_54 ec73359_12287_1_388 → @LE.le Real Real.instLE ec73359_12287_1_163 ec73359_12287_1_54 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_298 ec73359_12287_1_388) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_564 q p ec73359_12287_1_163 ec73359_12287_1_54 ec73359_12287_1_298 ec73359_12287_1_388 (ec73359_12287_1_755 q p)

private theorem ec73359_12287_1_762 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12287_1_235 q p) (ec73359_12287_1_49 q)) ec73359_12287_1_414 → @Eq Real (ec73359_12287_1_271 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12287_1_235 q p) (ec73359_12287_1_49 q)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_279 ec73359_12287_1_414) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_559 q p (ec73359_12287_1_271 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12287_1_235 q p) (ec73359_12287_1_49 q)) ec73359_12287_1_279 ec73359_12287_1_414 (ec73359_12287_1_753 q p)

private theorem ec73359_12287_1_763 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec73359_12287_1_73 q p) (ec73359_12287_1_56 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_359 ec73359_12287_1_348) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_675 q p (ec73359_12287_1_679 q p)

private theorem ec73359_12287_1_764 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_359 ec73359_12287_1_348) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_763 q p (ec73359_12287_1_39 q p)

private theorem ec73359_12287_1_765 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec73359_12287_1_46)) (Nat.mul (nat_lit 69) ec73359_12287_1_272) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_568 q p ec73359_12287_1_46 ec73359_12287_1_272 (nat_lit 69) (ec73359_12287_1_759 q p)

private theorem ec73359_12287_1_766 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) ec73359_12287_1_46) (Nat.mul (nat_lit 8) ec73359_12287_1_276) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_565 q p ec73359_12287_1_46 ec73359_12287_1_276 (nat_lit 8) (ec73359_12287_1_758 q p)

private theorem ec73359_12287_1_767 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_490 q p) (Nat.add ec73359_12287_1_403 ec73359_12287_1_469) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_654 q p (ec73359_12287_1_706 q p)

private theorem ec73359_12287_1_768 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.mul (Nat.succ (nat_lit 102399)) ec73359_12287_1_437) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_562 q p ec73359_12287_1_437 Bool.false (nat_lit 102399) (ec73359_12287_1_764 q p)

private theorem ec73359_12287_1_769 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73359_12287_1_46 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add (nat_lit 0) ec73359_12287_1_276) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_563 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73359_12287_1_46 (nat_lit 0) ec73359_12287_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec73359_12287_1_554 q p)) (ec73359_12287_1_758 q p)

private theorem ec73359_12287_1_770 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add (nat_lit 0) ec73359_12287_1_276) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_769 q p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec73359_12287_1_771 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) ec73359_12287_1_159 ec73359_12287_1_292 → @LT.lt Real Real.instLT ec73359_12287_1_77 ec73359_12287_1_159 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_280 ec73359_12287_1_292) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_563 q p ec73359_12287_1_77 ec73359_12287_1_159 ec73359_12287_1_280 ec73359_12287_1_292 (ec73359_12287_1_765 q p)

private theorem ec73359_12287_1_772 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_490 q p) ec73359_12287_1_516 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_490 q p) (Nat.add ec73359_12287_1_501 ec73359_12287_1_516) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_493 q p ec73359_12287_1_501 ec73359_12287_1_516 Bool.true Bool.false (ec73359_12287_1_767 q p)

private theorem ec73359_12287_1_773 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.mul (Nat.succ (nat_lit 304350)) ec73359_12287_1_283) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_562 q p ec73359_12287_1_283 Bool.true (nat_lit 304350) (ec73359_12287_1_770 q p)

private theorem ec73359_12287_1_774 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) ec73359_12287_1_461 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_439 ec73359_12287_1_461) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_561 q p ec73359_12287_1_439 ec73359_12287_1_461 Bool.false Bool.false (ec73359_12287_1_768 q p)

private theorem ec73359_12287_1_775 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec73359_12287_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_12287_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_354 ec73359_12287_1_346) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_684 q p (ec73359_12287_1_688 q p)

private theorem ec73359_12287_1_776 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_354 ec73359_12287_1_346) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_775 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv Bool.false (nat_lit 4))

private theorem ec73359_12287_1_777 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) ec73359_12287_1_404 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_291 ec73359_12287_1_404) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_561 q p ec73359_12287_1_291 ec73359_12287_1_404 Bool.true Bool.true (ec73359_12287_1_773 q p)

private theorem ec73359_12287_1_778 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12287_1_73 q p) ec73359_12287_1_16)) (Nat.add ec73359_12287_1_351 ec73359_12287_1_345) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_685 q p (ec73359_12287_1_689 q p)

private theorem ec73359_12287_1_779 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.mul (Nat.succ (nat_lit 102399)) ec73359_12287_1_433) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_562 q p ec73359_12287_1_433 Bool.false (nat_lit 102399) (ec73359_12287_1_776 q p)

private theorem ec73359_12287_1_780 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (ec73359_12287_1_232 q p) ec73359_12287_1_319 → @Eq Real (ec73359_12287_1_232 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12287_1_73 q p) ec73359_12287_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_430 ec73359_12287_1_319) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_560 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12287_1_73 q p) ec73359_12287_1_16) (ec73359_12287_1_232 q p) ec73359_12287_1_430 ec73359_12287_1_319 (ec73359_12287_1_778 q p)

private theorem ec73359_12287_1_781 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) ec73359_12287_1_441 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_436 ec73359_12287_1_441) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_561 q p ec73359_12287_1_436 ec73359_12287_1_441 Bool.false Bool.false (ec73359_12287_1_779 q p)

private theorem ec73359_12287_1_782 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_453 ec73359_12287_1_458) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_708 q p (ec73359_12287_1_683 q p)

private theorem ec73359_12287_1_783 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec73359_12287_1_163 ec73359_12287_1_54 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_298 ec73359_12287_1_388) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_761 q p (ec73359_12287_1_565 q p ec73359_12287_1_22 ec73359_12287_1_385 (nat_lit 256) (ec73359_12287_1_557 q p ec73359_12287_1_243 ec73359_12287_1_22 (ec73359_12287_1_545 q p) (ec73359_12287_1_604 q p)))

private theorem ec73359_12287_1_784 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_298 ec73359_12287_1_388) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_783 q p ec73359_12287_1_114

private theorem ec73359_12287_1_785 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_490 q p) (Nat.add ec73359_12287_1_485 ec73359_12287_1_473) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_692 q p (ec73359_12287_1_707 q p)

private theorem ec73359_12287_1_786 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.mul (Nat.succ (nat_lit 1349)) ec73359_12287_1_429) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_562 q p ec73359_12287_1_429 Bool.false (nat_lit 1349) (ec73359_12287_1_784 q p)

private theorem ec73359_12287_1_787 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) ec73359_12287_1_509 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_432 ec73359_12287_1_509) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_561 q p ec73359_12287_1_432 ec73359_12287_1_509 Bool.false Bool.false (ec73359_12287_1_786 q p)

private theorem ec73359_12287_1_788 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (ec73359_12287_1_269 q) (ec73359_12287_1_29 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_316 ec73359_12287_1_359) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_738 q p (ec73359_12287_1_663 q p)

private theorem ec73359_12287_1_789 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec73359_12287_1_234 (ec73359_12287_1_29 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_305 ec73359_12287_1_359) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_742 q p (ec73359_12287_1_663 q p)

private theorem ec73359_12287_1_790 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec73359_12287_1_21 ec73359_12287_1_146 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_289 ec73359_12287_1_364) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_757 q p (ec73359_12287_1_655 q p)

private theorem ec73359_12287_1_791 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_289 ec73359_12287_1_364) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_790 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

private theorem ec73359_12287_1_792 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec73359_12287_1_161 q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec73359_12287_1_49 q)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_344 ec73359_12287_1_334) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_709 q p (ec73359_12287_1_712 q p)

private theorem ec73359_12287_1_793 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_344 ec73359_12287_1_334) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_792 q p (ec73359_12287_1_121 q).2.1

private theorem ec73359_12287_1_794 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec73359_12287_1_24 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec73359_12287_1_42 ec73359_12287_1_19) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_447 ec73359_12287_1_337) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_715 q p (ec73359_12287_1_703 q p)

private theorem ec73359_12287_1_795 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_447 ec73359_12287_1_337) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_794 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000) (nat_lit 3) (nat_lit 2) (nat_lit 125) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true))

private theorem ec73359_12287_1_796 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_439 ec73359_12287_1_461) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_774 q p (ec73359_12287_1_628 q p)

private theorem ec73359_12287_1_797 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12287_1_161 q) ec73359_12287_1_24)) (Nat.add ec73359_12287_1_332 ec73359_12287_1_336) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_716 q p (ec73359_12287_1_702 q p)

private theorem ec73359_12287_1_798 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_305 ec73359_12287_1_359) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_789 q p (ec73359_12287_1_578 q p)

private theorem ec73359_12287_1_799 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.mul (Nat.succ (nat_lit 140799)) ec73359_12287_1_416) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_562 q p ec73359_12287_1_416 Bool.false (nat_lit 140799) (ec73359_12287_1_791 q p)

private theorem ec73359_12287_1_800 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.mul (Nat.succ (nat_lit 63999)) ec73359_12287_1_425) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_562 q p ec73359_12287_1_425 Bool.false (nat_lit 63999) (ec73359_12287_1_793 q p)

private theorem ec73359_12287_1_801 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast q) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_316 ec73359_12287_1_359) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (hB : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast q) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) ↦ ec73359_12287_1_788 q p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec73359_12287_1_264 q) (ec73359_12287_1_7 q p) hB (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4004) ec73359_12287_1_27 (ec73359_12287_1_356 q) (Nat.add ec73359_12287_1_120 ec73359_12287_1_141) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73359_12287_1_264 q) (nat_lit 0) (ec73359_12287_1_52 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec73359_12287_1_375 q)) (ec73359_12287_1_376 q (nat_lit 1) (ec73359_12287_1_264 q) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4004)) (ec73359_12287_1_480 q)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec73359_12287_1_375 q) ec73359_12287_1_120 ec73359_12287_1_141 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec73359_12287_1_375 q) ec73359_12287_1_99 Bool.true (nat_lit 999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec73359_12287_1_375 q) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73359_12287_1_151 q) (nat_lit 0) ec73359_12287_1_83 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec73359_12287_1_375 q)) (ec73359_12287_1_373 q ec73359_12287_1_14 (ec73359_12287_1_151 q) (ec73359_12287_1_286 q) (ec73359_12287_1_377 q)) (ec73359_12287_1_571 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec73359_12287_1_375 q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec73359_12287_1_151 q)) (ec73359_12287_1_264 q) ec73359_12287_1_100 ec73359_12287_1_64 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec73359_12287_1_375 q) (ec73359_12287_1_151 q) ec73359_12287_1_79 (nat_lit 1000) (ec73359_12287_1_376 q ec73359_12287_1_14 (ec73359_12287_1_151 q) (ec73359_12287_1_286 q) (ec73359_12287_1_377 q))) (ec73359_12287_1_373 q (nat_lit 1) (ec73359_12287_1_264 q) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4004)) (ec73359_12287_1_480 q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec73359_12287_1_264 q) (ec73359_12287_1_151 q) Bool.false (nat_lit 1000) (nat_lit 0) (ec73359_12287_1_262 q))))))

private theorem ec73359_12287_1_802 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec73359_12287_1_235 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12287_1_75 q) (ec73359_12287_1_174 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_297 ec73359_12287_1_452) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_749 q p (ec73359_12287_1_667 q p)

private theorem ec73359_12287_1_803 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.mul (Nat.succ (nat_lit 63999)) ec73359_12287_1_478) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_562 q p ec73359_12287_1_478 Bool.false (nat_lit 63999) (ec73359_12287_1_795 q p)

private theorem ec73359_12287_1_804 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (ec73359_12287_1_269 q) ec73359_12287_1_311 → @Eq Real (ec73359_12287_1_269 q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12287_1_161 q) ec73359_12287_1_24) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_419 ec73359_12287_1_311) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_560 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12287_1_161 q) ec73359_12287_1_24) (ec73359_12287_1_269 q) ec73359_12287_1_419 ec73359_12287_1_311 (ec73359_12287_1_797 q p)

private theorem ec73359_12287_1_805 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.mul (Nat.succ (nat_lit 38399)) ec73359_12287_1_418) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_562 q p ec73359_12287_1_418 Bool.false (nat_lit 38399) (ec73359_12287_1_798 q p)

private theorem ec73359_12287_1_806 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) ec73359_12287_1_506 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_420 ec73359_12287_1_506) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_561 q p ec73359_12287_1_420 ec73359_12287_1_506 Bool.false Bool.false (ec73359_12287_1_799 q p)

private theorem ec73359_12287_1_807 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast q) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.mul (Nat.succ (nat_lit 63999)) ec73359_12287_1_421) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (hB : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast q) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) ↦ ec73359_12287_1_562 q p ec73359_12287_1_421 Bool.false (nat_lit 63999) (ec73359_12287_1_801 q p hB)

private theorem ec73359_12287_1_808 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) ec73359_12287_1_504 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_428 ec73359_12287_1_504) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_561 q p ec73359_12287_1_428 ec73359_12287_1_504 Bool.false Bool.false (ec73359_12287_1_800 q p)

private theorem ec73359_12287_1_809 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) ec73359_12287_1_476 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_422 ec73359_12287_1_476) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_561 q p ec73359_12287_1_422 ec73359_12287_1_476 Bool.false Bool.false (ec73359_12287_1_805 q p)

private theorem ec73359_12287_1_810 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) ec73359_12287_1_500 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_479 ec73359_12287_1_500) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_561 q p ec73359_12287_1_479 ec73359_12287_1_500 Bool.false Bool.false (ec73359_12287_1_803 q p)

private theorem ec73359_12287_1_811 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast q) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) ec73359_12287_1_443 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_426 ec73359_12287_1_443) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (hB : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast q) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) ↦ ec73359_12287_1_561 q p ec73359_12287_1_426 ec73359_12287_1_443 Bool.false Bool.true (ec73359_12287_1_807 q p hB)

private theorem ec73359_12287_1_812 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_297 ec73359_12287_1_452) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_802 q p ((ec73359_12287_1_202 q p).2.2.2.2.2.2.2.2.2.2.1 (ec73359_12287_1_597 q p))

private theorem ec73359_12287_1_813 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.mul (Nat.succ (nat_lit 102399)) ec73359_12287_1_475) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_562 q p ec73359_12287_1_475 Bool.false (nat_lit 102399) (ec73359_12287_1_812 q p)

private theorem ec73359_12287_1_814 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12287_1_235 q p) (ec73359_12287_1_49 q)) (Nat.add ec73359_12287_1_294 ec73359_12287_1_341) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_748 q p (ec73359_12287_1_696 q p)

private theorem ec73359_12287_1_815 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec73359_12287_1_20 ec73359_12287_1_108 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_444 ec73359_12287_1_328) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_730 q p (ec73359_12287_1_719 q p)

private theorem ec73359_12287_1_816 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_444 ec73359_12287_1_328) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_815 q p ec73359_12287_1_112

private theorem ec73359_12287_1_817 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.mul (Nat.succ (nat_lit 38399)) ec73359_12287_1_474) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_562 q p ec73359_12287_1_474 Bool.false (nat_lit 38399) (ec73359_12287_1_816 q p)

private theorem ec73359_12287_1_818 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (ec73359_12287_1_232 q p) (ec73359_12287_1_427 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_321 ec73359_12287_1_323) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_734 q p (ec73359_12287_1_722 q p)

private theorem ec73359_12287_1_819 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec73359_12287_1_234 ec73359_12287_1_20 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_327 ec73359_12287_1_304) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_721 q p (ec73359_12287_1_736 q p)

private theorem ec73359_12287_1_820 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_327 ec73359_12287_1_304) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_819 q p ec73359_12287_1_339

private theorem ec73359_12287_1_821 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12287_1_49 q) ec73359_12287_1_74) (Nat.add ec73359_12287_1_341 ec73359_12287_1_281) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_701 q p (ec73359_12287_1_766 q p)

private theorem ec73359_12287_1_822 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.mul (Nat.succ (nat_lit 38399)) ec73359_12287_1_409) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_562 q p ec73359_12287_1_409 Bool.false (nat_lit 38399) (ec73359_12287_1_820 q p)

private theorem ec73359_12287_1_823 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) ec73359_12287_1_477 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_413 ec73359_12287_1_477) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_561 q p ec73359_12287_1_413 ec73359_12287_1_477 Bool.false Bool.false (ec73359_12287_1_822 q p)

private theorem ec73359_12287_1_824 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec73359_12287_1_232 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12287_1_73 q p) ec73359_12287_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_430 ec73359_12287_1_319) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_780 q p (ec73359_12287_1_726 q p)

private theorem ec73359_12287_1_825 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_12287_1_554 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12287_1_271 q p) ec73359_12287_1_168) (Nat.add ec73359_12287_1_278 ec73359_12287_1_296) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_760 q p (ec73359_12287_1_756 q p)

private theorem ec73359_12287_1_826 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_430 ec73359_12287_1_319) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_824 q p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec73359_12287_1_219 q p) (ec73359_12287_1_50 q p) Bool.false (nat_lit 1) (nat_lit 4) (ec73359_12287_1_302 q p) (@Eq.refl Bool Bool.true)).1 (ec73359_12287_1_580 q p))

private theorem ec73359_12287_1_827 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec73359_12287_1_75 q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12287_1_49 q) ec73359_12287_1_74) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_381 ec73359_12287_1_410) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_649 q p (ec73359_12287_1_821 q p)

private theorem ec73359_12287_1_828 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT ec73359_12287_1_77 ec73359_12287_1_159 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_280 ec73359_12287_1_292) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_771 q p (ec73359_12287_1_754 q p)

private theorem ec73359_12287_1_829 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_280 ec73359_12287_1_292) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_828 q p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

private theorem ec73359_12287_1_830 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.mul (Nat.succ (nat_lit 102399)) ec73359_12287_1_468) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_562 q p ec73359_12287_1_468 Bool.false (nat_lit 102399) (ec73359_12287_1_826 q p)

private theorem ec73359_12287_1_831 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.mul (Nat.succ (nat_lit 7378)) ec73359_12287_1_402) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_562 q p ec73359_12287_1_402 Bool.true (nat_lit 7378) (ec73359_12287_1_829 q p)

private theorem ec73359_12287_1_832 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) ec73359_12287_1_415 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_470 ec73359_12287_1_415) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_561 q p ec73359_12287_1_470 ec73359_12287_1_415 Bool.false Bool.true (ec73359_12287_1_830 q p)

private theorem ec73359_12287_1_833 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_381 ec73359_12287_1_410) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_827 q p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_growth Bool.false (ec73359_12287_1_49 q)).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73359_12287_1_49 q) (ec73359_12287_1_585 q p)))

private theorem ec73359_12287_1_834 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.mul (Nat.succ (nat_lit 25599)) ec73359_12287_1_467) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_562 q p ec73359_12287_1_467 Bool.true (nat_lit 25599) (ec73359_12287_1_833 q p)

private theorem ec73359_12287_1_835 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_436 ec73359_12287_1_441) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_781 q p (ec73359_12287_1_750 q p)

private theorem ec73359_12287_1_836 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec73359_12287_1_269 q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12287_1_161 q) ec73359_12287_1_24) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_419 ec73359_12287_1_311) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_804 q p (ec73359_12287_1_733 q p)

private theorem ec73359_12287_1_837 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_419 ec73359_12287_1_311) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_836 q p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec73359_12287_1_264 q) (ec73359_12287_1_151 q) Bool.false (nat_lit 1000) (nat_lit 1) (ec73359_12287_1_262 q) (@Eq.refl Bool Bool.true)).1 (ec73359_12287_1_571 q p))

private theorem ec73359_12287_1_838 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_490 q p) (Nat.add ec73359_12287_1_501 ec73359_12287_1_516) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_772 q p (ec73359_12287_1_785 q p)

private theorem ec73359_12287_1_839 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.mul (Nat.succ (nat_lit 63999)) ec73359_12287_1_464) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_562 q p ec73359_12287_1_464 Bool.false (nat_lit 63999) (ec73359_12287_1_837 q p)

private theorem ec73359_12287_1_840 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) ec73359_12287_1_503 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_465 ec73359_12287_1_503) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_561 q p ec73359_12287_1_465 ec73359_12287_1_503 Bool.false Bool.true (ec73359_12287_1_839 q p)

private theorem ec73359_12287_1_841 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec73359_12287_1_271 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12287_1_235 q p) (ec73359_12287_1_49 q)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_279 ec73359_12287_1_414) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_762 q p (ec73359_12287_1_814 q p)

private theorem ec73359_12287_1_842 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_420 ec73359_12287_1_506) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_806 q p (ec73359_12287_1_782 q p)

private theorem ec73359_12287_1_843 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (ec73359_12287_1_270 q p) (ec73359_12287_1_73 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_636 q p (ec73359_12287_1_838 q p)

private theorem ec73359_12287_1_844 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) ec73359_12287_1_518 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_515 ec73359_12287_1_518) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_561 q p ec73359_12287_1_515 ec73359_12287_1_518 Bool.false Bool.false (ec73359_12287_1_842 q p)

private theorem ec73359_12287_1_845 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec73359_12287_1_50 q p) (ec73359_12287_1_178 q p) → False :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec73359_12287_1_50 q p) (ec73359_12287_1_178 q p)) (ec73359_12287_1_73 q p) (ec73359_12287_1_270 q p) (ec73359_12287_1_35 (nat_lit 7) (ec73359_12287_1_50 q p) (ec73359_12287_1_166 q p) (ec73359_12287_1_580 q p)) (ec73359_12287_1_843 q p)

private theorem ec73359_12287_1_846 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (ec73359_12287_1_178 q p) (ec73359_12287_1_50 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec73359_12287_1_50 q p) (ec73359_12287_1_178 q p) (ec73359_12287_1_845 q p)

private theorem ec73359_12287_1_847 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_279 ec73359_12287_1_414) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_841 q p ((ec73359_12287_1_249 q p).2.2.2.2.2.2.2.2.2.2.1 ((ec73359_12287_1_249 q p).1 (ec73359_12287_1_597 q p) (ec73359_12287_1_570 q p)))

private theorem ec73359_12287_1_848 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.mul (Nat.succ (nat_lit 102399)) ec73359_12287_1_456) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_562 q p ec73359_12287_1_456 Bool.false (nat_lit 102399) (ec73359_12287_1_847 q p)

private theorem ec73359_12287_1_849 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) ec73359_12287_1_510 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_459 ec73359_12287_1_510) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_561 q p ec73359_12287_1_459 ec73359_12287_1_510 Bool.false Bool.true (ec73359_12287_1_848 q p)

private theorem ec73359_12287_1_850 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (ec73359_12287_1_427 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12287_1_271 q p) ec73359_12287_1_168) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_324 ec73359_12287_1_401) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_729 q p (ec73359_12287_1_825 q p)

private theorem ec73359_12287_1_851 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_428 ec73359_12287_1_504) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_808 q p (ec73359_12287_1_796 q p)

private theorem ec73359_12287_1_852 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_521 q p) (Nat.add ec73359_12287_1_173 ec73359_12287_1_196) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_620 q p (ec73359_12287_1_846 q p)

private theorem ec73359_12287_1_853 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_422 ec73359_12287_1_476) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_809 q p (ec73359_12287_1_813 q p)

private theorem ec73359_12287_1_854 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_291 ec73359_12287_1_404) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_777 q p (ec73359_12287_1_831 q p)

private theorem ec73359_12287_1_855 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_521 q p) (Nat.add ec73359_12287_1_190 ec73359_12287_1_295) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_528 q p ec73359_12287_1_190 ec73359_12287_1_295 Bool.true Bool.true (ec73359_12287_1_530 q p ec73359_12287_1_180 Bool.true (nat_lit 63) (ec73359_12287_1_529 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73359_12287_1_166 q p) (nat_lit 0) ec73359_12287_1_165 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec73359_12287_1_521 q p)) (ec73359_12287_1_606 q p) (ec73359_12287_1_581 q p))) (ec73359_12287_1_852 q p)

private theorem ec73359_12287_1_856 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_413 ec73359_12287_1_477) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_823 q p (ec73359_12287_1_817 q p)

private theorem ec73359_12287_1_857 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_479 ec73359_12287_1_500) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_810 q p (ec73359_12287_1_835 q p)

private theorem ec73359_12287_1_858 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_521 q p) (Nat.add ec73359_12287_1_400 ec73359_12287_1_371) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_717 q p (ec73359_12287_1_855 q p)

private theorem ec73359_12287_1_859 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_454 ec73359_12287_1_507) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_705 q p (ec73359_12287_1_856 q p)

private theorem ec73359_12287_1_860 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) ec73359_12287_1_534 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_531 ec73359_12287_1_534) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_561 q p ec73359_12287_1_531 ec73359_12287_1_534 Bool.false Bool.false (ec73359_12287_1_859 q p)

private theorem ec73359_12287_1_861 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_432 ec73359_12287_1_509) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_787 q p (ec73359_12287_1_853 q p)

private theorem ec73359_12287_1_862 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast q) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_426 ec73359_12287_1_443) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (hB : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast q) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) ↦ ec73359_12287_1_811 q p hB (ec73359_12287_1_854 q p)

private theorem ec73359_12287_1_863 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast q) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) ec73359_12287_1_514 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_487 ec73359_12287_1_514) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (hB : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast q) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) ↦ ec73359_12287_1_561 q p ec73359_12287_1_487 ec73359_12287_1_514 Bool.true Bool.false (ec73359_12287_1_862 q p hB)

private theorem ec73359_12287_1_864 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_515 ec73359_12287_1_518) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_844 q p (ec73359_12287_1_861 q p)

private theorem ec73359_12287_1_865 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) ec73359_12287_1_552 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_549 ec73359_12287_1_552) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_561 q p ec73359_12287_1_549 ec73359_12287_1_552 Bool.false Bool.true (ec73359_12287_1_864 q p)

private theorem ec73359_12287_1_866 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast q) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_487 ec73359_12287_1_514) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (hB : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast q) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) ↦ ec73359_12287_1_863 q p hB (ec73359_12287_1_851 q p)

private theorem ec73359_12287_1_867 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast q) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) ec73359_12287_1_551 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_542 ec73359_12287_1_551) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (hB : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast q) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) ↦ ec73359_12287_1_561 q p ec73359_12287_1_542 ec73359_12287_1_551 Bool.true Bool.false (ec73359_12287_1_866 q p hB)

private theorem ec73359_12287_1_868 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_531 ec73359_12287_1_534) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_860 q p (ec73359_12287_1_857 q p)

private theorem ec73359_12287_1_869 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast q) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_542 ec73359_12287_1_551) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (hB : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast q) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) ↦ ec73359_12287_1_867 q p hB (ec73359_12287_1_868 q p)

private theorem ec73359_12287_1_870 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast q) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) ec73359_12287_1_584 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add ec73359_12287_1_582 ec73359_12287_1_584) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (hB : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast q) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) ↦ ec73359_12287_1_561 q p ec73359_12287_1_582 ec73359_12287_1_584 Bool.true Bool.true (ec73359_12287_1_869 q p hB)

private theorem ec73359_12287_1_872 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73359_12287_1_219 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_589 q p

private theorem ec73359_12287_1_874 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_561 q p

private theorem ec73359_12287_1_876 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_521 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_521 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_521 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_528 q p

private theorem ec73359_12287_1_877 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_12287_1_554 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_562 q p

private theorem ec73359_12287_1_878 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), Not (@LE.le Real Real.instLE (ec73359_12287_1_424 q p) (ec73359_12287_1_215 q p)) → @LT.lt Real Real.instLT (ec73359_12287_1_215 q p) (ec73359_12287_1_875 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Not (@LE.le Real Real.instLE (ec73359_12287_1_424 q p) (ec73359_12287_1_215 q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec73359_12287_1_875 q p) (ec73359_12287_1_215 q p) h

private theorem ec73359_12287_1_879 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast q) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) → Not (@LE.le Real Real.instLE (ec73359_12287_1_424 q p) (ec73359_12287_1_215 q p)) → False :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (hB : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast q) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) (h : Not (@LE.le Real Real.instLE (ec73359_12287_1_424 q p) (ec73359_12287_1_215 q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p) (Nat.add ec73359_12287_1_582 ec73359_12287_1_584) (ec73359_12287_1_870 q p hB (ec73359_12287_1_865 q p (ec73359_12287_1_874 q p ec73359_12287_1_532 ec73359_12287_1_535 Bool.true Bool.true (ec73359_12287_1_840 q p (ec73359_12287_1_832 q p (ec73359_12287_1_877 q p ec73359_12287_1_412 Bool.true (nat_lit 102399) (ec73359_12287_1_818 q p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec73359_12287_1_873 q p) (ec73359_12287_1_875 q p) (ec73359_12287_1_878 q p h) (ec73359_12287_1_872 q p)))))) (ec73359_12287_1_849 q p (ec73359_12287_1_874 q p ec73359_12287_1_449 ec73359_12287_1_471 Bool.false Bool.true (ec73359_12287_1_877 q p ec73359_12287_1_446 Bool.false (nat_lit 102399) (ec73359_12287_1_850 q p (ec73359_12287_1_35 (nat_lit 2) (ec73359_12287_1_875 q p) (ec73359_12287_1_265 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73359_12287_1_873 q p) (ec73359_12287_1_875 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73359_12287_1_873 q p) (ec73359_12287_1_872 q p)) (ec73359_12287_1_878 q p h)) (ec73359_12287_1_640 q p (ec73359_12287_1_876 q p ec73359_12287_1_483 ec73359_12287_1_463 Bool.true Bool.true (ec73359_12287_1_876 q p ec73359_12287_1_405 ec73359_12287_1_438 Bool.true Bool.false (ec73359_12287_1_876 q p ec73359_12287_1_300 ec73359_12287_1_301 Bool.true Bool.false (ec73359_12287_1_530 q p ec73359_12287_1_288 Bool.true (nat_lit 3) (ec73359_12287_1_612 q p (ec73359_12287_1_878 q p h))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec73359_12287_1_521 q p) (ec73359_12287_1_871 q p) (ec73359_12287_1_229 q p) ec73359_12287_1_191 ec73359_12287_1_184 (ec73359_12287_1_522 q p ec73359_12287_1_107 (ec73359_12287_1_871 q p) (ec73359_12287_1_502 q p) (ec73359_12287_1_587 q p)) (ec73359_12287_1_527 q p (ec73359_12287_1_873 q p) ec73359_12287_1_175 (nat_lit 4) (ec73359_12287_1_524 q p ec73359_12287_1_69 (ec73359_12287_1_873 q p) (ec73359_12287_1_417 q p) (ec73359_12287_1_599 q p))) (ec73359_12287_1_398 q p))) (ec73359_12287_1_682 q p)) (ec73359_12287_1_858 q p)))))) (ec73359_12287_1_834 q p)))))) (@Eq.refl Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
private lemma slope_est (hB : 1000 * (q : ℝ) ^ 2 ≤ p.B) :
    Real.log q - slope p ≤ p.B⁻¹ / 4 := by
  -- Trimming losses for the log integral.
  have e := endpoints p
  have he := p.eta_pos
  have hp : 0 < (q : ℝ) - 2 * p.eta := by linarith
  have h₁ : Real.log q - Real.log (q - 2 * p.eta) ≤ 2 * p.eta := by
    have hq : 0 < (q : ℝ) := by linarith
    rw [← Real.log_div hq.ne' hp.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hq hp)).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ hp]
    nlinarith
  have h₂ : Real.log (1 + 2 * p.eta) ≤ 2 * p.eta := by
    simpa using Real.log_le_sub_one_of_pos (show 0 < 1 + 2 * p.eta by positivity)
  calc
    _ = 3 * q * p.eta * Real.log q + beta p *
        (Real.log q - Real.log (q - 2 * p.eta) + Real.log (1 + 2 * p.eta)) := by
      unfold slope beta; ring
    _ ≤ 3 * q * p.eta * Real.log q + 1 * (4 * p.eta) := add_le_add le_rfl
      ((mul_le_mul_of_nonneg_left (by linarith) (beta_nonneg p)).trans
        (mul_le_mul_of_nonneg_right (beta_le p) (by positivity)))
    _ ≤ _ := by exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec73359_12287_1_424 q p) (ec73359_12287_1_215 q p)) (ec73359_12287_1_879 q p hB))

private lemma offset (hB : 1000 * (q : ℝ) ^ 2 ≤ p.B) :
    charge p + (p.c * (1 + p.sigma) - p.c) * linearGain p + finish p ≤
      Real.log q * coneIntegral - (p.B ^ 110)⁻¹ := by
  have h : apertureMass * (Real.log q - slope p) ≤ p.B⁻¹ / 4 :=
    (mul_le_mul_of_nonneg_left (slope_est p hB) apertureMass_pos.le).trans
      (mul_le_of_le_one_left (by have := p.B_pos; positivity) apertureMass_le_one)
  unfold linearGain
  linear_combination account p + strip_cost_q846 p +
    mul_le_mul_of_nonneg_left h (mul_pos p.c_pos p.sigma_pos).le

private theorem ec73359_13280_1_8 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B_ge q p

private theorem ec73359_13280_1_25 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec73359_13280_1_9 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_13280_1_9 q p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_13280_1_9 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec73359_13280_1_9 q p))) (And (@LT.lt Real Real.instLT (ec73359_13280_1_9 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec73359_13280_1_9 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_13280_1_9 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec73359_13280_1_9 q p))) (@LE.le Real Real.instLE (ec73359_13280_1_9 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec73359_13280_1_9 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec73359_13280_1_9 q p)

private theorem ec73359_13280_1_46 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec73359_13280_1_23) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec73359_13280_1_23 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec73359_13280_1_23 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec73359_13280_1_23 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec73359_13280_1_23 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec73359_13280_1_23

private theorem ec73359_13280_1_49 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec73359_13280_1_23) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73359_13280_1_23 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec73359_13280_1_23 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_13280_1_23 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec73359_13280_1_23

private theorem ec73359_13280_1_55 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec73359_13280_1_23), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73359_13280_1_23 s ec73359_13280_1_23 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec73359_13280_1_23

private theorem ec73359_13280_1_60 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec73359_13280_1_23) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73359_13280_1_23 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec73359_13280_1_23 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_13280_1_23 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec73359_13280_1_23

private theorem ec73359_13280_1_61 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec73359_13280_1_23) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73359_13280_1_23 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73359_13280_1_23 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec73359_13280_1_23

private theorem ec73359_13280_1_83 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Nat.cast Real Real.instNatCast q) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) q (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.q_ge q p)

private theorem ec73359_13280_1_97 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_13280_1_9 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec73359_13280_1_9 q p) ec73359_13280_1_21)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec73359_13280_1_9 q p) ec73359_13280_1_21)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec73359_13280_1_21 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_13280_1_9 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_13280_1_9 q p) → @LE.le Real Real.instLE (ec73359_13280_1_9 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec73359_13280_1_9 q p) ec73359_13280_1_21) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec73359_13280_1_9 q p) ec73359_13280_1_21 (@Eq.refl Bool Bool.true)).2

private theorem ec73359_13280_1_114 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec73359_13280_1_108 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_13280_1_108 q p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_13280_1_108 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec73359_13280_1_108 q p))) (And (@LT.lt Real Real.instLT (ec73359_13280_1_108 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec73359_13280_1_108 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_13280_1_108 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec73359_13280_1_108 q p))) (@LE.le Real Real.instLE (ec73359_13280_1_108 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec73359_13280_1_108 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec73359_13280_1_108 q p)

private theorem ec73359_13280_1_121 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_13280_1_118 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) OAI.NumberTheory.ExtendedRiemannHypothesis.apertureMass → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_13280_1_118 q p) OAI.NumberTheory.ExtendedRiemannHypothesis.apertureMass)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_13280_1_118 q p) → @LT.lt Real Real.instLT OAI.NumberTheory.ExtendedRiemannHypothesis.apertureMass (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_13280_1_118 q p) OAI.NumberTheory.ExtendedRiemannHypothesis.apertureMass) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec73359_13280_1_118 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) OAI.NumberTheory.ExtendedRiemannHypothesis.apertureMass → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_13280_1_118 q p) OAI.NumberTheory.ExtendedRiemannHypothesis.apertureMass) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec73359_13280_1_118 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT OAI.NumberTheory.ExtendedRiemannHypothesis.apertureMass (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_13280_1_118 q p) OAI.NumberTheory.ExtendedRiemannHypothesis.apertureMass)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_13280_1_118 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) OAI.NumberTheory.ExtendedRiemannHypothesis.apertureMass → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_13280_1_118 q p) OAI.NumberTheory.ExtendedRiemannHypothesis.apertureMass)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_13280_1_118 q p) → @LE.le Real Real.instLE OAI.NumberTheory.ExtendedRiemannHypothesis.apertureMass (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_13280_1_118 q p) OAI.NumberTheory.ExtendedRiemannHypothesis.apertureMass) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec73359_13280_1_118 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) OAI.NumberTheory.ExtendedRiemannHypothesis.apertureMass → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_13280_1_118 q p) OAI.NumberTheory.ExtendedRiemannHypothesis.apertureMass) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec73359_13280_1_118 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE OAI.NumberTheory.ExtendedRiemannHypothesis.apertureMass (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_13280_1_118 q p) OAI.NumberTheory.ExtendedRiemannHypothesis.apertureMass)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_13280_1_118 q p) → @LE.le Real Real.instLE (ec73359_13280_1_118 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_13280_1_118 q p) OAI.NumberTheory.ExtendedRiemannHypothesis.apertureMass) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) OAI.NumberTheory.ExtendedRiemannHypothesis.apertureMass → @LE.le Real Real.instLE OAI.NumberTheory.ExtendedRiemannHypothesis.apertureMass (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_13280_1_118 q p) OAI.NumberTheory.ExtendedRiemannHypothesis.apertureMass) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_13280_1_118 q p) OAI.NumberTheory.ExtendedRiemannHypothesis.apertureMass) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_13280_1_118 q p) OAI.NumberTheory.ExtendedRiemannHypothesis.apertureMass)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_13280_1_118 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false OAI.NumberTheory.ExtendedRiemannHypothesis.apertureMass))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_13280_1_118 q p) OAI.NumberTheory.ExtendedRiemannHypothesis.apertureMass) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_13280_1_118 q p) OAI.NumberTheory.ExtendedRiemannHypothesis.apertureMass)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_13280_1_118 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false OAI.NumberTheory.ExtendedRiemannHypothesis.apertureMass))))))))))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec73359_13280_1_118 q p) OAI.NumberTheory.ExtendedRiemannHypothesis.apertureMass

private theorem ec73359_13280_1_123 :
    ∀ (q : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec73359_13280_1_106 (ec73359_13280_1_15 q)) (ec73359_13280_1_15 q) Bool.false (nat_lit 100) (nat_lit 1) :=
  fun (q : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec73359_13280_1_106 (ec73359_13280_1_15 q) Bool.false (nat_lit 100) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100))

private theorem ec73359_13280_1_124 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec73359_13280_1_103 ec73359_13280_1_24) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec73359_13280_1_24) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec73359_13280_1_24) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec73359_13280_1_103 ec73359_13280_1_24 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

private theorem ec73359_13280_1_145 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73359_13280_1_23 ec73359_13280_1_135 ec73359_13280_1_23 ec73359_13280_1_135 :=
  ec73359_13280_1_55 ec73359_13280_1_135

private theorem ec73359_13280_1_146 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73359_13280_1_23 ec73359_13280_1_135 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec73359_13280_1_23 ec73359_13280_1_135) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_13280_1_23 d) :=
  ec73359_13280_1_49 ec73359_13280_1_135

private theorem ec73359_13280_1_147 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73359_13280_1_23 ec73359_13280_1_135 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec73359_13280_1_23 ec73359_13280_1_135) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_13280_1_23 d) :=
  ec73359_13280_1_60 ec73359_13280_1_135

private theorem ec73359_13280_1_152 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec73359_13280_1_28 ec73359_13280_1_138 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec73359_13280_1_28 ec73359_13280_1_138) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_13280_1_28 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 676) ec73359_13280_1_28 ec73359_13280_1_138

private theorem ec73359_13280_1_153 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec73359_13280_1_28 ec73359_13280_1_138 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec73359_13280_1_28 ec73359_13280_1_138) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_13280_1_28 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 676) ec73359_13280_1_28 ec73359_13280_1_138

private theorem ec73359_13280_1_155 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec73359_13280_1_28 ec73359_13280_1_138 ec73359_13280_1_28 ec73359_13280_1_138 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 676) ec73359_13280_1_28 ec73359_13280_1_138

private theorem ec73359_13280_1_168 :
    ∀ (q d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec73359_13280_1_22 (ec73359_13280_1_154 q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec73359_13280_1_22 (ec73359_13280_1_154 q)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_13280_1_22 d) :=
  fun (q : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 404) ec73359_13280_1_22 (ec73359_13280_1_154 q)

private theorem ec73359_13280_1_170 :
    ∀ (q : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec73359_13280_1_22 (ec73359_13280_1_154 q) ec73359_13280_1_22 (ec73359_13280_1_154 q) :=
  fun (q : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 404) ec73359_13280_1_22 (ec73359_13280_1_154 q)

private theorem ec73359_13280_1_176 :
    ∀ (q d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec73359_13280_1_22 (ec73359_13280_1_154 q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec73359_13280_1_22 (ec73359_13280_1_154 q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_13280_1_22 d) :=
  fun (q : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 404) ec73359_13280_1_22 (ec73359_13280_1_154 q)

private theorem ec73359_13280_1_185 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_13280_1_42 q p) ec73359_13280_1_113) (ec73359_13280_1_42 q p) Bool.false (nat_lit 1) (nat_lit 2) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec73359_13280_1_42 q p) ec73359_13280_1_113 Bool.false (nat_lit 1) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec73359_13280_1_100 Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))

private theorem ec73359_13280_1_189 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73359_13280_1_23 (ec73359_13280_1_171 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec73359_13280_1_23 (ec73359_13280_1_171 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_13280_1_23 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_49 (ec73359_13280_1_171 q p)

private theorem ec73359_13280_1_190 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73359_13280_1_23 (ec73359_13280_1_171 q p) ec73359_13280_1_23 (ec73359_13280_1_171 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_55 (ec73359_13280_1_171 q p)

private theorem ec73359_13280_1_191 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73359_13280_1_23 (ec73359_13280_1_171 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec73359_13280_1_23 (ec73359_13280_1_171 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_13280_1_23 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_60 (ec73359_13280_1_171 q p)

private theorem ec73359_13280_1_192 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec73359_13280_1_30 ec73359_13280_1_178 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec73359_13280_1_30 ec73359_13280_1_178) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_13280_1_30 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40004) ec73359_13280_1_30 ec73359_13280_1_178

private theorem ec73359_13280_1_195 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec73359_13280_1_30 ec73359_13280_1_178 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec73359_13280_1_30 ec73359_13280_1_178) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_13280_1_30 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40004) ec73359_13280_1_30 ec73359_13280_1_178

private theorem ec73359_13280_1_196 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec73359_13280_1_30 ec73359_13280_1_178 ec73359_13280_1_30 ec73359_13280_1_178 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40004) ec73359_13280_1_30 ec73359_13280_1_178

private theorem ec73359_13280_1_248 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73359_13280_1_23 ec73359_13280_1_135 ec73359_13280_1_7 ec73359_13280_1_90 :=
  ec73359_13280_1_61 ec73359_13280_1_135 ec73359_13280_1_7 ec73359_13280_1_100 ec73359_13280_1_90 ec73359_13280_1_145

private theorem ec73359_13280_1_251 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec73359_13280_1_28 ec73359_13280_1_138 ec73359_13280_1_3 ec73359_13280_1_86 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 676) ec73359_13280_1_28 ec73359_13280_1_138 ec73359_13280_1_3 ec73359_13280_1_111 ec73359_13280_1_86 ec73359_13280_1_155

private theorem ec73359_13280_1_261 :
    ∀ (q : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec73359_13280_1_22 (ec73359_13280_1_154 q) ec73359_13280_1_0 (ec73359_13280_1_73 q) :=
  fun (q : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 404) ec73359_13280_1_22 (ec73359_13280_1_154 q) ec73359_13280_1_0 (ec73359_13280_1_126 q) (ec73359_13280_1_73 q) (ec73359_13280_1_170 q)

private theorem ec73359_13280_1_276 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73359_13280_1_23 (ec73359_13280_1_171 q p) ec73359_13280_1_7 (ec73359_13280_1_143 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_61 (ec73359_13280_1_171 q p) ec73359_13280_1_7 (ec73359_13280_1_42 q p) (ec73359_13280_1_143 q p) (ec73359_13280_1_190 q p)

private theorem ec73359_13280_1_278 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec73359_13280_1_30 ec73359_13280_1_178 ec73359_13280_1_5 ec73359_13280_1_89 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40004) ec73359_13280_1_30 ec73359_13280_1_178 ec73359_13280_1_5 ec73359_13280_1_137 ec73359_13280_1_89 ec73359_13280_1_196

private theorem ec73359_13280_1_324 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3425208267196) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3425208267196) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3425208267196) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_13280_1_157 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p)

private theorem ec73359_13280_1_325 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p) ec73359_13280_1_157 (ec73359_13280_1_323 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p)

private theorem ec73359_13280_1_327 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3425208267196) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3425208267196) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3425208267196) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p)

private theorem ec73359_13280_1_328 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3425208267196) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3425208267196) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3425208267196) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_13280_1_157 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p)

private theorem ec73359_13280_1_329 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec73359_13280_1_326 q p)

private theorem ec73359_13280_1_330 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec73359_13280_1_326 q p)

private theorem ec73359_13280_1_331 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec73359_13280_1_326 q p)

private theorem ec73359_13280_1_332 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec73359_13280_1_326 q p)

private theorem ec73359_13280_1_333 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec73359_13280_1_326 q p)

private theorem ec73359_13280_1_334 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec73359_13280_1_326 q p)

private theorem ec73359_13280_1_335 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec73359_13280_1_326 q p)

private theorem ec73359_13280_1_336 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec73359_13280_1_326 q p)

private theorem ec73359_13280_1_337 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec73359_13280_1_326 q p)

private theorem ec73359_13280_1_338 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec73359_13280_1_326 q p)

private theorem ec73359_13280_1_339 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec73359_13280_1_326 q p)

private theorem ec73359_13280_1_340 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_13280_1_16) ec73359_13280_1_166 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec73359_13280_1_16)) (Nat.mul n ec73359_13280_1_166) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_339 q p ec73359_13280_1_16 ec73359_13280_1_166

private theorem ec73359_13280_1_341 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_13280_1_14) ec73359_13280_1_187 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec73359_13280_1_14)) (Nat.mul n ec73359_13280_1_187) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_339 q p ec73359_13280_1_14 ec73359_13280_1_187

private theorem ec73359_13280_1_343 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73359_13280_1_100 :=
  ec73359_13280_1_46 ec73359_13280_1_135 (Nat.add ec73359_13280_1_94 ec73359_13280_1_107) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73359_13280_1_100 (nat_lit 0) ec73359_13280_1_76 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec73359_13280_1_148) (ec73359_13280_1_147 ec73359_13280_1_7 ec73359_13280_1_100 ec73359_13280_1_90 ec73359_13280_1_145) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec73359_13280_1_148 ec73359_13280_1_94 ec73359_13280_1_107 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec73359_13280_1_148 ec73359_13280_1_74 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec73359_13280_1_148 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73359_13280_1_39 (nat_lit 0) ec73359_13280_1_52 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec73359_13280_1_148) (ec73359_13280_1_146 (nat_lit 1) ec73359_13280_1_39 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec73359_13280_1_248) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec73359_13280_1_148 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec73359_13280_1_39) ec73359_13280_1_100 ec73359_13280_1_78 ec73359_13280_1_79 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec73359_13280_1_148 ec73359_13280_1_39 ec73359_13280_1_54 (nat_lit 2) (ec73359_13280_1_147 (nat_lit 1) ec73359_13280_1_39 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec73359_13280_1_248)) (ec73359_13280_1_146 ec73359_13280_1_7 ec73359_13280_1_100 ec73359_13280_1_90 ec73359_13280_1_145) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec73359_13280_1_100 ec73359_13280_1_39 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))

private theorem ec73359_13280_1_344 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73359_13280_1_15 q) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73359_13280_1_100 (ec73359_13280_1_15 q) ec73359_13280_1_343 (ec73359_13280_1_83 q p)

private theorem ec73359_13280_1_347 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73359_13280_1_137 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40004) ec73359_13280_1_30 ec73359_13280_1_178 (Nat.add ec73359_13280_1_93 ec73359_13280_1_105) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73359_13280_1_137 (nat_lit 0) (ec73359_13280_1_41 ec73359_13280_1_5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec73359_13280_1_198) (ec73359_13280_1_195 ec73359_13280_1_5 ec73359_13280_1_137 ec73359_13280_1_89 ec73359_13280_1_196) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec73359_13280_1_198 ec73359_13280_1_93 ec73359_13280_1_105 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec73359_13280_1_198 ec73359_13280_1_80 Bool.true (nat_lit 9999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec73359_13280_1_198 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73359_13280_1_39 (nat_lit 0) ec73359_13280_1_48 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec73359_13280_1_198) (ec73359_13280_1_192 (nat_lit 1) ec73359_13280_1_39 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec73359_13280_1_278) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec73359_13280_1_198 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) ec73359_13280_1_39) ec73359_13280_1_137 ec73359_13280_1_70 ec73359_13280_1_77 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec73359_13280_1_198 ec73359_13280_1_39 ec73359_13280_1_57 (nat_lit 10000) (ec73359_13280_1_195 (nat_lit 1) ec73359_13280_1_39 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec73359_13280_1_278)) (ec73359_13280_1_192 ec73359_13280_1_5 ec73359_13280_1_137 ec73359_13280_1_89 ec73359_13280_1_196) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec73359_13280_1_137 ec73359_13280_1_39 Bool.false (nat_lit 10000) (nat_lit 0) ec73359_13280_1_124)))

private theorem ec73359_13280_1_348 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73359_13280_1_9 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73359_13280_1_137 (ec73359_13280_1_9 q p) ec73359_13280_1_347 (ec73359_13280_1_8 q p)

private theorem ec73359_13280_1_349 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec73359_13280_1_9 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec73359_13280_1_25 q p).2.1 (ec73359_13280_1_348 q p)

private theorem ec73359_13280_1_351 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p) ec73359_13280_1_149 (ec73359_13280_1_322 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_327 q p ec73359_13280_1_149 ec73359_13280_1_20 (ec73359_13280_1_322 q p) (ec73359_13280_1_325 q p)

private theorem ec73359_13280_1_352 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73359_13280_1_133 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_46 (ec73359_13280_1_171 q p) (Nat.add ec73359_13280_1_84 ec73359_13280_1_101) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73359_13280_1_133 q p) (nat_lit 0) ec73359_13280_1_54 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec73359_13280_1_188 q p)) (ec73359_13280_1_191 q p (nat_lit 1) (ec73359_13280_1_133 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec73359_13280_1_276 q p)) (nat_lit 1) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec73359_13280_1_188 q p) ec73359_13280_1_84 ec73359_13280_1_101 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec73359_13280_1_188 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73359_13280_1_42 q p) (nat_lit 0) ec73359_13280_1_79 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec73359_13280_1_188 q p)) (ec73359_13280_1_189 q p ec73359_13280_1_7 (ec73359_13280_1_42 q p) (ec73359_13280_1_143 q p) (ec73359_13280_1_190 q p)) (ec73359_13280_1_349 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec73359_13280_1_188 q p) (ec73359_13280_1_42 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec73359_13280_1_133 q p)) ec73359_13280_1_76 ec73359_13280_1_67 (ec73359_13280_1_191 q p ec73359_13280_1_7 (ec73359_13280_1_42 q p) (ec73359_13280_1_143 q p) (ec73359_13280_1_190 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec73359_13280_1_188 q p) (ec73359_13280_1_133 q p) ec73359_13280_1_52 (nat_lit 2) (ec73359_13280_1_189 q p (nat_lit 1) (ec73359_13280_1_133 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec73359_13280_1_276 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec73359_13280_1_133 q p) (ec73359_13280_1_42 q p) Bool.false (nat_lit 1) (nat_lit 1) (ec73359_13280_1_185 q p))))

private theorem ec73359_13280_1_353 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p) ec73359_13280_1_144 (ec73359_13280_1_320 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_327 q p ec73359_13280_1_144 ec73359_13280_1_18 (ec73359_13280_1_320 q p) (ec73359_13280_1_351 q p)

private theorem ec73359_13280_1_354 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p) ec73359_13280_1_142 (ec73359_13280_1_319 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_327 q p ec73359_13280_1_142 ec73359_13280_1_19 (ec73359_13280_1_319 q p) (ec73359_13280_1_353 q p)

private theorem ec73359_13280_1_355 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p) ec73359_13280_1_139 (ec73359_13280_1_317 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_327 q p ec73359_13280_1_139 (ec73359_13280_1_140 q p) (ec73359_13280_1_317 q p) (ec73359_13280_1_354 q p)

private theorem ec73359_13280_1_356 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p) ec73359_13280_1_136 (ec73359_13280_1_315 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_327 q p ec73359_13280_1_136 (ec73359_13280_1_129 q) (ec73359_13280_1_315 q p) (ec73359_13280_1_355 q p)

private theorem ec73359_13280_1_357 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) (ec73359_13280_1_27 q p) ec73359_13280_1_216 → @LE.le Real Real.instLE (ec73359_13280_1_129 q) (ec73359_13280_1_27 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_228 ec73359_13280_1_216) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_332 q p (ec73359_13280_1_129 q) (ec73359_13280_1_27 q p) ec73359_13280_1_228 ec73359_13280_1_216 (ec73359_13280_1_328 q p ec73359_13280_1_136 (ec73359_13280_1_129 q) (ec73359_13280_1_315 q p) (ec73359_13280_1_355 q p))

private theorem ec73359_13280_1_358 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_13280_1_141) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_13280_1_157 ec73359_13280_1_130) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_328 q p ec73359_13280_1_130 ec73359_13280_1_141 (ec73359_13280_1_312 q p) (ec73359_13280_1_356 q p)

private theorem ec73359_13280_1_359 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p) ec73359_13280_1_130 (ec73359_13280_1_312 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_327 q p ec73359_13280_1_130 ec73359_13280_1_141 (ec73359_13280_1_312 q p) (ec73359_13280_1_356 q p)

private theorem ec73359_13280_1_360 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p)) ec73359_13280_1_141 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_13280_1_157 ec73359_13280_1_130) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_324 q p ec73359_13280_1_130 ec73359_13280_1_141 (ec73359_13280_1_312 q p) (ec73359_13280_1_356 q p)

private theorem ec73359_13280_1_361 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) (ec73359_13280_1_27 q p) ec73359_13280_1_216 → @LE.le Real Real.instLE ec73359_13280_1_141 (ec73359_13280_1_27 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_224 ec73359_13280_1_216) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_332 q p ec73359_13280_1_141 (ec73359_13280_1_27 q p) ec73359_13280_1_224 ec73359_13280_1_216 (ec73359_13280_1_358 q p)

private theorem ec73359_13280_1_362 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p)) (ec73359_13280_1_115 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_13280_1_157 ec73359_13280_1_128) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_324 q p ec73359_13280_1_128 (ec73359_13280_1_115 q p) (ec73359_13280_1_309 q p) (ec73359_13280_1_359 q p)

private theorem ec73359_13280_1_363 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_13280_1_115 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_13280_1_157 ec73359_13280_1_128) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_328 q p ec73359_13280_1_128 (ec73359_13280_1_115 q p) (ec73359_13280_1_309 q p) (ec73359_13280_1_359 q p)

private theorem ec73359_13280_1_364 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p) ec73359_13280_1_128 (ec73359_13280_1_309 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_327 q p ec73359_13280_1_128 (ec73359_13280_1_115 q p) (ec73359_13280_1_309 q p) (ec73359_13280_1_359 q p)

private theorem ec73359_13280_1_365 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p)) ec73359_13280_1_1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_13280_1_157 ec73359_13280_1_125) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_324 q p ec73359_13280_1_125 ec73359_13280_1_1 (ec73359_13280_1_306 q p) (ec73359_13280_1_364 q p)

private theorem ec73359_13280_1_366 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p) ec73359_13280_1_125 (ec73359_13280_1_306 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_327 q p ec73359_13280_1_125 ec73359_13280_1_1 (ec73359_13280_1_306 q p) (ec73359_13280_1_364 q p)

private theorem ec73359_13280_1_367 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_13280_1_1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_13280_1_157 ec73359_13280_1_125) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_328 q p ec73359_13280_1_125 ec73359_13280_1_1 (ec73359_13280_1_306 q p) (ec73359_13280_1_364 q p)

private theorem ec73359_13280_1_368 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) ec73359_13280_1_65 ec73359_13280_1_169 → @LE.le Real Real.instLE ec73359_13280_1_1 ec73359_13280_1_65 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_220 ec73359_13280_1_169) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_332 q p ec73359_13280_1_1 ec73359_13280_1_65 ec73359_13280_1_220 ec73359_13280_1_169 (ec73359_13280_1_367 q p)

private theorem ec73359_13280_1_369 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_13280_1_120 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_13280_1_157 ec73359_13280_1_122) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_328 q p ec73359_13280_1_122 (ec73359_13280_1_120 q p) (ec73359_13280_1_305 q p) (ec73359_13280_1_366 q p)

private theorem ec73359_13280_1_370 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p)) (ec73359_13280_1_120 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_13280_1_157 ec73359_13280_1_122) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_324 q p ec73359_13280_1_122 (ec73359_13280_1_120 q p) (ec73359_13280_1_305 q p) (ec73359_13280_1_366 q p)

private theorem ec73359_13280_1_371 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p) ec73359_13280_1_122 (ec73359_13280_1_305 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_327 q p ec73359_13280_1_122 (ec73359_13280_1_120 q p) (ec73359_13280_1_305 q p) (ec73359_13280_1_366 q p)

private theorem ec73359_13280_1_372 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) ec73359_13280_1_1 ec73359_13280_1_221 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_13280_1_120 q p) ec73359_13280_1_1) (Nat.add ec73359_13280_1_218 ec73359_13280_1_221) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_337 q p (ec73359_13280_1_120 q p) ec73359_13280_1_1 ec73359_13280_1_218 ec73359_13280_1_221 (ec73359_13280_1_370 q p)

private theorem ec73359_13280_1_373 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_13280_1_115 q p)) ec73359_13280_1_223 → @Eq Real (ec73359_13280_1_120 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_13280_1_115 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_219 ec73359_13280_1_223) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_333 q p (ec73359_13280_1_120 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_13280_1_115 q p)) ec73359_13280_1_219 ec73359_13280_1_223 (ec73359_13280_1_369 q p)

private theorem ec73359_13280_1_374 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p)) (ec73359_13280_1_27 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_13280_1_157 ec73359_13280_1_119) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_324 q p ec73359_13280_1_119 (ec73359_13280_1_27 q p) (ec73359_13280_1_301 q p) (ec73359_13280_1_371 q p)

private theorem ec73359_13280_1_375 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p) ec73359_13280_1_119 (ec73359_13280_1_301 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_327 q p ec73359_13280_1_119 (ec73359_13280_1_27 q p) (ec73359_13280_1_301 q p) (ec73359_13280_1_371 q p)

private theorem ec73359_13280_1_376 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_13280_1_27 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_13280_1_157 ec73359_13280_1_119) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_328 q p ec73359_13280_1_119 (ec73359_13280_1_27 q p) (ec73359_13280_1_301 q p) (ec73359_13280_1_371 q p)

private theorem ec73359_13280_1_377 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_13280_1_27 q p))) ec73359_13280_1_216 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_336 q p (ec73359_13280_1_27 q p) ec73359_13280_1_216 (ec73359_13280_1_374 q p)

private theorem ec73359_13280_1_378 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 60) (ec73359_13280_1_27 q p))) (Nat.mul (nat_lit 60) ec73359_13280_1_215) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_339 q p (ec73359_13280_1_27 q p) ec73359_13280_1_215 (nat_lit 60) (ec73359_13280_1_376 q p)

private theorem ec73359_13280_1_379 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_13280_1_62 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_13280_1_157 ec73359_13280_1_117) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_328 q p ec73359_13280_1_117 (ec73359_13280_1_62 q p) (ec73359_13280_1_299 q p) (ec73359_13280_1_375 q p)

private theorem ec73359_13280_1_380 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p)) (ec73359_13280_1_62 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_13280_1_157 ec73359_13280_1_117) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_324 q p ec73359_13280_1_117 (ec73359_13280_1_62 q p) (ec73359_13280_1_299 q p) (ec73359_13280_1_375 q p)

private theorem ec73359_13280_1_381 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p) ec73359_13280_1_117 (ec73359_13280_1_299 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_327 q p ec73359_13280_1_117 (ec73359_13280_1_62 q p) (ec73359_13280_1_299 q p) (ec73359_13280_1_375 q p)

private theorem ec73359_13280_1_382 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec73359_13280_1_141 ec73359_13280_1_19 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_231 ec73359_13280_1_225) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_329 q p ec73359_13280_1_19 ec73359_13280_1_141 ec73359_13280_1_231 ec73359_13280_1_225 (ec73359_13280_1_328 q p ec73359_13280_1_142 ec73359_13280_1_19 (ec73359_13280_1_319 q p) (ec73359_13280_1_353 q p)) (ec73359_13280_1_360 q p)

private theorem ec73359_13280_1_383 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_231 ec73359_13280_1_225) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_382 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec73359_13280_1_137 Bool.false (nat_lit 10000) (nat_lit 1) ec73359_13280_1_124)

private theorem ec73359_13280_1_384 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) (ec73359_13280_1_62 q p) ec73359_13280_1_212 → @Eq Real (ec73359_13280_1_62 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_13280_1_27 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_216 ec73359_13280_1_212) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_329 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_13280_1_27 q p)) (ec73359_13280_1_62 q p) ec73359_13280_1_216 ec73359_13280_1_212 (ec73359_13280_1_377 q p)

private theorem ec73359_13280_1_385 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) (ec73359_13280_1_115 q p) ec73359_13280_1_222 → @Eq Real (ec73359_13280_1_115 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 60) (ec73359_13280_1_27 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_217 ec73359_13280_1_222) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_329 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 60) (ec73359_13280_1_27 q p)) (ec73359_13280_1_115 q p) ec73359_13280_1_217 ec73359_13280_1_222 (ec73359_13280_1_378 q p)

private theorem ec73359_13280_1_386 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_13280_1_20) ec73359_13280_1_235 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_13280_1_62 q p) ec73359_13280_1_20)) (Nat.add ec73359_13280_1_214 ec73359_13280_1_235) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_331 q p (ec73359_13280_1_62 q p) ec73359_13280_1_20 ec73359_13280_1_214 ec73359_13280_1_235 (ec73359_13280_1_379 q p)

private theorem ec73359_13280_1_387 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p)) (ec73359_13280_1_64 q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_13280_1_157 ec73359_13280_1_110) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_324 q p ec73359_13280_1_110 (ec73359_13280_1_64 q) (ec73359_13280_1_296 q p) (ec73359_13280_1_381 q p)

private theorem ec73359_13280_1_388 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p) ec73359_13280_1_110 (ec73359_13280_1_296 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_327 q p ec73359_13280_1_110 (ec73359_13280_1_64 q) (ec73359_13280_1_296 q p) (ec73359_13280_1_381 q p)

private theorem ec73359_13280_1_389 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_13280_1_64 q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_13280_1_157 ec73359_13280_1_110) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_328 q p ec73359_13280_1_110 (ec73359_13280_1_64 q) (ec73359_13280_1_296 q p) (ec73359_13280_1_381 q p)

private theorem ec73359_13280_1_390 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.mul (Nat.succ (nat_lit 24746387199)) ec73359_13280_1_275) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_330 q p ec73359_13280_1_275 Bool.false (nat_lit 24746387199) (ec73359_13280_1_383 q p)

private theorem ec73359_13280_1_391 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec73359_13280_1_64 q))) (Nat.mul (nat_lit 65536) ec73359_13280_1_210) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_339 q p (ec73359_13280_1_64 q) ec73359_13280_1_210 (nat_lit 65536) (ec73359_13280_1_389 q p)

private theorem ec73359_13280_1_392 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_13280_1_131 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_13280_1_157 ec73359_13280_1_102) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_328 q p ec73359_13280_1_102 (ec73359_13280_1_131 q p) (ec73359_13280_1_287 q p) (ec73359_13280_1_388 q p)

private theorem ec73359_13280_1_393 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p)) (ec73359_13280_1_131 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_13280_1_157 ec73359_13280_1_102) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_324 q p ec73359_13280_1_102 (ec73359_13280_1_131 q p) (ec73359_13280_1_287 q p) (ec73359_13280_1_388 q p)

private theorem ec73359_13280_1_394 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p) ec73359_13280_1_102 (ec73359_13280_1_287 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_327 q p ec73359_13280_1_102 (ec73359_13280_1_131 q p) (ec73359_13280_1_287 q p) (ec73359_13280_1_388 q p)

private theorem ec73359_13280_1_395 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) (ec73359_13280_1_53 q ec73359_13280_1_66) ec73359_13280_1_241 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec73359_13280_1_64 q)) (ec73359_13280_1_53 q ec73359_13280_1_66) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_213 ec73359_13280_1_241) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_334 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec73359_13280_1_64 q)) (ec73359_13280_1_53 q ec73359_13280_1_66) ec73359_13280_1_213 ec73359_13280_1_241 (ec73359_13280_1_391 q p)

private theorem ec73359_13280_1_396 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) (ec73359_13280_1_64 q) ec73359_13280_1_211 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_13280_1_131 q p) (ec73359_13280_1_64 q)) (Nat.add ec73359_13280_1_209 ec73359_13280_1_211) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_337 q p (ec73359_13280_1_131 q p) (ec73359_13280_1_64 q) ec73359_13280_1_209 ec73359_13280_1_211 (ec73359_13280_1_393 q p)

private theorem ec73359_13280_1_397 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_13280_1_156 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_13280_1_157 ec73359_13280_1_99) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_328 q p ec73359_13280_1_99 (ec73359_13280_1_156 q p) (ec73359_13280_1_257 q) (ec73359_13280_1_394 q p)

private theorem ec73359_13280_1_398 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p)) (ec73359_13280_1_156 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_13280_1_157 ec73359_13280_1_99) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_324 q p ec73359_13280_1_99 (ec73359_13280_1_156 q p) (ec73359_13280_1_257 q) (ec73359_13280_1_394 q p)

private theorem ec73359_13280_1_399 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p) ec73359_13280_1_99 (ec73359_13280_1_257 q) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_327 q p ec73359_13280_1_99 (ec73359_13280_1_156 q p) (ec73359_13280_1_257 q) (ec73359_13280_1_394 q p)

private theorem ec73359_13280_1_400 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_13280_1_120 q p) ec73359_13280_1_1) ec73359_13280_1_263 → @Eq Real (ec73359_13280_1_131 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_13280_1_120 q p) ec73359_13280_1_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_208 ec73359_13280_1_263) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_333 q p (ec73359_13280_1_131 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_13280_1_120 q p) ec73359_13280_1_1) ec73359_13280_1_208 ec73359_13280_1_263 (ec73359_13280_1_392 q p)

private theorem ec73359_13280_1_401 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_13280_1_62 q p) ec73359_13280_1_20)) (Nat.add ec73359_13280_1_214 ec73359_13280_1_235) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_386 q p (ec73359_13280_1_328 q p ec73359_13280_1_149 ec73359_13280_1_20 (ec73359_13280_1_322 q p) (ec73359_13280_1_325 q p))

private theorem ec73359_13280_1_402 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_13280_1_35 q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_13280_1_157 ec73359_13280_1_98) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_328 q p ec73359_13280_1_98 (ec73359_13280_1_35 q) ec73359_13280_1_246 (ec73359_13280_1_399 q p)

private theorem ec73359_13280_1_403 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p) ec73359_13280_1_98 ec73359_13280_1_246 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_327 q p ec73359_13280_1_98 (ec73359_13280_1_35 q) ec73359_13280_1_246 (ec73359_13280_1_399 q p)

private theorem ec73359_13280_1_404 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p)) (ec73359_13280_1_35 q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_13280_1_157 ec73359_13280_1_98) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_324 q p ec73359_13280_1_98 (ec73359_13280_1_35 q) ec73359_13280_1_246 (ec73359_13280_1_399 q p)

private theorem ec73359_13280_1_405 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_13280_1_131 q p) (ec73359_13280_1_64 q)) ec73359_13280_1_255 → @Eq Real (ec73359_13280_1_156 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_13280_1_131 q p) (ec73359_13280_1_64 q)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_205 ec73359_13280_1_255) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_333 q p (ec73359_13280_1_156 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_13280_1_131 q p) (ec73359_13280_1_64 q)) ec73359_13280_1_205 ec73359_13280_1_255 (ec73359_13280_1_397 q p)

private theorem ec73359_13280_1_406 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) (ec73359_13280_1_140 q p) ec73359_13280_1_230 → @Eq Real (ec73359_13280_1_140 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_13280_1_62 q p) ec73359_13280_1_20) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_274 ec73359_13280_1_230) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_329 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_13280_1_62 q p) ec73359_13280_1_20) (ec73359_13280_1_140 q p) ec73359_13280_1_274 ec73359_13280_1_230 (ec73359_13280_1_401 q p)

private theorem ec73359_13280_1_407 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p)) ec73359_13280_1_111 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_13280_1_157 ec73359_13280_1_96) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_324 q p ec73359_13280_1_96 ec73359_13280_1_111 ec73359_13280_1_226 (ec73359_13280_1_403 q p)

private theorem ec73359_13280_1_408 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p) ec73359_13280_1_96 ec73359_13280_1_226 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_327 q p ec73359_13280_1_96 ec73359_13280_1_111 ec73359_13280_1_226 (ec73359_13280_1_403 q p)

private theorem ec73359_13280_1_409 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_13280_1_111) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_13280_1_157 ec73359_13280_1_96) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_328 q p ec73359_13280_1_96 ec73359_13280_1_111 ec73359_13280_1_226 (ec73359_13280_1_403 q p)

private theorem ec73359_13280_1_410 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) ec73359_13280_1_66 ec73359_13280_1_167 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_13280_1_35 q) ec73359_13280_1_66) (Nat.add ec73359_13280_1_202 ec73359_13280_1_167) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_337 q p (ec73359_13280_1_35 q) ec73359_13280_1_66 ec73359_13280_1_202 ec73359_13280_1_167 (ec73359_13280_1_404 q p)

private theorem ec73359_13280_1_411 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_13280_1_18) ec73359_13280_1_233 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_13280_1_35 q) ec73359_13280_1_18)) (Nat.add ec73359_13280_1_203 ec73359_13280_1_233) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_331 q p (ec73359_13280_1_35 q) ec73359_13280_1_18 ec73359_13280_1_203 ec73359_13280_1_233 (ec73359_13280_1_402 q p)

private theorem ec73359_13280_1_412 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p) ec73359_13280_1_87 ec73359_13280_1_206 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_327 q p ec73359_13280_1_87 ec73359_13280_1_14 ec73359_13280_1_206 (ec73359_13280_1_408 q p)

private theorem ec73359_13280_1_413 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p)) ec73359_13280_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_13280_1_157 ec73359_13280_1_87) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_324 q p ec73359_13280_1_87 ec73359_13280_1_14 ec73359_13280_1_206 (ec73359_13280_1_408 q p)

private theorem ec73359_13280_1_414 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_13280_1_14) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_13280_1_157 ec73359_13280_1_87) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_328 q p ec73359_13280_1_87 ec73359_13280_1_14 ec73359_13280_1_206 (ec73359_13280_1_408 q p)

private theorem ec73359_13280_1_415 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec73359_13280_1_111) (Nat.mul (nat_lit 100) ec73359_13280_1_193) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_338 q p ec73359_13280_1_111 ec73359_13280_1_193 (nat_lit 100) (ec73359_13280_1_407 q p)

private theorem ec73359_13280_1_416 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec73359_13280_1_111)) (Nat.mul (nat_lit 594) ec73359_13280_1_197) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_339 q p ec73359_13280_1_111 ec73359_13280_1_197 (nat_lit 594) (ec73359_13280_1_409 q p)

private theorem ec73359_13280_1_417 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) ec73359_13280_1_16 ec73359_13280_1_165 → @Eq Real ec73359_13280_1_16 ec73359_13280_1_111 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_197 ec73359_13280_1_165) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_329 q p ec73359_13280_1_111 ec73359_13280_1_16 ec73359_13280_1_197 ec73359_13280_1_165 (ec73359_13280_1_409 q p)

private theorem ec73359_13280_1_418 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p)) ec73359_13280_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_13280_1_157 ec73359_13280_1_82) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_324 q p ec73359_13280_1_82 ec73359_13280_1_13 ec73359_13280_1_162 (ec73359_13280_1_412 q p)

private theorem ec73359_13280_1_419 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p) ec73359_13280_1_82 ec73359_13280_1_162 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_327 q p ec73359_13280_1_82 ec73359_13280_1_13 ec73359_13280_1_162 (ec73359_13280_1_412 q p)

private theorem ec73359_13280_1_420 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_13280_1_13) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_13280_1_157 ec73359_13280_1_82) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_328 q p ec73359_13280_1_82 ec73359_13280_1_13 ec73359_13280_1_162 (ec73359_13280_1_412 q p)

private theorem ec73359_13280_1_421 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec73359_13280_1_14)) (Nat.mul (nat_lit 2) ec73359_13280_1_187) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_341 q p (nat_lit 2) (ec73359_13280_1_414 q p)

private theorem ec73359_13280_1_422 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec73359_13280_1_14)) (Nat.mul (nat_lit 4) ec73359_13280_1_187) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_341 q p (nat_lit 4) (ec73359_13280_1_414 q p)

private theorem ec73359_13280_1_423 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec73359_13280_1_14) (Nat.mul (nat_lit 256) ec73359_13280_1_186) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_338 q p ec73359_13280_1_14 ec73359_13280_1_186 (nat_lit 256) (ec73359_13280_1_413 q p)

private theorem ec73359_13280_1_424 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec73359_13280_1_14) ec73359_13280_1_200 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec73359_13280_1_111) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec73359_13280_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_204 ec73359_13280_1_200) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_332 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec73359_13280_1_111) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec73359_13280_1_14) ec73359_13280_1_204 ec73359_13280_1_200 (ec73359_13280_1_416 q p)

private theorem ec73359_13280_1_425 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p)) ec73359_13280_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_13280_1_157 ec73359_13280_1_51) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_324 q p ec73359_13280_1_51 ec73359_13280_1_17 ec73359_13280_1_134 (ec73359_13280_1_419 q p)

private theorem ec73359_13280_1_426 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_13280_1_17) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_13280_1_157 ec73359_13280_1_51) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_328 q p ec73359_13280_1_51 ec73359_13280_1_17 ec73359_13280_1_134 (ec73359_13280_1_419 q p)

private theorem ec73359_13280_1_427 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p) ec73359_13280_1_51 ec73359_13280_1_134 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_327 q p ec73359_13280_1_51 ec73359_13280_1_17 ec73359_13280_1_134 (ec73359_13280_1_419 q p)

private theorem ec73359_13280_1_428 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) ec73359_13280_1_17 ec73359_13280_1_179 → @Eq Real ec73359_13280_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec73359_13280_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_199 ec73359_13280_1_179) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_329 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec73359_13280_1_14) ec73359_13280_1_17 ec73359_13280_1_199 ec73359_13280_1_179 (ec73359_13280_1_422 q p)

private theorem ec73359_13280_1_429 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) ec73359_13280_1_13 ec73359_13280_1_183 → @Eq Real ec73359_13280_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec73359_13280_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_194 ec73359_13280_1_183) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_329 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec73359_13280_1_14) ec73359_13280_1_13 ec73359_13280_1_194 ec73359_13280_1_183 (ec73359_13280_1_421 q p)

private theorem ec73359_13280_1_430 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (ec73359_13280_1_129 q) (ec73359_13280_1_27 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_228 ec73359_13280_1_216) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_357 q p (ec73359_13280_1_374 q p)

private theorem ec73359_13280_1_431 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p)) ec73359_13280_1_65 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_13280_1_157 ec73359_13280_1_31) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_324 q p ec73359_13280_1_31 ec73359_13280_1_65 ec73359_13280_1_109 (ec73359_13280_1_427 q p)

private theorem ec73359_13280_1_432 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_13280_1_65) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_13280_1_157 ec73359_13280_1_31) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_328 q p ec73359_13280_1_31 ec73359_13280_1_65 ec73359_13280_1_109 (ec73359_13280_1_427 q p)

private theorem ec73359_13280_1_433 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p) ec73359_13280_1_31 ec73359_13280_1_109 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_327 q p ec73359_13280_1_31 ec73359_13280_1_65 ec73359_13280_1_109 (ec73359_13280_1_427 q p)

private theorem ec73359_13280_1_434 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_13280_1_35 q) ec73359_13280_1_18)) (Nat.add ec73359_13280_1_203 ec73359_13280_1_233) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_411 q p (ec73359_13280_1_328 q p ec73359_13280_1_144 ec73359_13280_1_18 (ec73359_13280_1_320 q p) (ec73359_13280_1_351 q p))

private theorem ec73359_13280_1_435 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p)) ec73359_13280_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_13280_1_157 ec73359_13280_1_11) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_324 q p ec73359_13280_1_11 ec73359_13280_1_16 ec73359_13280_1_85 (ec73359_13280_1_433 q p)

private theorem ec73359_13280_1_436 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p) ec73359_13280_1_11 ec73359_13280_1_85 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_327 q p ec73359_13280_1_11 ec73359_13280_1_16 ec73359_13280_1_85 (ec73359_13280_1_433 q p)

private theorem ec73359_13280_1_437 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_13280_1_16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_13280_1_157 ec73359_13280_1_11) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_328 q p ec73359_13280_1_11 ec73359_13280_1_16 ec73359_13280_1_85 (ec73359_13280_1_433 q p)

private theorem ec73359_13280_1_438 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (nat_lit 0) → @Eq Real ec73359_13280_1_65 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_173 (nat_lit 0)) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_333 q p ec73359_13280_1_65 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73359_13280_1_173 (nat_lit 0) (ec73359_13280_1_432 q p)

private theorem ec73359_13280_1_439 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec73359_13280_1_141 (ec73359_13280_1_27 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_224 ec73359_13280_1_216) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_361 q p (ec73359_13280_1_374 q p)

private theorem ec73359_13280_1_440 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec73359_13280_1_120 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_13280_1_115 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_219 ec73359_13280_1_223) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_373 q p (ec73359_13280_1_363 q p)

private theorem ec73359_13280_1_441 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_219 ec73359_13280_1_223) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_440 q p (ec73359_13280_1_114 q p).1

private theorem ec73359_13280_1_442 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) (ec73359_13280_1_129 q) ec73359_13280_1_227 → @Eq Real (ec73359_13280_1_129 q) (ec73359_13280_1_53 q ec73359_13280_1_18) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_264 ec73359_13280_1_227) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_329 q p (ec73359_13280_1_53 q ec73359_13280_1_18) (ec73359_13280_1_129 q) ec73359_13280_1_264 ec73359_13280_1_227 (ec73359_13280_1_434 q p)

private theorem ec73359_13280_1_443 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p)) ec73359_13280_1_39 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_13280_1_157 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_324 q p (nat_lit 1) ec73359_13280_1_39 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3425208267196)) (ec73359_13280_1_436 q p)

private theorem ec73359_13280_1_444 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_13280_1_39) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_13280_1_157 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_328 q p (nat_lit 1) ec73359_13280_1_39 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3425208267196)) (ec73359_13280_1_436 q p)

private theorem ec73359_13280_1_445 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec73359_13280_1_65 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_173 (nat_lit 0)) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_438 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec73359_13280_1_326 q p))

private theorem ec73359_13280_1_446 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_173 (nat_lit 0)) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_445 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

private theorem ec73359_13280_1_447 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_13280_1_16)) ec73359_13280_1_165 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_336 q p ec73359_13280_1_16 ec73359_13280_1_165 (ec73359_13280_1_435 q p)

private theorem ec73359_13280_1_448 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec73359_13280_1_16)) (Nat.mul (nat_lit 2) ec73359_13280_1_166) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_340 q p (nat_lit 2) (ec73359_13280_1_437 q p)

private theorem ec73359_13280_1_449 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec73359_13280_1_16)) (Nat.mul (nat_lit 4) ec73359_13280_1_166) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_340 q p (nat_lit 4) (ec73359_13280_1_437 q p)

private theorem ec73359_13280_1_450 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_228 ec73359_13280_1_216) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_430 q p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec73359_13280_1_126 q) (ec73359_13280_1_9 q p) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.q_bound q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 404) ec73359_13280_1_22 (ec73359_13280_1_154 q) (Nat.add ec73359_13280_1_92 ec73359_13280_1_104) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73359_13280_1_126 q) (nat_lit 0) (ec73359_13280_1_43 ec73359_13280_1_0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec73359_13280_1_174 q)) (ec73359_13280_1_176 q ec73359_13280_1_0 (ec73359_13280_1_126 q) (ec73359_13280_1_73 q) (ec73359_13280_1_170 q)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec73359_13280_1_174 q) ec73359_13280_1_92 ec73359_13280_1_104 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec73359_13280_1_174 q) ec73359_13280_1_71 Bool.true (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec73359_13280_1_174 q) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73359_13280_1_15 q) (nat_lit 0) ec73359_13280_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec73359_13280_1_174 q)) (ec73359_13280_1_168 q (nat_lit 1) (ec73359_13280_1_15 q) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) (ec73359_13280_1_261 q)) (ec73359_13280_1_344 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec73359_13280_1_174 q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec73359_13280_1_15 q)) (ec73359_13280_1_126 q) ec73359_13280_1_81 ec73359_13280_1_75 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec73359_13280_1_174 q) (ec73359_13280_1_15 q) ec73359_13280_1_47 (nat_lit 100) (ec73359_13280_1_176 q (nat_lit 1) (ec73359_13280_1_15 q) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) (ec73359_13280_1_261 q))) (ec73359_13280_1_168 q ec73359_13280_1_0 (ec73359_13280_1_126 q) (ec73359_13280_1_73 q) (ec73359_13280_1_170 q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec73359_13280_1_126 q) (ec73359_13280_1_15 q) Bool.false (nat_lit 100) (nat_lit 0) (ec73359_13280_1_123 q))))))

private theorem ec73359_13280_1_451 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.mul (Nat.succ (nat_lit 419430399)) ec73359_13280_1_267) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_330 q p ec73359_13280_1_267 Bool.false (nat_lit 419430399) (ec73359_13280_1_441 q p)

private theorem ec73359_13280_1_452 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_13280_1_120 q p) ec73359_13280_1_1) (Nat.add ec73359_13280_1_218 ec73359_13280_1_221) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_372 q p (ec73359_13280_1_365 q p)

private theorem ec73359_13280_1_453 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec73359_13280_1_39) (Nat.mul (nat_lit 1048576) ec73359_13280_1_160) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_338 q p ec73359_13280_1_39 ec73359_13280_1_160 (nat_lit 1048576) (ec73359_13280_1_443 q p)

private theorem ec73359_13280_1_454 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec73359_13280_1_39)) (Nat.mul (nat_lit 69) ec73359_13280_1_161) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_339 q p ec73359_13280_1_39 ec73359_13280_1_161 (nat_lit 69) (ec73359_13280_1_444 q p)

private theorem ec73359_13280_1_455 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_224 ec73359_13280_1_216) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_439 q p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec73359_13280_1_137 (ec73359_13280_1_9 q p) (ec73359_13280_1_8 q p) ec73359_13280_1_347)

private theorem ec73359_13280_1_456 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.mul (Nat.succ (nat_lit 419430399)) ec73359_13280_1_181) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_330 q p ec73359_13280_1_181 Bool.false (nat_lit 419430399) (ec73359_13280_1_446 q p)

private theorem ec73359_13280_1_457 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (ec73359_13280_1_140 q p) (ec73359_13280_1_156 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_229 ec73359_13280_1_207) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_334 q p (ec73359_13280_1_140 q p) (ec73359_13280_1_156 q p) ec73359_13280_1_229 ec73359_13280_1_207 (ec73359_13280_1_328 q p ec73359_13280_1_139 (ec73359_13280_1_140 q p) (ec73359_13280_1_317 q p) (ec73359_13280_1_354 q p)) (ec73359_13280_1_398 q p)

private theorem ec73359_13280_1_458 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_13280_1_17) ec73359_13280_1_180 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec73359_13280_1_37 ec73359_13280_1_17)) (Nat.add ec73359_13280_1_172 ec73359_13280_1_180) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_331 q p ec73359_13280_1_37 ec73359_13280_1_17 ec73359_13280_1_172 ec73359_13280_1_180 (ec73359_13280_1_449 q p)

private theorem ec73359_13280_1_459 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_13280_1_13) ec73359_13280_1_182 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec73359_13280_1_44 ec73359_13280_1_13)) (Nat.add ec73359_13280_1_175 ec73359_13280_1_182) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_331 q p ec73359_13280_1_44 ec73359_13280_1_13 ec73359_13280_1_175 ec73359_13280_1_182 (ec73359_13280_1_448 q p)

private theorem ec73359_13280_1_460 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) ec73359_13280_1_20 ec73359_13280_1_236 → @Eq Real ec73359_13280_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_13280_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_165 ec73359_13280_1_236) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_329 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_13280_1_16) ec73359_13280_1_20 ec73359_13280_1_165 ec73359_13280_1_236 (ec73359_13280_1_447 q p)

private theorem ec73359_13280_1_461 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec73359_13280_1_140 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_13280_1_62 q p) ec73359_13280_1_20) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_274 ec73359_13280_1_230) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_406 q p (ec73359_13280_1_324 q p ec73359_13280_1_139 (ec73359_13280_1_140 q p) (ec73359_13280_1_317 q p) (ec73359_13280_1_354 q p))

private theorem ec73359_13280_1_462 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.mul (Nat.succ (nat_lit 6399)) ec73359_13280_1_269) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_330 q p ec73359_13280_1_269 Bool.false (nat_lit 6399) (ec73359_13280_1_450 q p)

private theorem ec73359_13280_1_463 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec73359_13280_1_115 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 60) (ec73359_13280_1_27 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_217 ec73359_13280_1_222) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_385 q p (ec73359_13280_1_362 q p)

private theorem ec73359_13280_1_464 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_217 ec73359_13280_1_222) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_463 q p (ec73359_13280_1_97 q p).2.1

private theorem ec73359_13280_1_465 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73359_13280_1_39 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add (nat_lit 0) ec73359_13280_1_160) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_334 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73359_13280_1_39 (nat_lit 0) ec73359_13280_1_160 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec73359_13280_1_326 q p)) (ec73359_13280_1_443 q p)

private theorem ec73359_13280_1_466 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add (nat_lit 0) ec73359_13280_1_160) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_465 q p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec73359_13280_1_467 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) ec73359_13280_1_302 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_270 ec73359_13280_1_302) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_335 q p ec73359_13280_1_270 ec73359_13280_1_302 Bool.false Bool.false (ec73359_13280_1_451 q p)

private theorem ec73359_13280_1_468 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) ec73359_13280_1_116 ec73359_13280_1_201 → @LT.lt Real Real.instLT ec73359_13280_1_63 ec73359_13280_1_116 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_164 ec73359_13280_1_201) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_334 q p ec73359_13280_1_63 ec73359_13280_1_116 ec73359_13280_1_164 ec73359_13280_1_201 (ec73359_13280_1_454 q p)

private theorem ec73359_13280_1_469 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.mul (Nat.succ (nat_lit 24746387199)) ec73359_13280_1_268) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_330 q p ec73359_13280_1_268 Bool.false (nat_lit 24746387199) (ec73359_13280_1_455 q p)

private theorem ec73359_13280_1_470 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) ec73359_13280_1_297 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_184 ec73359_13280_1_297) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_335 q p ec73359_13280_1_184 ec73359_13280_1_297 Bool.false Bool.true (ec73359_13280_1_456 q p)

private theorem ec73359_13280_1_471 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) ec73359_13280_1_177 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_273 ec73359_13280_1_177) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_335 q p ec73359_13280_1_273 ec73359_13280_1_177 Bool.false Bool.true (ec73359_13280_1_462 q p)

private theorem ec73359_13280_1_472 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.mul (Nat.succ (nat_lit 419430399)) ec73359_13280_1_266) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_330 q p ec73359_13280_1_266 Bool.false (nat_lit 419430399) (ec73359_13280_1_464 q p)

private theorem ec73359_13280_1_473 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.mul (Nat.succ (nat_lit 219777174898)) ec73359_13280_1_163) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_330 q p ec73359_13280_1_163 Bool.true (nat_lit 219777174898) (ec73359_13280_1_466 q p)

private theorem ec73359_13280_1_474 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_274 ec73359_13280_1_230) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_461 q p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec73359_13280_1_133 q p) (ec73359_13280_1_42 q p) Bool.false (nat_lit 1) (nat_lit 2) (ec73359_13280_1_185 q p) (@Eq.refl Bool Bool.true)).1 (ec73359_13280_1_349 q p))

private theorem ec73359_13280_1_475 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) ec73359_13280_1_254 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_271 ec73359_13280_1_254) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_335 q p ec73359_13280_1_271 ec73359_13280_1_254 Bool.false Bool.false (ec73359_13280_1_469 q p)

private theorem ec73359_13280_1_476 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec73359_13280_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_13280_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_165 ec73359_13280_1_236) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_460 q p (ec73359_13280_1_324 q p ec73359_13280_1_149 ec73359_13280_1_20 (ec73359_13280_1_322 q p) (ec73359_13280_1_325 q p))

private theorem ec73359_13280_1_477 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_165 ec73359_13280_1_236) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_476 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv Bool.false (nat_lit 2))

private theorem ec73359_13280_1_478 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) ec73359_13280_1_277 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_272 ec73359_13280_1_277) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_335 q p ec73359_13280_1_272 ec73359_13280_1_277 Bool.false Bool.false (ec73359_13280_1_472 q p)

private theorem ec73359_13280_1_479 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.mul (Nat.succ (nat_lit 419430399)) ec73359_13280_1_294) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_330 q p ec73359_13280_1_294 Bool.false (nat_lit 419430399) (ec73359_13280_1_474 q p)

private theorem ec73359_13280_1_480 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.mul (Nat.succ (nat_lit 419430399)) ec73359_13280_1_256) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_330 q p ec73359_13280_1_256 Bool.false (nat_lit 419430399) (ec73359_13280_1_477 q p)

private theorem ec73359_13280_1_481 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec73359_13280_1_62 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_13280_1_27 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_216 ec73359_13280_1_212) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_384 q p (ec73359_13280_1_380 q p)

private theorem ec73359_13280_1_482 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_216 ec73359_13280_1_212) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_481 q p (ec73359_13280_1_25 q p).1

private theorem ec73359_13280_1_483 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.mul (Nat.succ (nat_lit 419430399)) ec73359_13280_1_258) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_330 q p ec73359_13280_1_258 Bool.false (nat_lit 419430399) (ec73359_13280_1_482 q p)

private theorem ec73359_13280_1_484 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec73359_13280_1_129 q) (ec73359_13280_1_53 q ec73359_13280_1_18) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_264 ec73359_13280_1_227) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_442 q p (ec73359_13280_1_324 q p ec73359_13280_1_136 (ec73359_13280_1_129 q) (ec73359_13280_1_315 q p) (ec73359_13280_1_355 q p))

private theorem ec73359_13280_1_485 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_264 ec73359_13280_1_227) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_484 q p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec73359_13280_1_126 q) (ec73359_13280_1_15 q) Bool.false (nat_lit 100) (nat_lit 1) (ec73359_13280_1_123 q) (@Eq.refl Bool Bool.true)).1 (ec73359_13280_1_344 q p))

private theorem ec73359_13280_1_486 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_13280_1_131 q p) (ec73359_13280_1_64 q)) (Nat.add ec73359_13280_1_209 ec73359_13280_1_211) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_396 q p (ec73359_13280_1_387 q p)

private theorem ec73359_13280_1_487 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.mul (Nat.succ (nat_lit 6399)) ec73359_13280_1_291) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_330 q p ec73359_13280_1_291 Bool.false (nat_lit 6399) (ec73359_13280_1_485 q p)

private theorem ec73359_13280_1_488 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec73359_13280_1_1 ec73359_13280_1_65 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_220 ec73359_13280_1_169) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_368 q p (ec73359_13280_1_431 q p)

private theorem ec73359_13280_1_489 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_220 ec73359_13280_1_169) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_488 q p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false OAI.NumberTheory.ExtendedRiemannHypothesis.apertureMass ec73359_13280_1_39 OAI.NumberTheory.ExtendedRiemannHypothesis.apertureMass_le_one OAI.NumberTheory.ExtendedRiemannHypothesis.apertureMass_pos)

private theorem ec73359_13280_1_490 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) ec73359_13280_1_295 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_292 ec73359_13280_1_295) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_335 q p ec73359_13280_1_292 ec73359_13280_1_295 Bool.false Bool.false (ec73359_13280_1_487 q p)

private theorem ec73359_13280_1_491 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.mul (Nat.succ (nat_lit 419430399)) ec73359_13280_1_253) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_330 q p ec73359_13280_1_253 Bool.false (nat_lit 419430399) (ec73359_13280_1_489 q p)

private theorem ec73359_13280_1_492 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec73359_13280_1_111) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec73359_13280_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_204 ec73359_13280_1_200) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_424 q p (ec73359_13280_1_423 q p)

private theorem ec73359_13280_1_493 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_204 ec73359_13280_1_200) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_492 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)).1

private theorem ec73359_13280_1_494 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec73359_13280_1_131 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_13280_1_120 q p) ec73359_13280_1_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_208 ec73359_13280_1_263) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_400 q p (ec73359_13280_1_452 q p)

private theorem ec73359_13280_1_495 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec73359_13280_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec73359_13280_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_194 ec73359_13280_1_183) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_429 q p (ec73359_13280_1_418 q p)

private theorem ec73359_13280_1_496 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_194 ec73359_13280_1_183) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_495 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 25) (nat_lit 2) (nat_lit 5) (@Eq.refl Bool Bool.true))

private theorem ec73359_13280_1_497 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.mul (Nat.succ (nat_lit 386662349)) ec73359_13280_1_250) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_330 q p ec73359_13280_1_250 Bool.false (nat_lit 386662349) (ec73359_13280_1_493 q p)

private theorem ec73359_13280_1_498 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec73359_13280_1_16 ec73359_13280_1_111 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_197 ec73359_13280_1_165) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_417 q p (ec73359_13280_1_435 q p)

private theorem ec73359_13280_1_499 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_197 ec73359_13280_1_165) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_498 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

private theorem ec73359_13280_1_500 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec73359_13280_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec73359_13280_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_199 ec73359_13280_1_179) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_428 q p (ec73359_13280_1_425 q p)

private theorem ec73359_13280_1_501 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_199 ec73359_13280_1_179) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_500 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 625) (nat_lit 4) (nat_lit 5) (@Eq.refl Bool Bool.true))

private theorem ec73359_13280_1_502 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_272 ec73359_13280_1_277) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_478 q p (ec73359_13280_1_390 q p)

private theorem ec73359_13280_1_503 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.mul (Nat.succ (nat_lit 6399)) ec73359_13280_1_245) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_330 q p ec73359_13280_1_245 Bool.false (nat_lit 6399) (ec73359_13280_1_496 q p)

private theorem ec73359_13280_1_504 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_208 ec73359_13280_1_263) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_494 q p ((ec73359_13280_1_121 q p).2.2.2.2.2.2.2.2.2.2.1 ((ec73359_13280_1_121 q p).1 ((ec73359_13280_1_114 q p).2.1 ((ec73359_13280_1_97 q p).1 (ec73359_13280_1_348 q p))) OAI.NumberTheory.ExtendedRiemannHypothesis.apertureMass_pos))

private theorem ec73359_13280_1_505 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) ec73359_13280_1_298 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_252 ec73359_13280_1_298) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_335 q p ec73359_13280_1_252 ec73359_13280_1_298 Bool.false Bool.false (ec73359_13280_1_497 q p)

private theorem ec73359_13280_1_506 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_13280_1_35 q) ec73359_13280_1_66) (Nat.add ec73359_13280_1_202 ec73359_13280_1_167) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_410 q p (ec73359_13280_1_453 q p)

private theorem ec73359_13280_1_507 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.mul (Nat.succ (nat_lit 98566131199)) ec73359_13280_1_239) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_330 q p ec73359_13280_1_239 Bool.false (nat_lit 98566131199) (ec73359_13280_1_499 q p)

private theorem ec73359_13280_1_508 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.mul (Nat.succ (nat_lit 24746387199)) ec73359_13280_1_243) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_330 q p ec73359_13280_1_243 Bool.false (nat_lit 24746387199) (ec73359_13280_1_501 q p)

private theorem ec73359_13280_1_509 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.mul (Nat.succ (nat_lit 419430399)) ec73359_13280_1_289) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_330 q p ec73359_13280_1_289 Bool.false (nat_lit 419430399) (ec73359_13280_1_504 q p)

private theorem ec73359_13280_1_510 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) ec73359_13280_1_249 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_247 ec73359_13280_1_249) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_335 q p ec73359_13280_1_247 ec73359_13280_1_249 Bool.false Bool.false (ec73359_13280_1_508 q p)

private theorem ec73359_13280_1_511 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) ec73359_13280_1_293 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_242 ec73359_13280_1_293) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_335 q p ec73359_13280_1_242 ec73359_13280_1_293 Bool.false Bool.false (ec73359_13280_1_507 q p)

private theorem ec73359_13280_1_512 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT ec73359_13280_1_63 ec73359_13280_1_116 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_164 ec73359_13280_1_201) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_468 q p (ec73359_13280_1_415 q p)

private theorem ec73359_13280_1_513 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_164 ec73359_13280_1_201) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_512 q p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

private theorem ec73359_13280_1_514 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec73359_13280_1_44 ec73359_13280_1_13)) (Nat.add ec73359_13280_1_175 ec73359_13280_1_182) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_459 q p (ec73359_13280_1_420 q p)

private theorem ec73359_13280_1_515 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec73359_13280_1_37 ec73359_13280_1_17)) (Nat.add ec73359_13280_1_172 ec73359_13280_1_180) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_458 q p (ec73359_13280_1_426 q p)

private theorem ec73359_13280_1_516 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.mul (Nat.succ (nat_lit 3282435670)) ec73359_13280_1_240) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_330 q p ec73359_13280_1_240 Bool.true (nat_lit 3282435670) (ec73359_13280_1_513 q p)

private theorem ec73359_13280_1_517 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) ec73359_13280_1_18 ec73359_13280_1_234 → @Eq Real ec73359_13280_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec73359_13280_1_44 ec73359_13280_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_238 ec73359_13280_1_234) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_329 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec73359_13280_1_44 ec73359_13280_1_13) ec73359_13280_1_18 ec73359_13280_1_238 ec73359_13280_1_234 (ec73359_13280_1_514 q p)

private theorem ec73359_13280_1_518 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_13280_1_326 q p) ec73359_13280_1_19 ec73359_13280_1_232 → @Eq Real ec73359_13280_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec73359_13280_1_37 ec73359_13280_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_237 ec73359_13280_1_232) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_329 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec73359_13280_1_37 ec73359_13280_1_17) ec73359_13280_1_19 ec73359_13280_1_237 ec73359_13280_1_232 (ec73359_13280_1_515 q p)

private theorem ec73359_13280_1_519 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) ec73359_13280_1_260 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_244 ec73359_13280_1_260) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_335 q p ec73359_13280_1_244 ec73359_13280_1_260 Bool.true Bool.false (ec73359_13280_1_516 q p)

private theorem ec73359_13280_1_520 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec73359_13280_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec73359_13280_1_44 ec73359_13280_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_238 ec73359_13280_1_234) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_517 q p (ec73359_13280_1_324 q p ec73359_13280_1_144 ec73359_13280_1_18 (ec73359_13280_1_320 q p) (ec73359_13280_1_351 q p))

private theorem ec73359_13280_1_521 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_238 ec73359_13280_1_234) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_520 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 100) (nat_lit 2) (nat_lit 2) (nat_lit 25) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true))

private theorem ec73359_13280_1_522 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.mul (Nat.succ (nat_lit 6399)) ec73359_13280_1_283) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_330 q p ec73359_13280_1_283 Bool.false (nat_lit 6399) (ec73359_13280_1_521 q p)

private theorem ec73359_13280_1_523 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec73359_13280_1_156 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_13280_1_131 q p) (ec73359_13280_1_64 q)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_205 ec73359_13280_1_255) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_405 q p (ec73359_13280_1_486 q p)

private theorem ec73359_13280_1_524 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) ec73359_13280_1_259 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_285 ec73359_13280_1_259) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_335 q p ec73359_13280_1_285 ec73359_13280_1_259 Bool.false Bool.false (ec73359_13280_1_522 q p)

private theorem ec73359_13280_1_525 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec73359_13280_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec73359_13280_1_37 ec73359_13280_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_237 ec73359_13280_1_232) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_518 q p (ec73359_13280_1_324 q p ec73359_13280_1_142 ec73359_13280_1_19 (ec73359_13280_1_319 q p) (ec73359_13280_1_353 q p))

private theorem ec73359_13280_1_526 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_237 ec73359_13280_1_232) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_525 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true))

private theorem ec73359_13280_1_527 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_273 ec73359_13280_1_177) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_471 q p (ec73359_13280_1_473 q p)

private theorem ec73359_13280_1_528 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.mul (Nat.succ (nat_lit 24746387199)) ec73359_13280_1_281) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_330 q p ec73359_13280_1_281 Bool.false (nat_lit 24746387199) (ec73359_13280_1_526 q p)

private theorem ec73359_13280_1_529 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) ec73359_13280_1_300 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_288 ec73359_13280_1_300) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_335 q p ec73359_13280_1_288 ec73359_13280_1_300 Bool.true Bool.true (ec73359_13280_1_527 q p)

private theorem ec73359_13280_1_530 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) ec73359_13280_1_303 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_282 ec73359_13280_1_303) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_335 q p ec73359_13280_1_282 ec73359_13280_1_303 Bool.false Bool.false (ec73359_13280_1_528 q p)

private theorem ec73359_13280_1_531 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec73359_13280_1_64 q)) (ec73359_13280_1_53 q ec73359_13280_1_66) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_213 ec73359_13280_1_241) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_395 q p (ec73359_13280_1_506 q p)

private theorem ec73359_13280_1_532 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_271 ec73359_13280_1_254) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_475 q p (ec73359_13280_1_491 q p)

private theorem ec73359_13280_1_533 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_292 ec73359_13280_1_295) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_490 q p (ec73359_13280_1_479 q p)

private theorem ec73359_13280_1_534 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_213 ec73359_13280_1_241) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_531 q p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec73359_13280_1_35 q)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73359_13280_1_35 q) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73359_13280_1_111 (ec73359_13280_1_35 q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 676) ec73359_13280_1_28 ec73359_13280_1_138 (Nat.add ec73359_13280_1_95 ec73359_13280_1_112) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73359_13280_1_111 (nat_lit 0) (ec73359_13280_1_40 ec73359_13280_1_3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec73359_13280_1_151) (ec73359_13280_1_152 ec73359_13280_1_3 ec73359_13280_1_111 ec73359_13280_1_86 ec73359_13280_1_155) (nat_lit 99) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec73359_13280_1_151 ec73359_13280_1_95 ec73359_13280_1_112 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec73359_13280_1_151 ec73359_13280_1_72 Bool.false (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec73359_13280_1_151 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73359_13280_1_39 (nat_lit 0) ec73359_13280_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec73359_13280_1_151) (ec73359_13280_1_153 (nat_lit 1) ec73359_13280_1_39 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec73359_13280_1_251) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73359_13280_1_39 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec73359_13280_1_151 ec73359_13280_1_63 ec73359_13280_1_116 ec73359_13280_1_68 ec73359_13280_1_88 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec73359_13280_1_151 ec73359_13280_1_39 ec73359_13280_1_56 (nat_lit 69) (ec73359_13280_1_152 (nat_lit 1) ec73359_13280_1_39 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec73359_13280_1_251)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec73359_13280_1_151 ec73359_13280_1_111 ec73359_13280_1_69 (nat_lit 100) (ec73359_13280_1_153 ec73359_13280_1_3 ec73359_13280_1_111 ec73359_13280_1_86 ec73359_13280_1_155)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1))) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec73359_13280_1_100 (ec73359_13280_1_15 q) (ec73359_13280_1_83 q p) ec73359_13280_1_343))))

private theorem ec73359_13280_1_535 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.mul (Nat.succ (nat_lit 6399)) ec73359_13280_1_279) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_330 q p ec73359_13280_1_279 Bool.true (nat_lit 6399) (ec73359_13280_1_534 q p)

private theorem ec73359_13280_1_536 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) ec73359_13280_1_311 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_280 ec73359_13280_1_311) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_335 q p ec73359_13280_1_280 ec73359_13280_1_311 Bool.true Bool.false (ec73359_13280_1_535 q p)

private theorem ec73359_13280_1_537 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_270 ec73359_13280_1_302) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_467 q p (ec73359_13280_1_502 q p)

private theorem ec73359_13280_1_538 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) ec73359_13280_1_314 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_310 ec73359_13280_1_314) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_335 q p ec73359_13280_1_310 ec73359_13280_1_314 Bool.false Bool.false (ec73359_13280_1_537 q p)

private theorem ec73359_13280_1_539 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_244 ec73359_13280_1_260) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_519 q p (ec73359_13280_1_483 q p)

private theorem ec73359_13280_1_540 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_285 ec73359_13280_1_259) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_524 q p (ec73359_13280_1_480 q p)

private theorem ec73359_13280_1_541 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_247 ec73359_13280_1_249) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_510 q p (ec73359_13280_1_503 q p)

private theorem ec73359_13280_1_542 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_184 ec73359_13280_1_297) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_470 q p (ec73359_13280_1_539 q p)

private theorem ec73359_13280_1_543 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_252 ec73359_13280_1_298) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_505 q p (ec73359_13280_1_532 q p)

private theorem ec73359_13280_1_544 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_280 ec73359_13280_1_311) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_536 q p (ec73359_13280_1_533 q p)

private theorem ec73359_13280_1_545 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) ec73359_13280_1_316 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_318 ec73359_13280_1_316) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_335 q p ec73359_13280_1_318 ec73359_13280_1_316 Bool.true Bool.true (ec73359_13280_1_544 q p)

private theorem ec73359_13280_1_546 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_242 ec73359_13280_1_293) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_511 q p (ec73359_13280_1_541 q p)

private theorem ec73359_13280_1_547 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_282 ec73359_13280_1_303) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_530 q p (ec73359_13280_1_540 q p)

private theorem ec73359_13280_1_548 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) ec73359_13280_1_307 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_304 ec73359_13280_1_307) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_335 q p ec73359_13280_1_304 ec73359_13280_1_307 Bool.false Bool.false (ec73359_13280_1_546 q p)

private theorem ec73359_13280_1_549 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_288 ec73359_13280_1_300) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_529 q p (ec73359_13280_1_542 q p)

private theorem ec73359_13280_1_550 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) ec73359_13280_1_342 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_313 ec73359_13280_1_342) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_335 q p ec73359_13280_1_313 ec73359_13280_1_342 Bool.true Bool.false (ec73359_13280_1_549 q p)

private theorem ec73359_13280_1_551 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_310 ec73359_13280_1_314) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_538 q p (ec73359_13280_1_547 q p)

private theorem ec73359_13280_1_552 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_304 ec73359_13280_1_307) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_548 q p (ec73359_13280_1_543 q p)

private theorem ec73359_13280_1_553 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) ec73359_13280_1_345 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_321 ec73359_13280_1_345) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_335 q p ec73359_13280_1_321 ec73359_13280_1_345 Bool.false Bool.true (ec73359_13280_1_552 q p)

private theorem ec73359_13280_1_554 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_313 ec73359_13280_1_342) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_550 q p (ec73359_13280_1_551 q p)

private theorem ec73359_13280_1_555 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) ec73359_13280_1_350 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add ec73359_13280_1_346 ec73359_13280_1_350) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_335 q p ec73359_13280_1_346 ec73359_13280_1_350 Bool.true Bool.true (ec73359_13280_1_554 q p)

private theorem ec73359_13280_1_557 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_330 q p

private theorem ec73359_13280_1_559 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73359_13280_1_133 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_352 q p

private theorem ec73359_13280_1_560 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_13280_1_326 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_335 q p

private theorem ec73359_13280_1_561 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), Not (@LE.le Real Real.instLE (ec73359_13280_1_150 q p) (ec73359_13280_1_132 q p)) → @LT.lt Real Real.instLT (ec73359_13280_1_132 q p) (ec73359_13280_1_558 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Not (@LE.le Real Real.instLE (ec73359_13280_1_150 q p) (ec73359_13280_1_132 q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec73359_13280_1_558 q p) (ec73359_13280_1_132 q p) h

private theorem ec73359_13280_1_562 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), Not (@LE.le Real Real.instLE (ec73359_13280_1_150 q p) (ec73359_13280_1_132 q p)) → False :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Not (@LE.le Real Real.instLE (ec73359_13280_1_150 q p) (ec73359_13280_1_132 q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p) (Nat.add ec73359_13280_1_346 ec73359_13280_1_350) (ec73359_13280_1_555 q p (ec73359_13280_1_553 q p (ec73359_13280_1_545 q p (ec73359_13280_1_560 q p ec73359_13280_1_265 ec73359_13280_1_308 Bool.true Bool.false (ec73359_13280_1_557 q p ec73359_13280_1_262 Bool.true (nat_lit 419430399) (ec73359_13280_1_457 q p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec73359_13280_1_556 q p) (ec73359_13280_1_558 q p) (ec73359_13280_1_561 q p h) (ec73359_13280_1_559 q p)))) (ec73359_13280_1_560 q p ec73359_13280_1_286 ec73359_13280_1_290 Bool.false Bool.false (ec73359_13280_1_557 q p ec73359_13280_1_284 Bool.false (nat_lit 419430399) (ec73359_13280_1_523 q p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec73359_13280_1_127 q p) (ec73359_13280_1_29 q)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73359_13280_1_556 q p) (ec73359_13280_1_558 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73359_13280_1_556 q p) (ec73359_13280_1_559 q p)) (ec73359_13280_1_561 q p h))))) (ec73359_13280_1_509 q p)))))) (@Eq.refl Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
private lemma output {τ : ℝ} (ht : τ ≤ 1) :
    τ * apertureMass * Real.log q - p.B⁻¹ ≤ (τ - p.c) * linearGain p := by
  have h : p.c * apertureMass * Real.log q ≤ p.B⁻¹ / 2 := by
    exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec73359_13280_1_150 q p) (ec73359_13280_1_132 q p)) (ec73359_13280_1_562 q p))
  unfold linearGain
  have := p.B_pos
  linear_combination h +
    mul_le_mul_of_nonneg_right (le_trans (sub_le_self τ p.c_pos.le) ht)
      (show 0 ≤ p.B⁻¹ / 2 by positivity)

private lemma extrapolate {E : ℝ → ℝ} (hc : ConvexOn ℝ (Set.Ioi 0) E)
    {a b t k m : ℝ} (ha : 0 < a) (hab : a < b) (hbt : b < t)
    (hu : E a ≤ k) (hl : k + (b - a) * m ≤ E b) :
    k + (t - a) * m ≤ E t := by
  have h : m ≤ (E b - E a) / (b - a) :=
    (le_div_iff₀ (sub_pos.mpr hab)).mpr (by linarith)
  have h' := (le_div_iff₀ (sub_pos.mpr hbt)).mp (h.trans
    (hc.slope_mono_adjacent ha ((ha.trans hab).trans hbt) hab hbt))
  linarith

private theorem ec73359_14636_1_10 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B_ge q p

private theorem ec73359_14636_1_24 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_14636_1_16 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec73359_14636_1_16 q p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_14636_1_16 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec73359_14636_1_16 q p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec73359_14636_1_16 q p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec73359_14636_1_16 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_14636_1_16 q p) → @LE.le Real Real.instLE (ec73359_14636_1_16 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec73359_14636_1_16 q p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec73359_14636_1_16 q p)

private theorem ec73359_14636_1_29 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec73359_14636_1_16 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec73359_14636_1_16 q p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_14636_1_16 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec73359_14636_1_16 q p))) (And (@LT.lt Real Real.instLT (ec73359_14636_1_16 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec73359_14636_1_16 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_14636_1_16 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec73359_14636_1_16 q p))) (@LE.le Real Real.instLE (ec73359_14636_1_16 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec73359_14636_1_16 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec73359_14636_1_16 q p)

private theorem ec73359_14636_1_66 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 625) (nat_lit 4) (nat_lit 5) (@Eq.refl Bool Bool.true)

private theorem ec73359_14636_1_86 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec73359_14636_1_53) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec73359_14636_1_53 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec73359_14636_1_53 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1956) ec73359_14636_1_53

private theorem ec73359_14636_1_89 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec73359_14636_1_53), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec73359_14636_1_53 s ec73359_14636_1_53 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1956) ec73359_14636_1_53

private theorem ec73359_14636_1_95 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec73359_14636_1_53) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec73359_14636_1_53 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec73359_14636_1_53 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_14636_1_53 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1956) ec73359_14636_1_53

private theorem ec73359_14636_1_103 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec73359_14636_1_53) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec73359_14636_1_53 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec73359_14636_1_53 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1956) ec73359_14636_1_53 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec73359_14636_1_53 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 1956) ec73359_14636_1_53

private theorem ec73359_14636_1_104 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec73359_14636_1_53) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec73359_14636_1_53 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec73359_14636_1_53 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_14636_1_53 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1956) ec73359_14636_1_53

private theorem ec73359_14636_1_148 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)

private theorem ec73359_14636_1_149 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)).1

private theorem ec73359_14636_1_170 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_14636_1_16 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec73359_14636_1_16 q p) ec73359_14636_1_36)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec73359_14636_1_16 q p) ec73359_14636_1_36)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec73359_14636_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec73359_14636_1_16 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_14636_1_16 q p) → @LE.le Real Real.instLE (ec73359_14636_1_16 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec73359_14636_1_16 q p) ec73359_14636_1_36) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec73359_14636_1_24 q p ec73359_14636_1_36 (@Eq.refl Bool Bool.true)).2

private theorem ec73359_14636_1_211 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec73359_14636_1_202 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec73359_14636_1_202 q p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_14636_1_202 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec73359_14636_1_202 q p))) (And (@LT.lt Real Real.instLT (ec73359_14636_1_202 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec73359_14636_1_202 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec73359_14636_1_202 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec73359_14636_1_202 q p))) (@LE.le Real Real.instLE (ec73359_14636_1_202 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec73359_14636_1_202 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec73359_14636_1_202 q p)

private theorem ec73359_14636_1_238 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec73359_14636_1_197 ec73359_14636_1_37) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec73359_14636_1_37) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec73359_14636_1_37) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec73359_14636_1_197 ec73359_14636_1_37 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

private theorem ec73359_14636_1_246 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) ec73359_14636_1_45 (ec73359_14636_1_215 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec73359_14636_1_45 (ec73359_14636_1_215 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule ec73359_14636_1_45 (ec73359_14636_1_215 q p)

private theorem ec73359_14636_1_253 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec73359_14636_1_207) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec73359_14636_1_45)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec73359_14636_1_207 ec73359_14636_1_45 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo

private theorem ec73359_14636_1_278 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7312) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec73359_14636_1_62 ec73359_14636_1_250 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7312) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7312) ec73359_14636_1_62 ec73359_14636_1_250) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_14636_1_62 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 7312) ec73359_14636_1_62 ec73359_14636_1_250

private theorem ec73359_14636_1_280 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec73359_14636_1_62 ec73359_14636_1_250 ec73359_14636_1_62 ec73359_14636_1_250 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 7312) ec73359_14636_1_62 ec73359_14636_1_250

private theorem ec73359_14636_1_282 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7312) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec73359_14636_1_62 ec73359_14636_1_250 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7312) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7312) ec73359_14636_1_62 ec73359_14636_1_250) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_14636_1_62 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 7312) ec73359_14636_1_62 ec73359_14636_1_250

private theorem ec73359_14636_1_283 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7312) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec73359_14636_1_62 ec73359_14636_1_250 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7312) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec73359_14636_1_62 ec73359_14636_1_250 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 7312) ec73359_14636_1_62 ec73359_14636_1_250

private theorem ec73359_14636_1_285 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec73359_14636_1_284 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec73359_14636_1_284 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec73359_14636_1_284

private theorem ec73359_14636_1_287 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec73359_14636_1_284 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec73359_14636_1_284 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec73359_14636_1_284

private theorem ec73359_14636_1_289 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec73359_14636_1_284 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec73359_14636_1_284 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec73359_14636_1_284

private theorem ec73359_14636_1_320 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec73359_14636_1_90 ec73359_14636_1_295 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2468) ec73359_14636_1_90 ec73359_14636_1_295) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_14636_1_90 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2468) ec73359_14636_1_90 ec73359_14636_1_295

private theorem ec73359_14636_1_321 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec73359_14636_1_90 ec73359_14636_1_295 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2468) ec73359_14636_1_90 ec73359_14636_1_295) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_14636_1_90 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2468) ec73359_14636_1_90 ec73359_14636_1_295

private theorem ec73359_14636_1_322 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec73359_14636_1_90 ec73359_14636_1_295 ec73359_14636_1_90 ec73359_14636_1_295 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2468) ec73359_14636_1_90 ec73359_14636_1_295

private theorem ec73359_14636_1_324 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec73359_14636_1_90 ec73359_14636_1_295 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec73359_14636_1_90 ec73359_14636_1_295 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2468) ec73359_14636_1_90 ec73359_14636_1_295

private theorem ec73359_14636_1_326 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec73359_14636_1_319 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec73359_14636_1_319 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec73359_14636_1_319 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec73359_14636_1_319

private theorem ec73359_14636_1_327 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec73359_14636_1_319 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec73359_14636_1_319 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec73359_14636_1_319

private theorem ec73359_14636_1_328 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec73359_14636_1_319 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec73359_14636_1_319 y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec73359_14636_1_319 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec73359_14636_1_319

private theorem ec73359_14636_1_329 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec73359_14636_1_319 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec73359_14636_1_319 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec73359_14636_1_319

private theorem ec73359_14636_1_330 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec73359_14636_1_319 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec73359_14636_1_319 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec73359_14636_1_319

private theorem ec73359_14636_1_332 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec73359_14636_1_56 ec73359_14636_1_303 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec73359_14636_1_56 ec73359_14636_1_303 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5776) ec73359_14636_1_56 ec73359_14636_1_303

private theorem ec73359_14636_1_335 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec73359_14636_1_56 ec73359_14636_1_303 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec73359_14636_1_56 ec73359_14636_1_303) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_14636_1_56 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5776) ec73359_14636_1_56 ec73359_14636_1_303

private theorem ec73359_14636_1_336 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec73359_14636_1_56 ec73359_14636_1_303 ec73359_14636_1_56 ec73359_14636_1_303 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5776) ec73359_14636_1_56 ec73359_14636_1_303

private theorem ec73359_14636_1_337 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec73359_14636_1_56 ec73359_14636_1_303 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec73359_14636_1_56 ec73359_14636_1_303) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_14636_1_56 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5776) ec73359_14636_1_56 ec73359_14636_1_303

private theorem ec73359_14636_1_338 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec73359_14636_1_331 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec73359_14636_1_331 y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec73359_14636_1_331 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec73359_14636_1_331

private theorem ec73359_14636_1_339 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec73359_14636_1_331 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec73359_14636_1_331 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec73359_14636_1_331

private theorem ec73359_14636_1_340 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec73359_14636_1_331 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec73359_14636_1_331 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec73359_14636_1_331

private theorem ec73359_14636_1_342 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 82388) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82388) ec73359_14636_1_51 (ec73359_14636_1_309 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82388) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 82388) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82388) ec73359_14636_1_51 (ec73359_14636_1_309 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 82388) ec73359_14636_1_51 (ec73359_14636_1_309 q p)

private theorem ec73359_14636_1_344 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec73359_14636_1_38 ec73359_14636_1_314 ec73359_14636_1_38 ec73359_14636_1_314 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40004) ec73359_14636_1_38 ec73359_14636_1_314

private theorem ec73359_14636_1_346 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 82388) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82388) ec73359_14636_1_51 (ec73359_14636_1_309 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82388) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 82388) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82388) ec73359_14636_1_51 (ec73359_14636_1_309 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_14636_1_51 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 82388) ec73359_14636_1_51 (ec73359_14636_1_309 q p)

private theorem ec73359_14636_1_348 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec73359_14636_1_38 ec73359_14636_1_314 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec73359_14636_1_38 ec73359_14636_1_314) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_14636_1_38 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40004) ec73359_14636_1_38 ec73359_14636_1_314

private theorem ec73359_14636_1_349 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 82388) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82388) ec73359_14636_1_51 (ec73359_14636_1_309 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82388) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 82388) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82388) ec73359_14636_1_51 (ec73359_14636_1_309 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_14636_1_51 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 82388) ec73359_14636_1_51 (ec73359_14636_1_309 q p)

private theorem ec73359_14636_1_350 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec73359_14636_1_38 ec73359_14636_1_314 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec73359_14636_1_38 ec73359_14636_1_314) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_14636_1_38 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40004) ec73359_14636_1_38 ec73359_14636_1_314

private theorem ec73359_14636_1_351 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82388) ec73359_14636_1_51 (ec73359_14636_1_309 q p) ec73359_14636_1_51 (ec73359_14636_1_309 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 82388) ec73359_14636_1_51 (ec73359_14636_1_309 q p)

private theorem ec73359_14636_1_353 :
    @LE.le Real Real.instLE ec73359_14636_1_45 ec73359_14636_1_207 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec73359_14636_1_207 ec73359_14636_1_45 ec73359_14636_1_253

private theorem ec73359_14636_1_354 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_14636_1_345 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_14636_1_345 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec73359_14636_1_345 q p)

private theorem ec73359_14636_1_355 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_14636_1_345 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_14636_1_345 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec73359_14636_1_345 q p)

private theorem ec73359_14636_1_356 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_345 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_345 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec73359_14636_1_345 q p)

private theorem ec73359_14636_1_370 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec73359_14636_1_265) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec73359_14636_1_265 Bool.false (nat_lit 10000) (nat_lit 1) ec73359_14636_1_238

private theorem ec73359_14636_1_372 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec73359_14636_1_53 ec73359_14636_1_366 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec73359_14636_1_53 ec73359_14636_1_366) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_14636_1_53 d) :=
  ec73359_14636_1_104 ec73359_14636_1_366

private theorem ec73359_14636_1_374 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec73359_14636_1_53 ec73359_14636_1_366 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec73359_14636_1_53 ec73359_14636_1_366 d t :=
  ec73359_14636_1_86 ec73359_14636_1_366

private theorem ec73359_14636_1_375 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec73359_14636_1_53 ec73359_14636_1_366 ec73359_14636_1_53 ec73359_14636_1_366 :=
  ec73359_14636_1_89 ec73359_14636_1_366

private theorem ec73359_14636_1_376 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec73359_14636_1_53 ec73359_14636_1_366 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec73359_14636_1_53 ec73359_14636_1_366) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_14636_1_53 d) :=
  ec73359_14636_1_95 ec73359_14636_1_366

private theorem ec73359_14636_1_378 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec73359_14636_1_53 (ec73359_14636_1_367 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec73359_14636_1_53 (ec73359_14636_1_367 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_14636_1_86 (ec73359_14636_1_367 q p)

private theorem ec73359_14636_1_379 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec73359_14636_1_373 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec73359_14636_1_373 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec73359_14636_1_373

private theorem ec73359_14636_1_380 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec73359_14636_1_373 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec73359_14636_1_373 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec73359_14636_1_373

private theorem ec73359_14636_1_381 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec73359_14636_1_53 (ec73359_14636_1_367 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec73359_14636_1_53 (ec73359_14636_1_367 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_14636_1_53 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_14636_1_95 (ec73359_14636_1_367 q p)

private theorem ec73359_14636_1_382 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec73359_14636_1_53 (ec73359_14636_1_367 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec73359_14636_1_53 (ec73359_14636_1_367 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_14636_1_53 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_14636_1_104 (ec73359_14636_1_367 q p)

private theorem ec73359_14636_1_383 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec73359_14636_1_53 (ec73359_14636_1_367 q p) ec73359_14636_1_53 (ec73359_14636_1_367 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_14636_1_89 (ec73359_14636_1_367 q p)

private theorem ec73359_14636_1_384 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_14636_1_377 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_14636_1_377 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec73359_14636_1_377 q p)

private theorem ec73359_14636_1_386 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_14636_1_377 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_14636_1_377 q p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_377 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec73359_14636_1_377 q p)

private theorem ec73359_14636_1_387 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_14636_1_377 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_14636_1_377 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec73359_14636_1_377 q p)

private theorem ec73359_14636_1_389 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76756) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76756) ec73359_14636_1_55 (ec73359_14636_1_371 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76756) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76756) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 76756) ec73359_14636_1_55 (ec73359_14636_1_371 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_14636_1_55 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 76756) ec73359_14636_1_55 (ec73359_14636_1_371 q p)

private theorem ec73359_14636_1_390 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76756) ec73359_14636_1_55 (ec73359_14636_1_371 q p) ec73359_14636_1_55 (ec73359_14636_1_371 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 76756) ec73359_14636_1_55 (ec73359_14636_1_371 q p)

private theorem ec73359_14636_1_392 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76756) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76756) ec73359_14636_1_55 (ec73359_14636_1_371 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76756) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76756) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 76756) ec73359_14636_1_55 (ec73359_14636_1_371 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_14636_1_55 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 76756) ec73359_14636_1_55 (ec73359_14636_1_371 q p)

private theorem ec73359_14636_1_393 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76756) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76756) ec73359_14636_1_55 (ec73359_14636_1_371 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76756) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76756) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76756) ec73359_14636_1_55 (ec73359_14636_1_371 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 76756) ec73359_14636_1_55 (ec73359_14636_1_371 q p)

private theorem ec73359_14636_1_395 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_14636_1_391 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_14636_1_391 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec73359_14636_1_391 q p)

private theorem ec73359_14636_1_403 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73359_14636_1_50 (ec73359_14636_1_397 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec73359_14636_1_50 (ec73359_14636_1_397 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_14636_1_50 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec73359_14636_1_50 (ec73359_14636_1_397 q p)

private theorem ec73359_14636_1_404 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73359_14636_1_50 (ec73359_14636_1_397 q p) ec73359_14636_1_50 (ec73359_14636_1_397 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec73359_14636_1_50 (ec73359_14636_1_397 q p)

private theorem ec73359_14636_1_405 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73359_14636_1_50 (ec73359_14636_1_397 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec73359_14636_1_50 (ec73359_14636_1_397 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_14636_1_50 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec73359_14636_1_50 (ec73359_14636_1_397 q p)

private theorem ec73359_14636_1_408 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73359_14636_1_50 (ec73359_14636_1_397 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73359_14636_1_50 (ec73359_14636_1_397 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec73359_14636_1_50 (ec73359_14636_1_397 q p)

private theorem ec73359_14636_1_410 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_407 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_407 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_407 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec73359_14636_1_407 q p)

private theorem ec73359_14636_1_411 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_14636_1_407 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec73359_14636_1_407 q p)

private theorem ec73359_14636_1_415 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84948) ec73359_14636_1_102 (ec73359_14636_1_400 q p) ec73359_14636_1_102 (ec73359_14636_1_400 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 84948) ec73359_14636_1_102 (ec73359_14636_1_400 q p)

private theorem ec73359_14636_1_418 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84948) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84948) ec73359_14636_1_102 (ec73359_14636_1_400 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84948) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84948) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84948) ec73359_14636_1_102 (ec73359_14636_1_400 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_14636_1_102 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 84948) ec73359_14636_1_102 (ec73359_14636_1_400 q p)

private theorem ec73359_14636_1_419 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84948) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84948) ec73359_14636_1_102 (ec73359_14636_1_400 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84948) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84948) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84948) ec73359_14636_1_102 (ec73359_14636_1_400 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 84948) ec73359_14636_1_102 (ec73359_14636_1_400 q p)

private theorem ec73359_14636_1_421 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84948) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84948) ec73359_14636_1_102 (ec73359_14636_1_400 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84948) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84948) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84948) ec73359_14636_1_102 (ec73359_14636_1_400 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_14636_1_102 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 84948) ec73359_14636_1_102 (ec73359_14636_1_400 q p)

private theorem ec73359_14636_1_422 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_420 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_420 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_420 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec73359_14636_1_420 q p)

private theorem ec73359_14636_1_423 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_420 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_420 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec73359_14636_1_420 q p)

private theorem ec73359_14636_1_424 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_14636_1_420 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_14636_1_420 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec73359_14636_1_420 q p)

private theorem ec73359_14636_1_425 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_14636_1_420 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec73359_14636_1_420 q p)

private theorem ec73359_14636_1_426 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_14636_1_420 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_14636_1_420 q p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_420 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec73359_14636_1_420 q p)

private theorem ec73359_14636_1_431 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec73359_14636_1_62 ec73359_14636_1_250 ec73359_14636_1_35 ec73359_14636_1_200 :=
  ec73359_14636_1_283 ec73359_14636_1_35 ec73359_14636_1_21 ec73359_14636_1_200 ec73359_14636_1_280

private theorem ec73359_14636_1_450 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec73359_14636_1_90 ec73359_14636_1_295 ec73359_14636_1_58 ec73359_14636_1_252 :=
  ec73359_14636_1_324 ec73359_14636_1_58 ec73359_14636_1_19 ec73359_14636_1_252 ec73359_14636_1_322

private theorem ec73359_14636_1_453 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec73359_14636_1_56 ec73359_14636_1_303 ec73359_14636_1_34 ec73359_14636_1_269 :=
  ec73359_14636_1_332 ec73359_14636_1_34 ec73359_14636_1_21 ec73359_14636_1_269 ec73359_14636_1_336

private theorem ec73359_14636_1_454 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82388) ec73359_14636_1_51 (ec73359_14636_1_309 q p) ec73359_14636_1_25 (ec73359_14636_1_272 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_14636_1_342 q p ec73359_14636_1_25 (ec73359_14636_1_23 q p) (ec73359_14636_1_272 q p) (ec73359_14636_1_351 q p)

private theorem ec73359_14636_1_455 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec73359_14636_1_62 ec73359_14636_1_250 ec73359_14636_1_6 ec73359_14636_1_137 :=
  ec73359_14636_1_283 ec73359_14636_1_6 ec73359_14636_1_19 ec73359_14636_1_137 ec73359_14636_1_431

private theorem ec73359_14636_1_457 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec73359_14636_1_38 ec73359_14636_1_314 ec73359_14636_1_0 ec73359_14636_1_127 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40004) ec73359_14636_1_38 ec73359_14636_1_314 ec73359_14636_1_0 ec73359_14636_1_265 ec73359_14636_1_127 ec73359_14636_1_344

private theorem ec73359_14636_1_463 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec73359_14636_1_53 ec73359_14636_1_366 ec73359_14636_1_26 ec73359_14636_1_201 :=
  ec73359_14636_1_374 ec73359_14636_1_26 ec73359_14636_1_273 ec73359_14636_1_201 ec73359_14636_1_375

private theorem ec73359_14636_1_464 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec73359_14636_1_53 (ec73359_14636_1_367 q p) ec73359_14636_1_26 ec73359_14636_1_317 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_14636_1_378 q p ec73359_14636_1_26 (ec73359_14636_1_23 q p) ec73359_14636_1_317 (ec73359_14636_1_383 q p)

private theorem ec73359_14636_1_466 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76756) ec73359_14636_1_55 (ec73359_14636_1_371 q p) ec73359_14636_1_30 (ec73359_14636_1_290 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_14636_1_393 q p ec73359_14636_1_30 (ec73359_14636_1_210 q p) (ec73359_14636_1_290 q p) (ec73359_14636_1_390 q p)

private theorem ec73359_14636_1_467 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec73359_14636_1_90 ec73359_14636_1_295 ec73359_14636_1_39 ec73359_14636_1_204 :=
  ec73359_14636_1_324 ec73359_14636_1_39 ec73359_14636_1_20 ec73359_14636_1_204 ec73359_14636_1_450

private theorem ec73359_14636_1_469 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec73359_14636_1_56 ec73359_14636_1_303 ec73359_14636_1_18 ec73359_14636_1_122 :=
  ec73359_14636_1_332 ec73359_14636_1_18 ec73359_14636_1_207 ec73359_14636_1_122 ec73359_14636_1_453

private theorem ec73359_14636_1_471 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82388) ec73359_14636_1_51 (ec73359_14636_1_309 q p) ec73359_14636_1_2 ec73359_14636_1_134 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_14636_1_342 q p ec73359_14636_1_2 (ec73359_14636_1_210 q p) ec73359_14636_1_134 (ec73359_14636_1_454 q p)

private theorem ec73359_14636_1_472 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73359_14636_1_50 (ec73359_14636_1_397 q p) ec73359_14636_1_27 (ec73359_14636_1_276 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_14636_1_408 q p ec73359_14636_1_27 (ec73359_14636_1_266 q p) (ec73359_14636_1_276 q p) (ec73359_14636_1_404 q p)

private theorem ec73359_14636_1_474 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84948) ec73359_14636_1_102 (ec73359_14636_1_400 q p) ec73359_14636_1_60 ec73359_14636_1_313 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_14636_1_419 q p ec73359_14636_1_60 (ec73359_14636_1_227 q p) ec73359_14636_1_313 (ec73359_14636_1_415 q p)

private theorem ec73359_14636_1_476 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec73359_14636_1_53 ec73359_14636_1_366 ec73359_14636_1_5 ec73359_14636_1_130 :=
  ec73359_14636_1_374 ec73359_14636_1_5 ec73359_14636_1_22 ec73359_14636_1_130 ec73359_14636_1_463

private theorem ec73359_14636_1_477 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec73359_14636_1_90 ec73359_14636_1_295 ec73359_14636_1_3 ec73359_14636_1_97 :=
  ec73359_14636_1_324 ec73359_14636_1_3 ec73359_14636_1_45 ec73359_14636_1_97 ec73359_14636_1_467

private theorem ec73359_14636_1_478 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2468) ec73359_14636_1_90 ec73359_14636_1_295) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_14636_1_45) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_14636_1_90 ec73359_14636_1_3) :=
  ec73359_14636_1_321 ec73359_14636_1_3 ec73359_14636_1_45 ec73359_14636_1_97 ec73359_14636_1_467

private theorem ec73359_14636_1_481 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec73359_14636_1_53 (ec73359_14636_1_367 q p) ec73359_14636_1_5 ec73359_14636_1_130 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_14636_1_378 q p ec73359_14636_1_5 ec73359_14636_1_273 ec73359_14636_1_130 (ec73359_14636_1_464 q p)

private theorem ec73359_14636_1_482 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76756) ec73359_14636_1_55 (ec73359_14636_1_371 q p) ec73359_14636_1_4 ec73359_14636_1_115 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_14636_1_393 q p ec73359_14636_1_4 (ec73359_14636_1_227 q p) ec73359_14636_1_115 (ec73359_14636_1_466 q p)

private theorem ec73359_14636_1_483 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73359_14636_1_50 (ec73359_14636_1_397 q p) ec73359_14636_1_1 ec73359_14636_1_129 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_14636_1_408 q p ec73359_14636_1_1 (ec73359_14636_1_215 q p) ec73359_14636_1_129 (ec73359_14636_1_472 q p)

private theorem ec73359_14636_1_487 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84948) ec73359_14636_1_102 (ec73359_14636_1_400 q p) ec73359_14636_1_28 ec73359_14636_1_219 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_14636_1_419 q p ec73359_14636_1_28 ec73359_14636_1_207 ec73359_14636_1_219 (ec73359_14636_1_474 q p)

private theorem ec73359_14636_1_491 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84948) ec73359_14636_1_102 (ec73359_14636_1_400 q p) ec73359_14636_1_13 ec73359_14636_1_126 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_14636_1_419 q p ec73359_14636_1_13 ec73359_14636_1_80 ec73359_14636_1_126 (ec73359_14636_1_487 q p)

private theorem ec73359_14636_1_494 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11035981723380998668275417088) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11035981723380998668275417088) ec73359_14636_1_255 (ec73359_14636_1_493 q p τ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11035981723380998668275417088) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11035981723380998668275417088) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11035981723380998668275417088) ec73359_14636_1_255 (ec73359_14636_1_493 q p τ)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_14636_1_255 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 11035981723380998668275417088) ec73359_14636_1_255 (ec73359_14636_1_493 q p τ)

private theorem ec73359_14636_1_495 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11035981723380998668275417088) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11035981723380998668275417088) ec73359_14636_1_255 (ec73359_14636_1_493 q p τ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11035981723380998668275417088) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11035981723380998668275417088) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11035981723380998668275417088) ec73359_14636_1_255 (ec73359_14636_1_493 q p τ) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 11035981723380998668275417088) ec73359_14636_1_255 (ec73359_14636_1_493 q p τ)

private theorem ec73359_14636_1_496 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11035981723380998668275417088) ec73359_14636_1_255 (ec73359_14636_1_493 q p τ) ec73359_14636_1_255 (ec73359_14636_1_493 q p τ) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 11035981723380998668275417088) ec73359_14636_1_255 (ec73359_14636_1_493 q p τ)

private theorem ec73359_14636_1_498 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11035981723380998668275417088) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11035981723380998668275417088) ec73359_14636_1_255 (ec73359_14636_1_493 q p τ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11035981723380998668275417088) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11035981723380998668275417088) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11035981723380998668275417088) ec73359_14636_1_255 (ec73359_14636_1_493 q p τ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_14636_1_255 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 11035981723380998668275417088) ec73359_14636_1_255 (ec73359_14636_1_493 q p τ)

private theorem ec73359_14636_1_499 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_14636_1_497 q p τ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_14636_1_497 q p τ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec73359_14636_1_497 q p τ)

private theorem ec73359_14636_1_500 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_14636_1_497 q p τ) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_14636_1_497 q p τ) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_14636_1_497 q p τ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec73359_14636_1_497 q p τ)

private theorem ec73359_14636_1_501 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec73359_14636_1_497 q p τ)

private theorem ec73359_14636_1_502 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_14636_1_497 q p τ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_14636_1_497 q p τ) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec73359_14636_1_497 q p τ)

private theorem ec73359_14636_1_503 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_14636_1_497 q p τ) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_14636_1_497 q p τ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec73359_14636_1_497 q p τ)

private theorem ec73359_14636_1_504 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_14636_1_497 q p τ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_14636_1_497 q p τ) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec73359_14636_1_497 q p τ)

private theorem ec73359_14636_1_505 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_14636_1_497 q p τ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_14636_1_497 q p τ) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec73359_14636_1_497 q p τ)

private theorem ec73359_14636_1_506 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_14636_1_497 q p τ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_14636_1_497 q p τ) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec73359_14636_1_497 q p τ)

private theorem ec73359_14636_1_507 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec73359_14636_1_497 q p τ)

private theorem ec73359_14636_1_508 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84948) ec73359_14636_1_102 (ec73359_14636_1_400 q p)) ec73359_14636_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_14636_1_102 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_14636_1_421 q p (nat_lit 1) ec73359_14636_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 84948)) (ec73359_14636_1_491 q p)

private theorem ec73359_14636_1_512 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73359_14636_1_265 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40004) ec73359_14636_1_38 ec73359_14636_1_314 (Nat.add ec73359_14636_1_146 ec73359_14636_1_195) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73359_14636_1_265 (nat_lit 0) (ec73359_14636_1_46 ec73359_14636_1_0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec73359_14636_1_347) (ec73359_14636_1_350 ec73359_14636_1_0 ec73359_14636_1_265 ec73359_14636_1_127 ec73359_14636_1_344) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec73359_14636_1_347 ec73359_14636_1_146 ec73359_14636_1_195 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec73359_14636_1_347 ec73359_14636_1_99 Bool.true (nat_lit 9999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec73359_14636_1_347 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73359_14636_1_45 (nat_lit 0) ec73359_14636_1_59 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec73359_14636_1_347) (ec73359_14636_1_348 (nat_lit 1) ec73359_14636_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec73359_14636_1_457) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec73359_14636_1_347 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) ec73359_14636_1_45) ec73359_14636_1_265 ec73359_14636_1_100 ec73359_14636_1_106 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec73359_14636_1_347 ec73359_14636_1_45 ec73359_14636_1_61 (nat_lit 10000) (ec73359_14636_1_350 (nat_lit 1) ec73359_14636_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec73359_14636_1_457)) (ec73359_14636_1_348 ec73359_14636_1_0 ec73359_14636_1_265 ec73359_14636_1_127 ec73359_14636_1_344) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec73359_14636_1_265 ec73359_14636_1_45 Bool.false (nat_lit 10000) (nat_lit 0) ec73359_14636_1_238)))

private theorem ec73359_14636_1_513 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73359_14636_1_16 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73359_14636_1_265 (ec73359_14636_1_16 q p) ec73359_14636_1_512 (ec73359_14636_1_10 q p)

private theorem ec73359_14636_1_514 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec73359_14636_1_265) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec73359_14636_1_16 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec73359_14636_1_265 (ec73359_14636_1_16 q p) (ec73359_14636_1_10 q p) ec73359_14636_1_512

private theorem ec73359_14636_1_515 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec73359_14636_1_16 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec73359_14636_1_29 q p).2.1 (ec73359_14636_1_513 q p)

private theorem ec73359_14636_1_516 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) τ → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero τ :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) (ht : @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) τ) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73359_14636_1_42 q p) τ (ec73359_14636_1_515 q p) ht

private theorem ec73359_14636_1_517 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11035981723380998668275417088) ec73359_14636_1_255 (ec73359_14636_1_493 q p τ) ec73359_14636_1_251 (ec73359_14636_1_492 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_495 q p τ ec73359_14636_1_251 (ec73359_14636_1_14 τ) (ec73359_14636_1_492 q p) (ec73359_14636_1_496 q p τ)

private theorem ec73359_14636_1_518 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11035981723380998668275417088) ec73359_14636_1_255 (ec73359_14636_1_493 q p τ) ec73359_14636_1_239 (ec73359_14636_1_490 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_495 q p τ ec73359_14636_1_239 ec73359_14636_1_273 (ec73359_14636_1_490 q p) (ec73359_14636_1_517 q p τ)

private theorem ec73359_14636_1_519 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11035981723380998668275417088) ec73359_14636_1_255 (ec73359_14636_1_493 q p τ) ec73359_14636_1_231 (ec73359_14636_1_488 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_495 q p τ ec73359_14636_1_231 (ec73359_14636_1_215 q p) (ec73359_14636_1_488 q p) (ec73359_14636_1_518 q p τ)

private theorem ec73359_14636_1_520 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11035981723380998668275417088) ec73359_14636_1_255 (ec73359_14636_1_493 q p τ) ec73359_14636_1_226 (ec73359_14636_1_484 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_495 q p τ ec73359_14636_1_226 (ec73359_14636_1_212 q p) (ec73359_14636_1_484 q p) (ec73359_14636_1_519 q p τ)

private theorem ec73359_14636_1_521 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11035981723380998668275417088) ec73359_14636_1_255 (ec73359_14636_1_493 q p τ) ec73359_14636_1_216 (ec73359_14636_1_480 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_495 q p τ ec73359_14636_1_216 (ec73359_14636_1_274 q p) (ec73359_14636_1_480 q p) (ec73359_14636_1_520 q p τ)

private theorem ec73359_14636_1_522 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11035981723380998668275417088) ec73359_14636_1_255 (ec73359_14636_1_493 q p τ) ec73359_14636_1_206 (ec73359_14636_1_475 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_495 q p τ ec73359_14636_1_206 (ec73359_14636_1_223 q p) (ec73359_14636_1_475 q p) (ec73359_14636_1_521 q p τ)

private theorem ec73359_14636_1_523 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11035981723380998668275417088) ec73359_14636_1_255 (ec73359_14636_1_493 q p τ) ec73359_14636_1_196 (ec73359_14636_1_460 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_495 q p τ ec73359_14636_1_196 (ec73359_14636_1_369 q p) (ec73359_14636_1_460 q p) (ec73359_14636_1_522 q p τ)

private theorem ec73359_14636_1_524 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11035981723380998668275417088) ec73359_14636_1_255 (ec73359_14636_1_493 q p τ) ec73359_14636_1_190 (ec73359_14636_1_447 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_495 q p τ ec73359_14636_1_190 (ec73359_14636_1_266 q p) (ec73359_14636_1_447 q p) (ec73359_14636_1_523 q p τ)

private theorem ec73359_14636_1_525 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11035981723380998668275417088) ec73359_14636_1_255 (ec73359_14636_1_493 q p τ) ec73359_14636_1_175 (ec73359_14636_1_440 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_495 q p τ ec73359_14636_1_175 (ec73359_14636_1_23 q p) (ec73359_14636_1_440 q p) (ec73359_14636_1_524 q p τ)

private theorem ec73359_14636_1_526 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11035981723380998668275417088) ec73359_14636_1_255 (ec73359_14636_1_493 q p τ)) (ec73359_14636_1_23 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_14636_1_255 ec73359_14636_1_175) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_494 q p τ ec73359_14636_1_175 (ec73359_14636_1_23 q p) (ec73359_14636_1_440 q p) (ec73359_14636_1_524 q p τ)

private theorem ec73359_14636_1_527 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec73359_14636_1_373 (Nat.add ec73359_14636_1_221 ec73359_14636_1_236) (Bool.or Bool.false Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec73359_14636_1_373 ec73359_14636_1_221 ec73359_14636_1_236 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec73359_14636_1_373 ec73359_14636_1_75 ec73359_14636_1_44 ec73359_14636_1_119 ec73359_14636_1_150 (ec73359_14636_1_380 ec73359_14636_1_45 ec73359_14636_1_91 (nat_lit 425) (ec73359_14636_1_376 (nat_lit 1) ec73359_14636_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956)) ec73359_14636_1_476)) (ec73359_14636_1_379 ec73359_14636_1_22 ec73359_14636_1_133 (nat_lit 32) (ec73359_14636_1_372 ec73359_14636_1_5 ec73359_14636_1_22 ec73359_14636_1_130 ec73359_14636_1_463)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 2468) ec73359_14636_1_90 ec73359_14636_1_295 (Nat.add ec73359_14636_1_254 ec73359_14636_1_401) ec73359_14636_1_75 ec73359_14636_1_44 (Nat.mul (nat_lit 425) ec73359_14636_1_166) (Nat.mul (nat_lit 32) ec73359_14636_1_118) (ec73359_14636_1_330 ec73359_14636_1_45 ec73359_14636_1_166 (nat_lit 425) (ec73359_14636_1_320 ec73359_14636_1_3 ec73359_14636_1_45 ec73359_14636_1_97 ec73359_14636_1_467)) (ec73359_14636_1_329 ec73359_14636_1_22 ec73359_14636_1_118 (nat_lit 32) (ec73359_14636_1_321 (nat_lit 1) ec73359_14636_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2468)) ec73359_14636_1_477)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec73359_14636_1_326 ec73359_14636_1_254 ec73359_14636_1_401 Bool.false Bool.false (ec73359_14636_1_327 ec73359_14636_1_240 Bool.false (nat_lit 127) (ec73359_14636_1_328 ec73359_14636_1_45 ec73359_14636_1_20 ec73359_14636_1_158 ec73359_14636_1_178 ec73359_14636_1_478 (ec73359_14636_1_320 ec73359_14636_1_39 ec73359_14636_1_20 ec73359_14636_1_204 ec73359_14636_1_450) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec73359_14636_1_45 ec73359_14636_1_207 ec73359_14636_1_20 ec73359_14636_1_353 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec73359_14636_1_20 ec73359_14636_1_207 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true))))) (ec73359_14636_1_326 ec73359_14636_1_263 ec73359_14636_1_308 Bool.false Bool.false (ec73359_14636_1_328 ec73359_14636_1_68 ec73359_14636_1_49 ec73359_14636_1_172 ec73359_14636_1_198 (ec73359_14636_1_329 ec73359_14636_1_45 ec73359_14636_1_158 (nat_lit 297) ec73359_14636_1_478) (ec73359_14636_1_330 ec73359_14636_1_19 ec73359_14636_1_191 (nat_lit 32) (ec73359_14636_1_320 ec73359_14636_1_58 ec73359_14636_1_19 ec73359_14636_1_252 ec73359_14636_1_322)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 7312) ec73359_14636_1_62 ec73359_14636_1_250 (Nat.add ec73359_14636_1_248 ec73359_14636_1_243) ec73359_14636_1_68 ec73359_14636_1_49 (Nat.mul (nat_lit 297) ec73359_14636_1_82) (Nat.mul (nat_lit 32) ec73359_14636_1_123) (ec73359_14636_1_287 ec73359_14636_1_45 ec73359_14636_1_82 (nat_lit 297) (ec73359_14636_1_278 (nat_lit 1) ec73359_14636_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7312)) ec73359_14636_1_455)) (ec73359_14636_1_285 ec73359_14636_1_19 ec73359_14636_1_123 (nat_lit 32) (ec73359_14636_1_282 ec73359_14636_1_6 ec73359_14636_1_19 ec73359_14636_1_137 ec73359_14636_1_431)) (nat_lit 3) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec73359_14636_1_284 ec73359_14636_1_248 ec73359_14636_1_243 Bool.false Bool.false (ec73359_14636_1_289 ec73359_14636_1_235 Bool.false (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec73359_14636_1_284 ec73359_14636_1_68 ec73359_14636_1_47 ec73359_14636_1_128 ec73359_14636_1_181 (ec73359_14636_1_285 ec73359_14636_1_45 ec73359_14636_1_83 (nat_lit 297) (ec73359_14636_1_282 (nat_lit 1) ec73359_14636_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7312)) ec73359_14636_1_455)) (ec73359_14636_1_287 ec73359_14636_1_21 ec73359_14636_1_155 (nat_lit 128) (ec73359_14636_1_278 ec73359_14636_1_35 ec73359_14636_1_21 ec73359_14636_1_200 ec73359_14636_1_280)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 5776) ec73359_14636_1_56 ec73359_14636_1_303 (Nat.add ec73359_14636_1_220 ec73359_14636_1_241) ec73359_14636_1_68 ec73359_14636_1_47 (Nat.mul (nat_lit 297) ec73359_14636_1_107) (Nat.mul (nat_lit 128) ec73359_14636_1_153) (ec73359_14636_1_339 ec73359_14636_1_45 ec73359_14636_1_107 (nat_lit 297) (ec73359_14636_1_337 (nat_lit 1) ec73359_14636_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec73359_14636_1_469)) (ec73359_14636_1_340 ec73359_14636_1_21 ec73359_14636_1_153 (nat_lit 128) (ec73359_14636_1_335 ec73359_14636_1_34 ec73359_14636_1_21 ec73359_14636_1_269 ec73359_14636_1_336)) (nat_lit 1) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec73359_14636_1_331 ec73359_14636_1_220 ec73359_14636_1_241 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec73359_14636_1_331 ec73359_14636_1_208 Bool.false (nat_lit 593) (ec73359_14636_1_338 ec73359_14636_1_45 ec73359_14636_1_207 ec73359_14636_1_101 ec73359_14636_1_120 (ec73359_14636_1_335 (nat_lit 1) ec73359_14636_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec73359_14636_1_469) (ec73359_14636_1_337 ec73359_14636_1_18 ec73359_14636_1_207 ec73359_14636_1_122 ec73359_14636_1_453) ec73359_14636_1_353)) (ec73359_14636_1_338 ec73359_14636_1_217 ec73359_14636_1_40 ec73359_14636_1_168 ec73359_14636_1_171 (ec73359_14636_1_340 ec73359_14636_1_207 ec73359_14636_1_136 (nat_lit 594) (ec73359_14636_1_335 ec73359_14636_1_18 ec73359_14636_1_207 ec73359_14636_1_122 ec73359_14636_1_453)) (ec73359_14636_1_339 ec73359_14636_1_21 ec73359_14636_1_162 (nat_lit 256) (ec73359_14636_1_337 ec73359_14636_1_34 ec73359_14636_1_21 ec73359_14636_1_269 ec73359_14636_1_336)) ec73359_14636_1_149))))) (ec73359_14636_1_289 ec73359_14636_1_229 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec73359_14636_1_284 ec73359_14636_1_48 ec73359_14636_1_19 ec73359_14636_1_185 ec73359_14636_1_143 (ec73359_14636_1_285 ec73359_14636_1_21 ec73359_14636_1_156 (nat_lit 4) (ec73359_14636_1_282 ec73359_14636_1_35 ec73359_14636_1_21 ec73359_14636_1_200 ec73359_14636_1_280)) (ec73359_14636_1_278 ec73359_14636_1_6 ec73359_14636_1_19 ec73359_14636_1_137 ec73359_14636_1_431) ec73359_14636_1_66))))) (ec73359_14636_1_327 ec73359_14636_1_302 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec73359_14636_1_319 ec73359_14636_1_135 ec73359_14636_1_22 ec73359_14636_1_261 ec73359_14636_1_113 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec73359_14636_1_319 ec73359_14636_1_43 ec73359_14636_1_19 ec73359_14636_1_193 ec73359_14636_1_189 (ec73359_14636_1_329 ec73359_14636_1_20 ec73359_14636_1_183 (nat_lit 4) (ec73359_14636_1_321 ec73359_14636_1_39 ec73359_14636_1_20 ec73359_14636_1_204 ec73359_14636_1_450)) (ec73359_14636_1_321 ec73359_14636_1_58 ec73359_14636_1_19 ec73359_14636_1_252 ec73359_14636_1_322)) (ec73359_14636_1_320 (nat_lit 1) ec73359_14636_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2468)) ec73359_14636_1_477) ec73359_14636_1_148)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec73359_14636_1_373 ec73359_14636_1_224 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec73359_14636_1_373 ec73359_14636_1_22 ec73359_14636_1_273 ec73359_14636_1_138 ec73359_14636_1_151 (ec73359_14636_1_376 ec73359_14636_1_5 ec73359_14636_1_22 ec73359_14636_1_130 ec73359_14636_1_463) (ec73359_14636_1_372 ec73359_14636_1_26 ec73359_14636_1_273 ec73359_14636_1_201 ec73359_14636_1_375) ec73359_14636_1_370))

private theorem ec73359_14636_1_528 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_14636_1_497 q p τ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_14636_1_23 q p))) ec73359_14636_1_304 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec73359_14636_1_497 q p τ) (ec73359_14636_1_23 q p) ec73359_14636_1_304 (ec73359_14636_1_526 q p τ)

private theorem ec73359_14636_1_529 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_14636_1_497 q p τ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 60) (ec73359_14636_1_23 q p))) (Nat.mul (nat_lit 60) ec73359_14636_1_307) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_499 q p τ (ec73359_14636_1_23 q p) ec73359_14636_1_307 (nat_lit 60) (ec73359_14636_1_498 q p τ ec73359_14636_1_175 (ec73359_14636_1_23 q p) (ec73359_14636_1_440 q p) (ec73359_14636_1_524 q p τ))

private theorem ec73359_14636_1_530 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11035981723380998668275417088) ec73359_14636_1_255 (ec73359_14636_1_493 q p τ) ec73359_14636_1_164 ec73359_14636_1_412 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_495 q p τ ec73359_14636_1_164 (ec73359_14636_1_67 q p) ec73359_14636_1_412 (ec73359_14636_1_525 q p τ)

private theorem ec73359_14636_1_531 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11035981723380998668275417088) ec73359_14636_1_255 (ec73359_14636_1_493 q p τ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_14636_1_67 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_14636_1_255 ec73359_14636_1_164) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_498 q p τ ec73359_14636_1_164 (ec73359_14636_1_67 q p) ec73359_14636_1_412 (ec73359_14636_1_525 q p τ)

private theorem ec73359_14636_1_532 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11035981723380998668275417088) ec73359_14636_1_255 (ec73359_14636_1_493 q p τ)) (ec73359_14636_1_67 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_14636_1_255 ec73359_14636_1_164) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_494 q p τ ec73359_14636_1_164 (ec73359_14636_1_67 q p) ec73359_14636_1_412 (ec73359_14636_1_525 q p τ)

private theorem ec73359_14636_1_533 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), @LE.le Real Real.instLE (ec73359_14636_1_14 τ) (ec73359_14636_1_369 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add ec73359_14636_1_365 ec73359_14636_1_316) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_505 q p τ (ec73359_14636_1_14 τ) (ec73359_14636_1_369 q p) ec73359_14636_1_365 ec73359_14636_1_316 (ec73359_14636_1_498 q p τ ec73359_14636_1_251 (ec73359_14636_1_14 τ) (ec73359_14636_1_492 q p) (ec73359_14636_1_496 q p τ)) (ec73359_14636_1_494 q p τ ec73359_14636_1_196 (ec73359_14636_1_369 q p) (ec73359_14636_1_460 q p) (ec73359_14636_1_522 q p τ))

private theorem ec73359_14636_1_534 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_14636_1_497 q p τ) (ec73359_14636_1_67 q p) ec73359_14636_1_300 → @Eq Real (ec73359_14636_1_67 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_14636_1_23 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add ec73359_14636_1_304 ec73359_14636_1_300) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_502 q p τ (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_14636_1_23 q p)) (ec73359_14636_1_67 q p) ec73359_14636_1_304 ec73359_14636_1_300 (ec73359_14636_1_528 q p τ)

private theorem ec73359_14636_1_535 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_14636_1_497 q p τ) (ec73359_14636_1_212 q p) ec73359_14636_1_343 → @Eq Real (ec73359_14636_1_212 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 60) (ec73359_14636_1_23 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add ec73359_14636_1_312 ec73359_14636_1_343) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_502 q p τ (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 60) (ec73359_14636_1_23 q p)) (ec73359_14636_1_212 q p) ec73359_14636_1_312 ec73359_14636_1_343 (ec73359_14636_1_529 q p τ)

private theorem ec73359_14636_1_536 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11035981723380998668275417088) ec73359_14636_1_255 (ec73359_14636_1_493 q p τ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_14636_1_21) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_14636_1_255 ec73359_14636_1_132) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_498 q p τ ec73359_14636_1_132 ec73359_14636_1_21 ec73359_14636_1_385 (ec73359_14636_1_530 q p τ)

private theorem ec73359_14636_1_537 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11035981723380998668275417088) ec73359_14636_1_255 (ec73359_14636_1_493 q p τ)) ec73359_14636_1_21 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_14636_1_255 ec73359_14636_1_132) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_494 q p τ ec73359_14636_1_132 ec73359_14636_1_21 ec73359_14636_1_385 (ec73359_14636_1_530 q p τ)

private theorem ec73359_14636_1_538 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11035981723380998668275417088) ec73359_14636_1_255 (ec73359_14636_1_493 q p τ) ec73359_14636_1_132 ec73359_14636_1_385 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_495 q p τ ec73359_14636_1_132 ec73359_14636_1_21 ec73359_14636_1_385 (ec73359_14636_1_530 q p τ)

private theorem ec73359_14636_1_539 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_14636_1_497 q p τ) (ec73359_14636_1_14 τ) ec73359_14636_1_364 → @LE.le Real Real.instLE (ec73359_14636_1_67 q p) (ec73359_14636_1_14 τ) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add ec73359_14636_1_298 ec73359_14636_1_364) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_505 q p τ (ec73359_14636_1_67 q p) (ec73359_14636_1_14 τ) ec73359_14636_1_298 ec73359_14636_1_364 (ec73359_14636_1_531 q p τ)

private theorem ec73359_14636_1_540 :
    @LE.le Real Real.instLE ec73359_14636_1_75 ec73359_14636_1_279 :=
  ec73359_14636_1_103 ec73359_14636_1_366 ec73359_14636_1_318 ec73359_14636_1_75 ec73359_14636_1_279 ec73359_14636_1_121 ec73359_14636_1_177 (ec73359_14636_1_379 ec73359_14636_1_45 ec73359_14636_1_105 (nat_lit 425) (ec73359_14636_1_372 (nat_lit 1) ec73359_14636_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956)) ec73359_14636_1_476)) (ec73359_14636_1_380 ec73359_14636_1_273 ec73359_14636_1_163 (nat_lit 32) (ec73359_14636_1_376 ec73359_14636_1_26 ec73359_14636_1_273 ec73359_14636_1_201 ec73359_14636_1_375)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false ec73359_14636_1_527

private theorem ec73359_14636_1_541 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_14636_1_497 q p τ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec73359_14636_1_21) (Nat.mul (nat_lit 256) ec73359_14636_1_296) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_503 q p τ ec73359_14636_1_21 ec73359_14636_1_296 (nat_lit 256) (ec73359_14636_1_537 q p τ)

private theorem ec73359_14636_1_542 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_14636_1_497 q p τ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec73359_14636_1_21)) (Nat.mul (nat_lit 4) ec73359_14636_1_297) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_499 q p τ ec73359_14636_1_21 ec73359_14636_1_297 (nat_lit 4) (ec73359_14636_1_536 q p τ)

private theorem ec73359_14636_1_543 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11035981723380998668275417088) ec73359_14636_1_255 (ec73359_14636_1_493 q p τ) ec73359_14636_1_94 ec73359_14636_1_357 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_495 q p τ ec73359_14636_1_94 ec73359_14636_1_19 ec73359_14636_1_357 (ec73359_14636_1_538 q p τ)

private theorem ec73359_14636_1_544 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11035981723380998668275417088) ec73359_14636_1_255 (ec73359_14636_1_493 q p τ)) ec73359_14636_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_14636_1_255 ec73359_14636_1_94) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_494 q p τ ec73359_14636_1_94 ec73359_14636_1_19 ec73359_14636_1_357 (ec73359_14636_1_538 q p τ)

private theorem ec73359_14636_1_545 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11035981723380998668275417088) ec73359_14636_1_255 (ec73359_14636_1_493 q p τ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_14636_1_19) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_14636_1_255 ec73359_14636_1_94) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_498 q p τ ec73359_14636_1_94 ec73359_14636_1_19 ec73359_14636_1_357 (ec73359_14636_1_538 q p τ)

private theorem ec73359_14636_1_546 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_377 q p) (Nat.add ec73359_14636_1_119 ec73359_14636_1_150) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_14636_1_386 q p ec73359_14636_1_75 ec73359_14636_1_279 ec73359_14636_1_119 ec73359_14636_1_150 (ec73359_14636_1_387 q p ec73359_14636_1_45 ec73359_14636_1_91 (nat_lit 425) (ec73359_14636_1_381 q p (nat_lit 1) ec73359_14636_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956)) (ec73359_14636_1_481 q p))) (ec73359_14636_1_384 q p ec73359_14636_1_273 ec73359_14636_1_133 (nat_lit 32) (ec73359_14636_1_382 q p ec73359_14636_1_5 ec73359_14636_1_273 ec73359_14636_1_130 (ec73359_14636_1_464 q p))) ec73359_14636_1_540

private theorem ec73359_14636_1_547 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_377 q p) ec73359_14636_1_236 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_377 q p) (Nat.add ec73359_14636_1_221 ec73359_14636_1_236) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec73359_14636_1_377 q p) ec73359_14636_1_221 ec73359_14636_1_236 Bool.false Bool.false (ec73359_14636_1_546 q p)

private theorem ec73359_14636_1_548 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11035981723380998668275417088) ec73359_14636_1_255 (ec73359_14636_1_493 q p τ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_14636_1_207) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_14636_1_255 ec73359_14636_1_52) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_498 q p τ ec73359_14636_1_52 ec73359_14636_1_207 ec73359_14636_1_249 (ec73359_14636_1_543 q p τ)

private theorem ec73359_14636_1_549 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11035981723380998668275417088) ec73359_14636_1_255 (ec73359_14636_1_493 q p τ)) ec73359_14636_1_207 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_14636_1_255 ec73359_14636_1_52) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_494 q p τ ec73359_14636_1_52 ec73359_14636_1_207 ec73359_14636_1_249 (ec73359_14636_1_543 q p τ)

private theorem ec73359_14636_1_550 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11035981723380998668275417088) ec73359_14636_1_255 (ec73359_14636_1_493 q p τ) ec73359_14636_1_52 ec73359_14636_1_249 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_495 q p τ ec73359_14636_1_52 ec73359_14636_1_207 ec73359_14636_1_249 (ec73359_14636_1_543 q p τ)

private theorem ec73359_14636_1_551 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_14636_1_497 q p τ) ec73359_14636_1_19 ec73359_14636_1_292 → @Eq Real ec73359_14636_1_19 ec73359_14636_1_48 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add ec73359_14636_1_301 ec73359_14636_1_292) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_502 q p τ ec73359_14636_1_48 ec73359_14636_1_19 ec73359_14636_1_301 ec73359_14636_1_292 (ec73359_14636_1_542 q p τ)

private theorem ec73359_14636_1_552 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), @LE.le Real Real.instLE (ec73359_14636_1_67 q p) (ec73359_14636_1_14 τ) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add ec73359_14636_1_298 ec73359_14636_1_364) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_539 q p τ (ec73359_14636_1_494 q p τ ec73359_14636_1_251 (ec73359_14636_1_14 τ) (ec73359_14636_1_492 q p) (ec73359_14636_1_496 q p τ))

private theorem ec73359_14636_1_553 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11035981723380998668275417088) ec73359_14636_1_255 (ec73359_14636_1_493 q p τ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_14636_1_20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_14636_1_255 ec73359_14636_1_31) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_498 q p τ ec73359_14636_1_31 ec73359_14636_1_20 ec73359_14636_1_203 (ec73359_14636_1_550 q p τ)

private theorem ec73359_14636_1_554 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11035981723380998668275417088) ec73359_14636_1_255 (ec73359_14636_1_493 q p τ)) ec73359_14636_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_14636_1_255 ec73359_14636_1_31) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_494 q p τ ec73359_14636_1_31 ec73359_14636_1_20 ec73359_14636_1_203 (ec73359_14636_1_550 q p τ)

private theorem ec73359_14636_1_555 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11035981723380998668275417088) ec73359_14636_1_255 (ec73359_14636_1_493 q p τ) ec73359_14636_1_31 ec73359_14636_1_203 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_495 q p τ ec73359_14636_1_31 ec73359_14636_1_20 ec73359_14636_1_203 (ec73359_14636_1_550 q p τ)

private theorem ec73359_14636_1_556 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), @Eq Real (ec73359_14636_1_223 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_14636_1_212 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add ec73359_14636_1_325 ec73359_14636_1_352) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_506 q p τ (ec73359_14636_1_223 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_14636_1_212 q p)) ec73359_14636_1_325 ec73359_14636_1_352 (ec73359_14636_1_498 q p τ ec73359_14636_1_206 (ec73359_14636_1_223 q p) (ec73359_14636_1_475 q p) (ec73359_14636_1_521 q p τ)) (ec73359_14636_1_498 q p τ ec73359_14636_1_226 (ec73359_14636_1_212 q p) (ec73359_14636_1_484 q p) (ec73359_14636_1_519 q p τ))

private theorem ec73359_14636_1_557 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add ec73359_14636_1_325 ec73359_14636_1_352) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_556 q p τ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec73359_14636_1_205 q p)).1

private theorem ec73359_14636_1_558 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_14636_1_497 q p τ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec73359_14636_1_207)) (Nat.mul (nat_lit 594) ec73359_14636_1_291) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_499 q p τ ec73359_14636_1_207 ec73359_14636_1_291 (nat_lit 594) (ec73359_14636_1_548 q p τ)

private theorem ec73359_14636_1_559 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_14636_1_497 q p τ) ec73359_14636_1_20 ec73359_14636_1_277 → @Eq Real ec73359_14636_1_20 ec73359_14636_1_207 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add ec73359_14636_1_291 ec73359_14636_1_277) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_502 q p τ ec73359_14636_1_207 ec73359_14636_1_20 ec73359_14636_1_291 ec73359_14636_1_277 (ec73359_14636_1_548 q p τ)

private theorem ec73359_14636_1_560 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), @LE.le Real Real.instLE ec73359_14636_1_273 (ec73359_14636_1_23 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add ec73359_14636_1_361 ec73359_14636_1_304) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_505 q p τ ec73359_14636_1_273 (ec73359_14636_1_23 q p) ec73359_14636_1_361 ec73359_14636_1_304 (ec73359_14636_1_498 q p τ ec73359_14636_1_239 ec73359_14636_1_273 (ec73359_14636_1_490 q p) (ec73359_14636_1_517 q p τ)) (ec73359_14636_1_526 q p τ)

private theorem ec73359_14636_1_561 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11035981723380998668275417088) ec73359_14636_1_255 (ec73359_14636_1_493 q p τ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_14636_1_22) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_14636_1_255 ec73359_14636_1_15) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_498 q p τ ec73359_14636_1_15 ec73359_14636_1_22 ec73359_14636_1_117 (ec73359_14636_1_555 q p τ)

private theorem ec73359_14636_1_562 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11035981723380998668275417088) ec73359_14636_1_255 (ec73359_14636_1_493 q p τ)) ec73359_14636_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_14636_1_255 ec73359_14636_1_15) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_494 q p τ ec73359_14636_1_15 ec73359_14636_1_22 ec73359_14636_1_117 (ec73359_14636_1_555 q p τ)

private theorem ec73359_14636_1_563 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11035981723380998668275417088) ec73359_14636_1_255 (ec73359_14636_1_493 q p τ) ec73359_14636_1_15 ec73359_14636_1_117 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_495 q p τ ec73359_14636_1_15 ec73359_14636_1_22 ec73359_14636_1_117 (ec73359_14636_1_555 q p τ)

private theorem ec73359_14636_1_564 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_14636_1_497 q p τ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec73359_14636_1_20)) (Nat.mul (nat_lit 4) ec73359_14636_1_275) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_499 q p τ ec73359_14636_1_20 ec73359_14636_1_275 (nat_lit 4) (ec73359_14636_1_553 q p τ)

private theorem ec73359_14636_1_565 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.mul (Nat.succ (nat_lit 1208925819614629174706175)) ec73359_14636_1_437) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_507 q p τ ec73359_14636_1_437 Bool.false (nat_lit 1208925819614629174706175) (ec73359_14636_1_557 q p τ)

private theorem ec73359_14636_1_566 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_14636_1_497 q p τ) ec73359_14636_1_40 ec73359_14636_1_299 → @LE.le Real Real.instLE ec73359_14636_1_217 ec73359_14636_1_40 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add ec73359_14636_1_293 ec73359_14636_1_299) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_505 q p τ ec73359_14636_1_217 ec73359_14636_1_40 ec73359_14636_1_293 ec73359_14636_1_299 (ec73359_14636_1_558 q p τ)

private theorem ec73359_14636_1_567 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_14636_1_497 q p τ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_14636_1_223 q p) (ec73359_14636_1_274 q p)) (Nat.add ec73359_14636_1_323 ec73359_14636_1_334) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_500 q p τ (ec73359_14636_1_223 q p) (ec73359_14636_1_274 q p) ec73359_14636_1_323 ec73359_14636_1_334 (ec73359_14636_1_494 q p τ ec73359_14636_1_206 (ec73359_14636_1_223 q p) (ec73359_14636_1_475 q p) (ec73359_14636_1_521 q p τ)) (ec73359_14636_1_494 q p τ ec73359_14636_1_216 (ec73359_14636_1_274 q p) (ec73359_14636_1_480 q p) (ec73359_14636_1_520 q p τ))

private theorem ec73359_14636_1_568 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11035981723380998668275417088) ec73359_14636_1_255 (ec73359_14636_1_493 q p τ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_14636_1_45) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_14636_1_255 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_498 q p τ (nat_lit 1) ec73359_14636_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11035981723380998668275417088)) (ec73359_14636_1_563 q p τ)

private theorem ec73359_14636_1_569 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11035981723380998668275417088) ec73359_14636_1_255 (ec73359_14636_1_493 q p τ)) ec73359_14636_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_14636_1_255 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_494 q p τ (nat_lit 1) ec73359_14636_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11035981723380998668275417088)) (ec73359_14636_1_563 q p τ)

private theorem ec73359_14636_1_570 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_14636_1_497 q p τ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_14636_1_19) ec73359_14636_1_294 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_14636_1_497 q p τ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec73359_14636_1_43 ec73359_14636_1_19)) (Nat.add ec73359_14636_1_288 ec73359_14636_1_294) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec73359_14636_1_497 q p τ) ec73359_14636_1_43 ec73359_14636_1_19 ec73359_14636_1_288 ec73359_14636_1_294 (ec73359_14636_1_564 q p τ)

private theorem ec73359_14636_1_571 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_14636_1_497 q p τ) ec73359_14636_1_273 ec73359_14636_1_360 → @Eq Real ec73359_14636_1_273 ec73359_14636_1_22 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add ec73359_14636_1_270 ec73359_14636_1_360) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_502 q p τ ec73359_14636_1_22 ec73359_14636_1_273 ec73359_14636_1_270 ec73359_14636_1_360 (ec73359_14636_1_561 q p τ)

private theorem ec73359_14636_1_572 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) τ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add ec73359_14636_1_298 ec73359_14636_1_364) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) (ht : @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) τ) ↦ ec73359_14636_1_552 q p τ (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec73359_14636_1_42 q p) τ ht (ec73359_14636_1_515 q p))

private theorem ec73359_14636_1_573 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) ec73359_14636_1_451 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add ec73359_14636_1_441 ec73359_14636_1_451) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_501 q p τ ec73359_14636_1_441 ec73359_14636_1_451 Bool.false Bool.false (ec73359_14636_1_565 q p τ)

private theorem ec73359_14636_1_574 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_377 q p) (Nat.add ec73359_14636_1_221 ec73359_14636_1_236) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_14636_1_547 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec73359_14636_1_377 q p) ec73359_14636_1_224 Bool.false (nat_lit 31) (ec73359_14636_1_386 q p ec73359_14636_1_273 (ec73359_14636_1_23 q p) ec73359_14636_1_138 ec73359_14636_1_151 (ec73359_14636_1_381 q p ec73359_14636_1_5 ec73359_14636_1_273 ec73359_14636_1_130 (ec73359_14636_1_464 q p)) (ec73359_14636_1_382 q p ec73359_14636_1_26 (ec73359_14636_1_23 q p) ec73359_14636_1_317 (ec73359_14636_1_383 q p)) (ec73359_14636_1_514 q p)))

private theorem ec73359_14636_1_575 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add ec73359_14636_1_361 ec73359_14636_1_304) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_560 q p τ (ec73359_14636_1_514 q p)

private theorem ec73359_14636_1_576 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_14636_1_497 q p τ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec73359_14636_1_45) (Nat.mul (nat_lit 1048576) ec73359_14636_1_264) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_503 q p τ ec73359_14636_1_45 ec73359_14636_1_264 (nat_lit 1048576) (ec73359_14636_1_569 q p τ)

private theorem ec73359_14636_1_577 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_14636_1_497 q p τ) ec73359_14636_1_207 ec73359_14636_1_286 → @Eq Real ec73359_14636_1_207 ec73359_14636_1_45 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add ec73359_14636_1_259 ec73359_14636_1_286) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_502 q p τ ec73359_14636_1_45 ec73359_14636_1_207 ec73359_14636_1_259 ec73359_14636_1_286 (ec73359_14636_1_568 q p τ)

private theorem ec73359_14636_1_578 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_14636_1_497 q p τ) (ec73359_14636_1_215 q p) ec73359_14636_1_358 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_14636_1_497 q p τ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec73359_14636_1_45 (ec73359_14636_1_215 q p)) (Nat.add ec73359_14636_1_264 ec73359_14636_1_358) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_500 q p τ ec73359_14636_1_45 (ec73359_14636_1_215 q p) ec73359_14636_1_264 ec73359_14636_1_358 (ec73359_14636_1_569 q p τ)

private theorem ec73359_14636_1_579 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) τ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.mul (Nat.succ (nat_lit 1208925819614629174706175)) ec73359_14636_1_434) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) (ht : @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) τ) ↦ ec73359_14636_1_507 q p τ ec73359_14636_1_434 Bool.false (nat_lit 1208925819614629174706175) (ec73359_14636_1_572 q p τ ht)

private theorem ec73359_14636_1_580 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73359_14636_1_45 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add (nat_lit 0) ec73359_14636_1_264) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_504 q p τ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73359_14636_1_45 (nat_lit 0) ec73359_14636_1_264 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec73359_14636_1_497 q p τ)) (ec73359_14636_1_569 q p τ)

private theorem ec73359_14636_1_581 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add (nat_lit 0) ec73359_14636_1_264) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_580 q p τ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec73359_14636_1_582 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.mul (Nat.succ (nat_lit 71326623357263121307664383)) ec73359_14636_1_435) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_507 q p τ ec73359_14636_1_435 Bool.false (nat_lit 71326623357263121307664383) (ec73359_14636_1_575 q p τ)

private theorem ec73359_14636_1_583 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec73359_14636_1_75 (ec73359_14636_1_57 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_14636_1_103 (ec73359_14636_1_367 q p) ec73359_14636_1_318 ec73359_14636_1_75 (ec73359_14636_1_57 q p) ec73359_14636_1_121 ec73359_14636_1_177 (ec73359_14636_1_384 q p ec73359_14636_1_45 ec73359_14636_1_105 (nat_lit 425) (ec73359_14636_1_382 q p (nat_lit 1) ec73359_14636_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956)) (ec73359_14636_1_481 q p))) (ec73359_14636_1_387 q p (ec73359_14636_1_23 q p) ec73359_14636_1_163 (nat_lit 32) (ec73359_14636_1_381 q p ec73359_14636_1_26 (ec73359_14636_1_23 q p) ec73359_14636_1_317 (ec73359_14636_1_383 q p))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec73359_14636_1_574 q p)

private theorem ec73359_14636_1_584 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) τ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) ec73359_14636_1_443 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add ec73359_14636_1_438 ec73359_14636_1_443) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) (ht : @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) τ) ↦ ec73359_14636_1_501 q p τ ec73359_14636_1_438 ec73359_14636_1_443 Bool.false Bool.false (ec73359_14636_1_579 q p τ ht)

private theorem ec73359_14636_1_585 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), @Eq Real (ec73359_14636_1_212 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 60) (ec73359_14636_1_23 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add ec73359_14636_1_312 ec73359_14636_1_343) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_535 q p τ (ec73359_14636_1_494 q p τ ec73359_14636_1_226 (ec73359_14636_1_212 q p) (ec73359_14636_1_484 q p) (ec73359_14636_1_519 q p τ))

private theorem ec73359_14636_1_586 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add ec73359_14636_1_312 ec73359_14636_1_343) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_585 q p τ (ec73359_14636_1_24 q p ec73359_14636_1_32 (@Eq.refl Bool Bool.true)).2.2.1

private theorem ec73359_14636_1_587 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.mul (Nat.succ (nat_lit 927963884903072689362567166)) ec73359_14636_1_268) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_507 q p τ ec73359_14636_1_268 Bool.true (nat_lit 927963884903072689362567166) (ec73359_14636_1_581 q p τ)

private theorem ec73359_14636_1_588 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_345 q p) (Nat.add ec73359_14636_1_145 ec73359_14636_1_173) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec73359_14636_1_345 q p) ec73359_14636_1_75 (ec73359_14636_1_57 q p) ec73359_14636_1_145 ec73359_14636_1_173 (ec73359_14636_1_355 q p ec73359_14636_1_45 ec73359_14636_1_85 (nat_lit 425) (ec73359_14636_1_346 q p (nat_lit 1) ec73359_14636_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 82388)) (ec73359_14636_1_471 q p))) (ec73359_14636_1_354 q p (ec73359_14636_1_23 q p) ec73359_14636_1_160 (nat_lit 32) (ec73359_14636_1_349 q p ec73359_14636_1_25 (ec73359_14636_1_23 q p) (ec73359_14636_1_272 q p) (ec73359_14636_1_351 q p))) (ec73359_14636_1_583 q p)

private theorem ec73359_14636_1_589 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_345 q p) (Nat.mul (Nat.succ (nat_lit 44)) ec73359_14636_1_230) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_14636_1_356 q p ec73359_14636_1_230 Bool.false (nat_lit 44) (ec73359_14636_1_588 q p)

private theorem ec73359_14636_1_590 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_345 q p) ec73359_14636_1_245 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_345 q p) (Nat.add ec73359_14636_1_244 ec73359_14636_1_245) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec73359_14636_1_345 q p) ec73359_14636_1_244 ec73359_14636_1_245 Bool.false Bool.false (ec73359_14636_1_589 q p)

private theorem ec73359_14636_1_591 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.mul (Nat.succ (nat_lit 1208925819614629174706175)) ec73359_14636_1_432) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_507 q p τ ec73359_14636_1_432 Bool.false (nat_lit 1208925819614629174706175) (ec73359_14636_1_586 q p τ)

private theorem ec73359_14636_1_592 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_345 q p) (Nat.add ec73359_14636_1_244 ec73359_14636_1_245) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_14636_1_590 q p (ec73359_14636_1_356 q p ec73359_14636_1_228 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec73359_14636_1_345 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 45) (ec73359_14636_1_23 q p)) (ec73359_14636_1_210 q p) ec73359_14636_1_174 ec73359_14636_1_140 (ec73359_14636_1_355 q p (ec73359_14636_1_23 q p) ec73359_14636_1_154 (nat_lit 45) (ec73359_14636_1_346 q p ec73359_14636_1_25 (ec73359_14636_1_23 q p) (ec73359_14636_1_272 q p) (ec73359_14636_1_351 q p))) (ec73359_14636_1_349 q p ec73359_14636_1_2 (ec73359_14636_1_210 q p) ec73359_14636_1_134 (ec73359_14636_1_454 q p)) (ec73359_14636_1_170 q p).2.1))

private theorem ec73359_14636_1_593 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), @Eq Real ec73359_14636_1_273 ec73359_14636_1_22 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add ec73359_14636_1_270 ec73359_14636_1_360) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_571 q p τ (ec73359_14636_1_494 q p τ ec73359_14636_1_239 ec73359_14636_1_273 (ec73359_14636_1_490 q p) (ec73359_14636_1_517 q p τ))

private theorem ec73359_14636_1_594 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add ec73359_14636_1_270 ec73359_14636_1_360) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_593 q p τ ec73359_14636_1_370

private theorem ec73359_14636_1_595 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) ec73359_14636_1_430 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add ec73359_14636_1_436 ec73359_14636_1_430) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_501 q p τ ec73359_14636_1_436 ec73359_14636_1_430 Bool.false Bool.false (ec73359_14636_1_591 q p τ)

private theorem ec73359_14636_1_596 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.mul (Nat.succ (nat_lit 71326623357263121307664383)) ec73359_14636_1_429) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_507 q p τ ec73359_14636_1_429 Bool.false (nat_lit 71326623357263121307664383) (ec73359_14636_1_594 q p τ)

private theorem ec73359_14636_1_597 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec73359_14636_1_76 (ec73359_14636_1_218 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 82388) ec73359_14636_1_51 (ec73359_14636_1_309 q p) (Nat.add ec73359_14636_1_244 ec73359_14636_1_245) ec73359_14636_1_76 (ec73359_14636_1_218 q p) (Nat.mul (nat_lit 19125) ec73359_14636_1_92) (Nat.mul (nat_lit 32) ec73359_14636_1_141) (ec73359_14636_1_354 q p ec73359_14636_1_45 ec73359_14636_1_92 (nat_lit 19125) (ec73359_14636_1_349 q p (nat_lit 1) ec73359_14636_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 82388)) (ec73359_14636_1_471 q p))) (ec73359_14636_1_355 q p (ec73359_14636_1_210 q p) ec73359_14636_1_141 (nat_lit 32) (ec73359_14636_1_346 q p ec73359_14636_1_2 (ec73359_14636_1_210 q p) ec73359_14636_1_134 (ec73359_14636_1_454 q p))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec73359_14636_1_592 q p)

private theorem ec73359_14636_1_598 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_14636_1_497 q p τ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec73359_14636_1_45 (ec73359_14636_1_215 q p)) (Nat.add ec73359_14636_1_264 ec73359_14636_1_358) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_578 q p τ (ec73359_14636_1_494 q p τ ec73359_14636_1_231 (ec73359_14636_1_215 q p) (ec73359_14636_1_488 q p) (ec73359_14636_1_518 q p τ))

private theorem ec73359_14636_1_599 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_391 q p) (Nat.add ec73359_14636_1_114 ec73359_14636_1_176) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec73359_14636_1_391 q p) ec73359_14636_1_76 (ec73359_14636_1_218 q p) ec73359_14636_1_114 ec73359_14636_1_176 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec73359_14636_1_391 q p) ec73359_14636_1_45 ec73359_14636_1_93 (nat_lit 19125) (ec73359_14636_1_389 q p (nat_lit 1) ec73359_14636_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 76756)) (ec73359_14636_1_482 q p))) (ec73359_14636_1_395 q p (ec73359_14636_1_210 q p) ec73359_14636_1_152 (nat_lit 32) (ec73359_14636_1_392 q p ec73359_14636_1_30 (ec73359_14636_1_210 q p) (ec73359_14636_1_290 q p) (ec73359_14636_1_390 q p))) (ec73359_14636_1_597 q p)

private theorem ec73359_14636_1_600 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_391 q p) ec73359_14636_1_237 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_391 q p) (Nat.add ec73359_14636_1_233 ec73359_14636_1_237) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec73359_14636_1_391 q p) ec73359_14636_1_233 ec73359_14636_1_237 Bool.false Bool.false (ec73359_14636_1_599 q p)

private theorem ec73359_14636_1_601 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), @LT.lt Real Real.instLT (ec73359_14636_1_225 q p) ec73359_14636_1_45 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add ec73359_14636_1_362 ec73359_14636_1_264) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_504 q p τ (ec73359_14636_1_225 q p) ec73359_14636_1_45 ec73359_14636_1_362 ec73359_14636_1_264 (ec73359_14636_1_499 q p τ (ec73359_14636_1_215 q p) ec73359_14636_1_359 (nat_lit 18446744073709551616) (ec73359_14636_1_498 q p τ ec73359_14636_1_231 (ec73359_14636_1_215 q p) (ec73359_14636_1_488 q p) (ec73359_14636_1_518 q p τ))) (ec73359_14636_1_569 q p τ)

private theorem ec73359_14636_1_602 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_391 q p) (Nat.add ec73359_14636_1_233 ec73359_14636_1_237) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_14636_1_600 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec73359_14636_1_391 q p) ec73359_14636_1_222 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec73359_14636_1_391 q p) (ec73359_14636_1_227 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_14636_1_210 q p)) ec73359_14636_1_131 ec73359_14636_1_161 (ec73359_14636_1_389 q p ec73359_14636_1_4 (ec73359_14636_1_227 q p) ec73359_14636_1_115 (ec73359_14636_1_466 q p)) (ec73359_14636_1_389 q p ec73359_14636_1_30 (ec73359_14636_1_210 q p) (ec73359_14636_1_290 q p) (ec73359_14636_1_390 q p)) (ec73359_14636_1_211 q p).1))

private theorem ec73359_14636_1_603 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), @Eq Real (ec73359_14636_1_67 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_14636_1_23 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add ec73359_14636_1_304 ec73359_14636_1_300) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_534 q p τ (ec73359_14636_1_532 q p τ)

private theorem ec73359_14636_1_604 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add ec73359_14636_1_304 ec73359_14636_1_300) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_603 q p τ (ec73359_14636_1_29 q p).1

private theorem ec73359_14636_1_605 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (ec73359_14636_1_234 q p) ec73359_14636_1_88 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 76756) ec73359_14636_1_55 (ec73359_14636_1_371 q p) (Nat.add ec73359_14636_1_233 ec73359_14636_1_237) (ec73359_14636_1_234 q p) ec73359_14636_1_88 (Nat.mul (nat_lit 32) ec73359_14636_1_139) ec73359_14636_1_125 (ec73359_14636_1_395 q p (ec73359_14636_1_227 q p) ec73359_14636_1_139 (nat_lit 32) (ec73359_14636_1_392 q p ec73359_14636_1_4 (ec73359_14636_1_227 q p) ec73359_14636_1_115 (ec73359_14636_1_466 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec73359_14636_1_391 q p) ec73359_14636_1_76 ec73359_14636_1_125 (ec73359_14636_1_395 q p ec73359_14636_1_45 ec73359_14636_1_87 (nat_lit 19125) (ec73359_14636_1_392 q p (nat_lit 1) ec73359_14636_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 76756)) (ec73359_14636_1_482 q p)))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec73359_14636_1_602 q p)

private theorem ec73359_14636_1_606 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.mul (Nat.succ (nat_lit 1208925819614629174706175)) ec73359_14636_1_417) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_507 q p τ ec73359_14636_1_417 Bool.false (nat_lit 1208925819614629174706175) (ec73359_14636_1_604 q p τ)

private theorem ec73359_14636_1_607 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_420 q p) (Nat.add ec73359_14636_1_199 ec73359_14636_1_159) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_14636_1_426 q p (ec73359_14636_1_234 q p) ec73359_14636_1_88 ec73359_14636_1_199 ec73359_14636_1_159 (ec73359_14636_1_424 q p (ec73359_14636_1_227 q p) ec73359_14636_1_192 (nat_lit 32) (ec73359_14636_1_418 q p ec73359_14636_1_60 (ec73359_14636_1_227 q p) ec73359_14636_1_313 (ec73359_14636_1_415 q p))) (ec73359_14636_1_424 q p ec73359_14636_1_45 ec73359_14636_1_124 (nat_lit 19125) (ec73359_14636_1_418 q p (nat_lit 1) ec73359_14636_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 84948)) (ec73359_14636_1_491 q p))) (ec73359_14636_1_605 q p)

private theorem ec73359_14636_1_608 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_420 q p) ec73359_14636_1_242 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_420 q p) (Nat.add ec73359_14636_1_256 ec73359_14636_1_242) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_14636_1_422 q p ec73359_14636_1_256 ec73359_14636_1_242 Bool.false Bool.false (ec73359_14636_1_607 q p)

private theorem ec73359_14636_1_609 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), @Eq Real (ec73359_14636_1_369 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_14636_1_223 q p) (ec73359_14636_1_274 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add ec73359_14636_1_315 ec73359_14636_1_433) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_506 q p τ (ec73359_14636_1_369 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_14636_1_223 q p) (ec73359_14636_1_274 q p)) ec73359_14636_1_315 ec73359_14636_1_433 (ec73359_14636_1_498 q p τ ec73359_14636_1_196 (ec73359_14636_1_369 q p) (ec73359_14636_1_460 q p) (ec73359_14636_1_522 q p τ)) (ec73359_14636_1_567 q p τ)

private theorem ec73359_14636_1_610 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), @Eq Real ec73359_14636_1_19 ec73359_14636_1_48 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add ec73359_14636_1_301 ec73359_14636_1_292) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_551 q p τ (ec73359_14636_1_544 q p τ)

private theorem ec73359_14636_1_611 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add ec73359_14636_1_301 ec73359_14636_1_292) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_610 q p τ ec73359_14636_1_66

private theorem ec73359_14636_1_612 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_420 q p) (Nat.add ec73359_14636_1_256 ec73359_14636_1_242) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_14636_1_608 q p (ec73359_14636_1_423 q p ec73359_14636_1_232 Bool.false (nat_lit 2047) (ec73359_14636_1_426 q p ec73359_14636_1_207 ec73359_14636_1_45 ec73359_14636_1_179 ec73359_14636_1_144 (ec73359_14636_1_418 q p ec73359_14636_1_28 ec73359_14636_1_207 ec73359_14636_1_219 (ec73359_14636_1_474 q p)) (ec73359_14636_1_508 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec73359_14636_1_207 ec73359_14636_1_45 ec73359_14636_1_253)))

private theorem ec73359_14636_1_613 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_14636_1_497 q p τ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_14636_1_266 q p) ec73359_14636_1_63) (Nat.add ec73359_14636_1_310 ec73359_14636_1_267) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_500 q p τ (ec73359_14636_1_266 q p) ec73359_14636_1_63 ec73359_14636_1_310 ec73359_14636_1_267 (ec73359_14636_1_494 q p τ ec73359_14636_1_190 (ec73359_14636_1_266 q p) (ec73359_14636_1_447 q p) (ec73359_14636_1_523 q p τ)) (ec73359_14636_1_576 q p τ)

private theorem ec73359_14636_1_614 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_420 q p) ec73359_14636_1_262 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_420 q p) (Nat.add ec73359_14636_1_363 ec73359_14636_1_262) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_14636_1_422 q p ec73359_14636_1_363 ec73359_14636_1_262 Bool.false Bool.true (ec73359_14636_1_612 q p)

private theorem ec73359_14636_1_615 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.mul (Nat.succ (nat_lit 71326623357263121307664383)) ec73359_14636_1_406) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_507 q p τ ec73359_14636_1_406 Bool.false (nat_lit 71326623357263121307664383) (ec73359_14636_1_611 q p τ)

private theorem ec73359_14636_1_616 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), @LE.le Real Real.instLE ec73359_14636_1_217 ec73359_14636_1_40 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add ec73359_14636_1_293 ec73359_14636_1_299) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_566 q p τ (ec73359_14636_1_541 q p τ)

private theorem ec73359_14636_1_617 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add ec73359_14636_1_293 ec73359_14636_1_299) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_616 q p τ ec73359_14636_1_149

private theorem ec73359_14636_1_618 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) ec73359_14636_1_439 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add ec73359_14636_1_413 ec73359_14636_1_439) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_501 q p τ ec73359_14636_1_413 ec73359_14636_1_439 Bool.false Bool.false (ec73359_14636_1_615 q p τ)

private theorem ec73359_14636_1_619 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_14636_1_497 q p τ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec73359_14636_1_43 ec73359_14636_1_19)) (Nat.add ec73359_14636_1_288 ec73359_14636_1_294) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_570 q p τ (ec73359_14636_1_545 q p τ)

private theorem ec73359_14636_1_620 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), @Eq Real ec73359_14636_1_20 ec73359_14636_1_207 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add ec73359_14636_1_291 ec73359_14636_1_277) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_559 q p τ (ec73359_14636_1_554 q p τ)

private theorem ec73359_14636_1_621 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add ec73359_14636_1_291 ec73359_14636_1_277) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_620 q p τ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

private theorem ec73359_14636_1_622 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.mul (Nat.succ (nat_lit 1114478489957236270432255)) ec73359_14636_1_409) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_507 q p τ ec73359_14636_1_409 Bool.false (nat_lit 1114478489957236270432255) (ec73359_14636_1_617 q p τ)

private theorem ec73359_14636_1_623 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_420 q p) (Nat.add ec73359_14636_1_363 ec73359_14636_1_262) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_14636_1_614 q p (ec73359_14636_1_422 q p ec73359_14636_1_194 ec73359_14636_1_186 Bool.false Bool.true (ec73359_14636_1_423 q p ec73359_14636_1_180 Bool.false (nat_lit 31) (ec73359_14636_1_426 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73359_14636_1_80 (nat_lit 0) ec73359_14636_1_157 (ec73359_14636_1_425 q p) (ec73359_14636_1_421 q p ec73359_14636_1_13 ec73359_14636_1_80 ec73359_14636_1_126 (ec73359_14636_1_487 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec73359_14636_1_80 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.true)))) (ec73359_14636_1_423 q p ec73359_14636_1_165 Bool.true (nat_lit 17076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec73359_14636_1_420 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73359_14636_1_45 (nat_lit 0) ec73359_14636_1_144 (ec73359_14636_1_425 q p) (ec73359_14636_1_508 q p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))

private theorem ec73359_14636_1_624 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.mul (Nat.succ (nat_lit 285306493429052485230657535)) ec73359_14636_1_396) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_507 q p τ ec73359_14636_1_396 Bool.false (nat_lit 285306493429052485230657535) (ec73359_14636_1_621 q p τ)

private theorem ec73359_14636_1_625 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73359_14636_1_497 q p τ) ec73359_14636_1_22 ec73359_14636_1_271 → @Eq Real ec73359_14636_1_22 ec73359_14636_1_135 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add ec73359_14636_1_399 ec73359_14636_1_271) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_502 q p τ ec73359_14636_1_135 ec73359_14636_1_22 ec73359_14636_1_399 ec73359_14636_1_271 (ec73359_14636_1_619 q p τ)

private theorem ec73359_14636_1_626 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) ec73359_14636_1_281 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add ec73359_14636_1_414 ec73359_14636_1_281) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_501 q p τ ec73359_14636_1_414 ec73359_14636_1_281 Bool.false Bool.true (ec73359_14636_1_622 q p τ)

private theorem ec73359_14636_1_627 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), @Eq Real ec73359_14636_1_207 ec73359_14636_1_45 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add ec73359_14636_1_259 ec73359_14636_1_286) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_577 q p τ (ec73359_14636_1_549 q p τ)

private theorem ec73359_14636_1_628 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add ec73359_14636_1_259 ec73359_14636_1_286) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_627 q p τ ec73359_14636_1_253

private theorem ec73359_14636_1_629 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.mul (Nat.succ (nat_lit 947306716463650829867417599)) ec73359_14636_1_388) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_507 q p τ ec73359_14636_1_388 Bool.false (nat_lit 947306716463650829867417599) (ec73359_14636_1_628 q p τ)

private theorem ec73359_14636_1_630 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (ec73359_14636_1_305 q p) ec73359_14636_1_80 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 84948) ec73359_14636_1_102 (ec73359_14636_1_400 q p) (Nat.add ec73359_14636_1_363 ec73359_14636_1_262) (ec73359_14636_1_305 q p) ec73359_14636_1_80 (Nat.add ec73359_14636_1_188 ec73359_14636_1_187) (ec73359_14636_1_111 ec73359_14636_1_13) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec73359_14636_1_420 q p) (ec73359_14636_1_227 q p) ec73359_14636_1_214 ec73359_14636_1_188 ec73359_14636_1_187 (ec73359_14636_1_421 q p ec73359_14636_1_60 (ec73359_14636_1_227 q p) ec73359_14636_1_313 (ec73359_14636_1_415 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec73359_14636_1_420 q p) ec73359_14636_1_207 ec73359_14636_1_184 (nat_lit 64) (ec73359_14636_1_421 q p ec73359_14636_1_28 ec73359_14636_1_207 ec73359_14636_1_219 (ec73359_14636_1_474 q p)))) (ec73359_14636_1_418 q p ec73359_14636_1_13 ec73359_14636_1_80 ec73359_14636_1_126 (ec73359_14636_1_487 q p)) (nat_lit 31) (@Eq.refl Bool Bool.true) (ec73359_14636_1_623 q p)

private theorem ec73359_14636_1_631 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le ec73359_14636_1_45 (ec73359_14636_1_225 q p) → False :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le ec73359_14636_1_45 (ec73359_14636_1_225 q p)) ec73359_14636_1_80 (ec73359_14636_1_305 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.true Bool.false Bool.false (nat_lit 0) (nat_lit 64) ec73359_14636_1_45 (ec73359_14636_1_215 q p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule) (ec73359_14636_1_630 q p)

private theorem ec73359_14636_1_632 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (ec73359_14636_1_225 q p) ec73359_14636_1_45 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe ec73359_14636_1_45 (ec73359_14636_1_225 q p) (ec73359_14636_1_631 q p)

private theorem ec73359_14636_1_633 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), @Eq Real (ec73359_14636_1_266 q p) (ec73359_14636_1_247 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add ec73359_14636_1_311 ec73359_14636_1_416) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_506 q p τ (ec73359_14636_1_266 q p) (ec73359_14636_1_247 q p) ec73359_14636_1_311 ec73359_14636_1_416 (ec73359_14636_1_498 q p τ ec73359_14636_1_190 (ec73359_14636_1_266 q p) (ec73359_14636_1_447 q p) (ec73359_14636_1_523 q p τ)) (ec73359_14636_1_598 q p τ)

private theorem ec73359_14636_1_634 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add ec73359_14636_1_311 ec73359_14636_1_416) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_633 q p τ (ec73359_14636_1_246 q p)

private theorem ec73359_14636_1_635 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) ec73359_14636_1_428 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add ec73359_14636_1_394 ec73359_14636_1_428) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_501 q p τ ec73359_14636_1_394 ec73359_14636_1_428 Bool.false Bool.false (ec73359_14636_1_629 q p τ)

private theorem ec73359_14636_1_636 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.mul (Nat.succ (nat_lit 18446744073709551615)) ec73359_14636_1_448) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_507 q p τ ec73359_14636_1_448 Bool.false (nat_lit 18446744073709551615) (ec73359_14636_1_634 q p τ)

private theorem ec73359_14636_1_637 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec73359_14636_1_274 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_14636_1_266 q p) ec73359_14636_1_63) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add ec73359_14636_1_341 ec73359_14636_1_402) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_504 q p τ (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec73359_14636_1_274 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_14636_1_266 q p) ec73359_14636_1_63) ec73359_14636_1_341 ec73359_14636_1_402 (ec73359_14636_1_499 q p τ (ec73359_14636_1_274 q p) ec73359_14636_1_333 (nat_lit 65536) (ec73359_14636_1_498 q p τ ec73359_14636_1_216 (ec73359_14636_1_274 q p) (ec73359_14636_1_480 q p) (ec73359_14636_1_520 q p τ))) (ec73359_14636_1_613 q p τ)

private theorem ec73359_14636_1_638 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add ec73359_14636_1_436 ec73359_14636_1_430) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_595 q p τ (ec73359_14636_1_596 q p τ)

private theorem ec73359_14636_1_639 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add ec73359_14636_1_341 ec73359_14636_1_402) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_637 q p τ ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.true (ec73359_14636_1_266 q p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73359_14636_1_266 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec73359_14636_1_50 (ec73359_14636_1_397 q p) (Nat.add ec73359_14636_1_112 ec73359_14636_1_306) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73359_14636_1_266 q p) (nat_lit 0) (ec73359_14636_1_79 ec73359_14636_1_27) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec73359_14636_1_407 q p)) (ec73359_14636_1_403 q p ec73359_14636_1_27 (ec73359_14636_1_266 q p) (ec73359_14636_1_276 q p) (ec73359_14636_1_404 q p)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec73359_14636_1_410 q p ec73359_14636_1_112 ec73359_14636_1_306 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec73359_14636_1_407 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73359_14636_1_45 (nat_lit 0) ec73359_14636_1_98 (ec73359_14636_1_411 q p) (ec73359_14636_1_405 q p (nat_lit 1) ec73359_14636_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec73359_14636_1_483 q p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule) (ec73359_14636_1_410 q p ec73359_14636_1_167 ec73359_14636_1_260 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec73359_14636_1_407 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73359_14636_1_215 q p) (nat_lit 0) ec73359_14636_1_142 (ec73359_14636_1_411 q p) (ec73359_14636_1_405 q p ec73359_14636_1_1 (ec73359_14636_1_215 q p) ec73359_14636_1_129 (ec73359_14636_1_472 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73359_14636_1_215 q p) ((ec73359_14636_1_211 q p).2.1 ((ec73359_14636_1_170 q p).1 (ec73359_14636_1_513 q p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec73359_14636_1_407 q p) (ec73359_14636_1_247 q p) (ec73359_14636_1_266 q p) ec73359_14636_1_209 ec73359_14636_1_169 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec73359_14636_1_407 q p) ec73359_14636_1_45 (ec73359_14636_1_215 q p) ec73359_14636_1_96 ec73359_14636_1_116 (ec73359_14636_1_403 q p (nat_lit 1) ec73359_14636_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec73359_14636_1_483 q p)) (ec73359_14636_1_403 q p ec73359_14636_1_1 (ec73359_14636_1_215 q p) ec73359_14636_1_129 (ec73359_14636_1_472 q p))) (ec73359_14636_1_405 q p ec73359_14636_1_27 (ec73359_14636_1_266 q p) (ec73359_14636_1_276 q p) (ec73359_14636_1_404 q p)) (ec73359_14636_1_246 q p)))))))

private theorem ec73359_14636_1_640 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.mul (Nat.succ (nat_lit 18446744073709551615)) ec73359_14636_1_449) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_507 q p τ ec73359_14636_1_449 Bool.true (nat_lit 18446744073709551615) (ec73359_14636_1_639 q p τ)

private theorem ec73359_14636_1_641 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) ec73359_14636_1_427 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add ec73359_14636_1_452 ec73359_14636_1_427) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_501 q p τ ec73359_14636_1_452 ec73359_14636_1_427 Bool.true Bool.true (ec73359_14636_1_640 q p τ)

private theorem ec73359_14636_1_642 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), @Eq Real ec73359_14636_1_22 ec73359_14636_1_135 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add ec73359_14636_1_399 ec73359_14636_1_271) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_625 q p τ (ec73359_14636_1_562 q p τ)

private theorem ec73359_14636_1_643 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add ec73359_14636_1_399 ec73359_14636_1_271) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_642 q p τ ec73359_14636_1_148

private theorem ec73359_14636_1_644 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.mul (Nat.succ (nat_lit 71326623357263121307664383)) ec73359_14636_1_444) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_507 q p τ ec73359_14636_1_444 Bool.false (nat_lit 71326623357263121307664383) (ec73359_14636_1_643 q p τ)

private theorem ec73359_14636_1_645 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add ec73359_14636_1_413 ec73359_14636_1_439) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_618 q p τ (ec73359_14636_1_582 q p τ)

private theorem ec73359_14636_1_646 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) ec73359_14636_1_398 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add ec73359_14636_1_445 ec73359_14636_1_398) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_501 q p τ ec73359_14636_1_445 ec73359_14636_1_398 Bool.false Bool.false (ec73359_14636_1_644 q p τ)

private theorem ec73359_14636_1_647 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add ec73359_14636_1_414 ec73359_14636_1_281) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_626 q p τ (ec73359_14636_1_587 q p τ)

private theorem ec73359_14636_1_648 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) ec73359_14636_1_459 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add ec73359_14636_1_446 ec73359_14636_1_459) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_501 q p τ ec73359_14636_1_446 ec73359_14636_1_459 Bool.true Bool.false (ec73359_14636_1_647 q p τ)

private theorem ec73359_14636_1_649 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add ec73359_14636_1_441 ec73359_14636_1_451) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_573 q p τ (ec73359_14636_1_636 q p τ)

private theorem ec73359_14636_1_650 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) ec73359_14636_1_465 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add ec73359_14636_1_473 ec73359_14636_1_465) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_501 q p τ ec73359_14636_1_473 ec73359_14636_1_465 Bool.false Bool.false (ec73359_14636_1_649 q p τ)

private theorem ec73359_14636_1_651 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add ec73359_14636_1_362 ec73359_14636_1_264) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_601 q p τ (ec73359_14636_1_632 q p)

private theorem ec73359_14636_1_652 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add ec73359_14636_1_394 ec73359_14636_1_428) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_635 q p τ (ec73359_14636_1_606 q p τ)

private theorem ec73359_14636_1_653 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add ec73359_14636_1_445 ec73359_14636_1_398) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_646 q p τ (ec73359_14636_1_624 q p τ)

private theorem ec73359_14636_1_654 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) ec73359_14636_1_461 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add ec73359_14636_1_462 ec73359_14636_1_461) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_501 q p τ ec73359_14636_1_462 ec73359_14636_1_461 Bool.false Bool.false (ec73359_14636_1_653 q p τ)

private theorem ec73359_14636_1_655 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add ec73359_14636_1_473 ec73359_14636_1_465) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_650 q p τ (ec73359_14636_1_638 q p τ)

private theorem ec73359_14636_1_656 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add ec73359_14636_1_452 ec73359_14636_1_427) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_641 q p τ (ec73359_14636_1_651 q p τ)

private theorem ec73359_14636_1_657 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add ec73359_14636_1_446 ec73359_14636_1_459) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_648 q p τ (ec73359_14636_1_652 q p τ)

private theorem ec73359_14636_1_658 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) ec73359_14636_1_489 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add ec73359_14636_1_479 ec73359_14636_1_489) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_501 q p τ ec73359_14636_1_479 ec73359_14636_1_489 Bool.true Bool.false (ec73359_14636_1_657 q p τ)

private theorem ec73359_14636_1_659 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add ec73359_14636_1_462 ec73359_14636_1_461) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_654 q p τ (ec73359_14636_1_645 q p τ)

private theorem ec73359_14636_1_660 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) ec73359_14636_1_509 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add ec73359_14636_1_485 ec73359_14636_1_509) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_501 q p τ ec73359_14636_1_485 ec73359_14636_1_509 Bool.false Bool.true (ec73359_14636_1_659 q p τ)

private theorem ec73359_14636_1_661 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add ec73359_14636_1_479 ec73359_14636_1_489) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_658 q p τ (ec73359_14636_1_655 q p τ)

private theorem ec73359_14636_1_662 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) ec73359_14636_1_511 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add ec73359_14636_1_510 ec73359_14636_1_511) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_501 q p τ ec73359_14636_1_510 ec73359_14636_1_511 Bool.true Bool.true (ec73359_14636_1_661 q p τ)

private theorem ec73359_14636_1_664 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_501 q p τ

private theorem ec73359_14636_1_665 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73359_14636_1_497 q p τ) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ ec73359_14636_1_507 q p τ

private theorem ec73359_14636_1_666 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) τ → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero τ :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) (ht : @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) τ) ↦ ec73359_14636_1_516 q p τ ht

private theorem ec73359_14636_1_667 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), Not (@LT.lt Real Real.instLT (ec73359_14636_1_368 q p) τ) → @LE.le Real Real.instLE τ (ec73359_14636_1_663 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) (h : Not (@LT.lt Real Real.instLT (ec73359_14636_1_368 q p) τ)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLt (ec73359_14636_1_663 q p) τ h

private theorem ec73359_14636_1_668 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real), @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) τ → Not (@LT.lt Real Real.instLT (ec73359_14636_1_368 q p) τ) → False :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) (ht : @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p)) τ) (h : Not (@LT.lt Real Real.instLT (ec73359_14636_1_368 q p) τ)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 11035981723380998668275417088) ec73359_14636_1_255 (ec73359_14636_1_493 q p τ) (Nat.add ec73359_14636_1_510 ec73359_14636_1_511) (ec73359_14636_1_662 q p τ (ec73359_14636_1_660 q p τ (ec73359_14636_1_664 q p τ ec73359_14636_1_468 ec73359_14636_1_486 Bool.false Bool.true (ec73359_14636_1_584 q p τ ht (ec73359_14636_1_665 q p τ ec73359_14636_1_442 Bool.false (nat_lit 1208925819614629174706175) (ec73359_14636_1_533 q p τ (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true τ (ec73359_14636_1_663 q p) (ec73359_14636_1_667 q p τ h) (ec73359_14636_1_666 q p τ ht))))) (ec73359_14636_1_664 q p τ ec73359_14636_1_458 ec73359_14636_1_470 Bool.false Bool.true (ec73359_14636_1_665 q p τ ec73359_14636_1_456 Bool.false (nat_lit 1208925819614629174706175) (ec73359_14636_1_609 q p τ ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec73359_14636_1_213 q p) (ec73359_14636_1_266 q p)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero τ (ec73359_14636_1_663 q p) (ec73359_14636_1_666 q p τ ht) (ec73359_14636_1_667 q p τ h))))) (ec73359_14636_1_656 q p τ))))) (@Eq.refl Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma price_secant_q846_oai (hB : 1000 * (q : ℝ) ^ 2 ≤ p.B)
    {τ : ℝ} (ht : p.B⁻¹ ≤ τ) (ht' : τ ≤ 1)
    {E : ℝ → ℝ} (hc : ConvexOn ℝ (Set.Ioi 0) E)
    {n : ℕ} {read : ℝ}
    (hu : E p.c ≤ n * charge p)
    (hl : n * (Real.log q * coneIntegral - (p.B ^ 110)⁻¹) ≤
      E (p.c * (1 + p.sigma)) + n * finish p)
    (he : E τ ≤ read + n * charge p) :
    n * (τ * apertureMass * Real.log q - p.B⁻¹) ≤ read := by
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hb : p.c < p.c * (1 + p.sigma) := lt_mul_of_one_lt_right p.c_pos
    (lt_add_of_pos_right _ p.sigma_pos)
  have hbt : p.c * (1 + p.sigma) < τ := by exact (@Classical.byContradiction (@LT.lt Real Real.instLT (ec73359_14636_1_368 q p) τ) (ec73359_14636_1_668 q p τ ht))
  have hex : n * charge p + (τ - p.c) * (n * linearGain p) ≤ E τ := by
    apply extrapolate hc p.c_pos hb hbt hu
    linear_combination hl + mul_le_mul_of_nonneg_left (offset p hB) hn
  linear_combination hex + he + mul_le_mul_of_nonneg_left (output p ht') hn

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant
end
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant.price_secant_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant.price_secant_q846_oai
