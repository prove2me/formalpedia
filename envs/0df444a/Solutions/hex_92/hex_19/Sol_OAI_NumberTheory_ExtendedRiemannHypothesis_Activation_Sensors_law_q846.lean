-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensors.law_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T14:52:52.854223+00:00
-- url     : https://prove2.me/submissions/9fb7ac87-68e9-4f2e-8486-a6b546a4ef6d

import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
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
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Order.Interval.Finset.Nat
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
import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Lattice
import Definitions.hex_db.hex_5d.Def_OAIQ846ER007
import Definitions.hex_0d.hex_d3.Def_OAIQ846ER010
import Definitions.hex_84.hex_53.Def_OAIQ846ER012

section
-- module Solutions.OAIQ846ER.Transcendence_Shared_MvPolynomial_Norm
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# ℓ¹ norm of a multivariate polynomial

* `open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm` puts the norm `∑ d, ‖coeff d p‖` on polynomials
  over a (semi)normed commutative ring.
* `MvPolynomial.l1 v r` is the ring seminorm `∑ d, v (coeff d p) * r^d` for any seminorm `v`
  on coefficients and nonnegative polyradius `r`.

Tip: when using nested polynomial rings, `set_option maxSynthPendingDepth 4` (or larger as
needed) helps avoid mysterious unification failures from nested typeclass synthesis
(polynomial types have instance parameters).
-/

section

noncomputable section

open scoped NNReal

namespace MvPolynomial

variable {σ R : Type*}

section Weighted

variable [CommRing R] {F : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ]
  (v : F) (r : σ → ℝ≥0)

lemma l1_apply (p : MvPolynomial σ R) :
    l1 v r p = ∑ d ∈ p.support, v (coeff d p) * radiusWeight r d := rfl

end Weighted

end MvPolynomial
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Arch_Summable
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Absolute summability for a polynomial coefficient array

Archimedean input to the activation cost estimate. Give each row (variable)
and tap (power) a budget. The hypothesis is that the polynomial defining each
tap has weighted ℓ¹ norm, at row radii given by exponentiating their budgets,
strictly less than the exponential of that tap's budget. Then all the
coefficients of all products of tap powers are summable after adjustment
for the budgets.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch
open MvPolynomial Real

/-- A partial rectangular sum bound, in an injection-friendly form. -/
theorem sum_pi_le {I A B : Type*} [Fintype I] (f : I → B → ℝ)
    (hnn : ∀ i x, 0 ≤ f i x) (hf : ∀ i, Summable (f i))
    {e : A → I → B} (he : Function.Injective e) (s : Finset A) :
    ∑ x ∈ s, ∏ i, f i (e x i) ≤ ∏ i, ∑' y, f i y := by
  classical
  let t i := s.image fun x => e x i
  calc
    _ = ∑ g ∈ s.image e, ∏ i, f i (g i) := (Finset.sum_image he.injOn).symm
    _ ≤ ∑ g ∈ Fintype.piFinset t, ∏ i, f i (g i) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ =>
        Finset.prod_nonneg fun _ _ => hnn _ _)
      intro g hg
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hg
      exact Fintype.mem_piFinset.mpr fun i => Finset.mem_image_of_mem _ hx
    _ = ∏ i, ∑ y ∈ t i, f i y := (Finset.prod_univ_sum t f).symm
    _ ≤ _ := Finset.prod_le_prod (fun i _ => Finset.sum_nonneg fun y _ => hnn i y)
      fun i _ => (hf i).sum_le_tsum _ fun y _ => hnn i y

private theorem summable_pi_geom {I : Type*} [Fintype I] (r : I → ℝ)
    (hnn : ∀ i, 0 ≤ r i) (h : ∀ i, r i < 1) :
    Summable fun k : I →₀ ℕ => ∏ i, r i ^ (k i) :=
  summable_of_sum_le (fun _ => Finset.prod_nonneg fun i _ => pow_nonneg (hnn i) _) <|
    sum_pi_le (fun i k => r i ^ k)
      (fun i _ => pow_nonneg (hnn i) _)
      (fun i => summable_geometric_of_lt_one (hnn i) (h i)) DFunLike.coe_injective

private theorem map_prod_pow_le {I R : Type*} [CommRing R] (v : RingSeminorm R)
    (hv : v 1 ≤ 1) (s : Finset I) (t : I → R) (k : I → ℕ) :
    v (∏ i ∈ s, t i ^ k i) ≤ ∏ i ∈ s, v (t i) ^ k i := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty]
  | @insert i s h ih =>
    rw [Finset.prod_insert h, Finset.prod_insert h]
    exact (map_mul_le_mul v _ _).trans (mul_le_mul (map_pow_le_pow' hv _ _) ih
      (apply_nonneg v _) (pow_nonneg (apply_nonneg v _) _))

variable {X I R : Type*} [Fintype X] [Fintype I] [CommRing R]

open scoped NNReal

private theorem hasSum_weighted (v : MulRingNorm R) (a : X → ℝ)
    (p : MvPolynomial X R) :
    HasSum (fun d => v (p.coeff d) * exp (∑ x, d x * a x)) (l1 v (radius ∘ a) p) := by
  have rwgt (d : X →₀ ℕ) :
      radiusWeight (radius ∘ a) d = exp (∑ x, d x * a x) := by
    rw [radiusWeight, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), exp_sum]
    simp_rw [exp_nat_mul]
    rfl
  simp_rw [l1_apply, rwgt]
  refine hasSum_sum_of_ne_finset_zero fun d hd => ?_
  have : p.coeff d = 0 := not_not.mp (mt mem_support_iff.mpr hd)
  rw [this, map_zero, zero_mul]

/-- Summability after damping by a linear function of degrees. -/
theorem summable_weighted (v : MulRingNorm R) (a : X → ℝ) (b : I → ℝ)
    (t : I → MvPolynomial X R) (ht : ∀ i, l1 v (radius ∘ a) (t i) < exp (b i)) :
    Summable fun d : (X →₀ ℕ) × (I →₀ ℕ) =>
      v ((∏ i, t i ^ d.2 i).coeff d.1) *
        exp (-((∑ i, d.2 i * b i) - ∑ x, d.1 x * a x)) := by
  let p (k : I →₀ ℕ) := ∏ i, t i ^ k i
  let damp (k : I →₀ ℕ) := ∏ i, exp (-b i) ^ k i
  apply (Equiv.summable_iff (Equiv.prodComm ..)).mp
  have expr (k : I →₀ ℕ) (d : X →₀ ℕ) :
      exp (-((∑ i, k i * b i) - ∑ x, d x * a x)) =
        exp (∑ x, d x * a x) * damp k := by
    unfold damp
    rw [neg_sub, sub_eq_add_neg, exp_add, ← Finset.sum_neg_distrib]
    simp_rw [exp_sum, ← mul_neg, exp_nat_mul]
  simp only [Function.comp_def, Equiv.prodComm_apply, Prod.snd_swap, Prod.fst_swap,
    expr, ← mul_assoc]
  let n := l1 v (radius ∘ a)
  have hn : n 1 ≤ 1 := by simp [n]
  have hdamp (k) : 0 ≤ damp k := Finset.prod_nonneg fun _ _ => pow_nonneg (exp_nonneg _) _
  have hs (k) := (hasSum_weighted v a (p k)).mul_right (damp k)
  rw [summable_prod_of_nonneg (fun _ => mul_nonneg
    (mul_nonneg (apply_nonneg v _) (exp_nonneg _)) (hdamp _))]
  refine ⟨fun k => (hs k).summable, ?_⟩
  change Summable fun k : I →₀ ℕ => ∑' d, v ((p k).coeff d) * _ * damp k
  simp_rw [fun k => (hs k).tsum_eq]
  have geo := summable_pi_geom (fun i => n (t i) * exp (-b i))
    (fun _ => mul_nonneg (apply_nonneg n _) (exp_nonneg _))
    (fun i => by
      rw [exp_neg, ← div_eq_mul_inv, div_lt_one (exp_pos _)]
      exact ht i)
  refine geo.of_nonneg_of_le (fun _ => mul_nonneg (apply_nonneg n _) (hdamp _)) fun k => ?_
  simp_rw [mul_pow, Finset.prod_mul_distrib]
  exact mul_le_mul_of_nonneg_right (map_prod_pow_le n hn _ t k) (hdamp k)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Place_Product
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instFiniteDimensionalRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instProperSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Adele.algebraMap_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Adele.smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.apply_diag _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.coe_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_div _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_mul _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_pow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_zpow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.orderOf_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_twist _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_id _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_mul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_one _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_uniformizer _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Idele.block_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.block_packs _root_.OAI.NumberTheory.Transcendence.Arith.Idele.count_ideal _root_.OAI.NumberTheory.Transcendence.Arith.Idele.diag_apply_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.extend_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.extend_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.map_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Above.val_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_equivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivReal_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.base_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_mapUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.map_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.map_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subgroup_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subring_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_map _root_.OAI.NumberTheory.Transcendence.Arith.Place.relDeg_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.resEmb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.subgroup_inf _root_.OAI.NumberTheory.Transcendence.Arith.Place.subring_inf _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.comap_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.fin_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.inf_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces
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

open Function

namespace Place

lemma sum_weight_inf (K : Type*) [Field K] [NumberField K] :
    (∑ v : InfinitePlace K, (inf v).weight) = 1 := by
  have hf : HasFiniteSupport (fun w : Place K => if w.base = none then w.weight else 0) :=
    (finite_base K none).subset fun w hw => of_not_not fun h => hw (ite_eq_right h)
  rw [← sum_weight_base K none, finsum_split hf]
  simp

end Place

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Arch_Word
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instFiniteDimensionalRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instProperSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Archimedean growth of sectors

If coefficients become absolutely summable after a linear degree penalty,
there is an archimedean estimate for every sector with that same penalty and
an additive constant per copy.
-/

section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField Real OAI.NumberTheory.Transcendence Arith

variable {K : Type} [Field K] [NumberField K]

namespace Price

/-- Control the archimedean norm using the ℓ¹ norm at each infinite place. -/
theorem arch_le_of_sum_le_exp {X : Type} [Fintype X] {T : X → K}
    (hT : T ≠ 0) {A : ℝ} (h : ∀ v : InfinitePlace K, ∑ x, v (T x) ≤ exp A) :
    arch T ≤ A := by
  calc
    _ ≤ ∑ v : InfinitePlace K, (Place.inf v).weight * A := Finset.sum_le_sum fun v _ => by
      gcongr
      · exact (Place.inf v).weight_pos.le
      rw [Real.log_le_iff_le_exp (archEu_pos v hT), archEu, finsum_eq_sum_of_fintype]
      apply le_trans _ (h v)
      exact sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ => v.val.nonneg _,
        Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => v.val.nonneg _⟩
    _ = A := by rw [← Finset.sum_mul, Place.sum_weight_inf, one_mul]

end Price

namespace Activation.Arch

/-- Uniform arch estimate for tuples (injectively indexed by words) whose
entries are products and whose costs add. -/
theorem arch_words {B : Type} (f : B → K) (cost : B → ℝ)
    (hs : ∀ v : InfinitePlace K, Summable fun b => v (f b) * exp (-cost b)) :
    ∃ C : ℝ, ∀ (n : ℕ) {X : Type} [Finite X] (e : X → Fin n → B),
      Function.Injective e → ∀ d : ℝ, (∀ x, ∑ i, cost (e x i) = d) →
      ∀ T : X → K, (∀ x, T x = ∏ i, f (e x i)) → T ≠ 0 →
        Price.arch T ≤ n * C + d := by
  let F (v : InfinitePlace K) (b : B) := v (f b) * exp (-cost b)
  obtain ⟨C, hC⟩ := Set.finite_range (fun v => ∑' b, F v b) |>.bddAbove
  refine ⟨C, ?_⟩
  intro n X _ e he d hd T hT hn
  let := Fintype.ofFinite X
  apply Price.arch_le_of_sum_le_exp hn
  intro v
  have nn (b) : 0 ≤ F v b := mul_nonneg (v.val.nonneg _) (exp_nonneg _)
  rw [exp_add, ← div_le_iff₀ (exp_pos d), div_eq_mul_inv, ← exp_neg]
  calc
    _ = ∑ x, ∏ i, F v (e x i) := by
      simp_rw [F, Finset.prod_mul_distrib, ← map_prod, ← exp_sum, Finset.sum_neg_distrib,
        hd, Finset.sum_mul, hT]
    _ ≤ ∏ _i : Fin n, ∑' b, F v b := sum_pi_le _ (fun _ => nn) (fun _ => hs v) he _
    _ ≤ exp (n * C) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, exp_nat_mul]
      exact pow_le_pow_left₀ (tsum_nonneg nn)
        ((hC (Set.mem_range_self v)).trans ((le_add_of_nonneg_right zero_le_one).trans
          (add_one_le_exp C))) _

end Activation.Arch
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Sector_Basic
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sector rates and optimizing over sectors
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

open OAI.NumberTheory.Transcendence.Tensor

variable {K L X I : Type} (a : Graded K L X I)
    {n : ℕ} {d : Deg X I}

variable [Finite X] [Finite I]

theorem degreeView_separates : a.degreeView.Separates := by
  intro d e h
  exact Prod.ext (Finsupp.ext fun x => (h (a.row x)).1 x rfl)
    (Finsupp.ext fun i => (h (a.tap i)).2 i rfl)

theorem sectorView_separates (n : ℕ) (d : Deg X I) :
    (a.sectorView n d).Separates := by
  intro x y h
  exact Prod.ext
    (funext fun i => ((h 0).1 i).2 rfl)
    (Word.ext fun i => a.degreeView_separates (fun s => (h s).2 i))

variable [Field K] [Finite L] {v : AbsoluteValue K ℝ}

theorem lt_pressure_iff {p : PlanePrice v} {e : EReal} :
    e < a.pressure p ↔
    ∃ n : ℕ, 0 < n ∧ ∃ d : Deg X I, a.sector n d ≠ 0 ∧ e < a.rate p n d := by
  simp only [pressure, lt_iSup_iff, exists_prop]

theorem rate_le_pressure (p : PlanePrice v) (hn : 0 < n) (h : a.sector n d ≠ 0) :
    (a.rate p n d : EReal) ≤ a.pressure p := by
  exact le_iSup_of_le n (le_iSup_of_le hn (le_iSup_of_le d (le_iSup_of_le h le_rfl)))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_View_Push
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

theorem push_hom {K' : Type} [AddCommMonoid K'] [Finite X]
    {F : Type*} [FunLike F K K'] [AddMonoidHomClass F K K'] (h : F)
    (f : X → Y) (T : X → K) :
    push f (h ∘ T) = h ∘ push f T := by
  classical
  let := Fintype.ofFinite X
  funext y
  simp only [push_apply_filter, Function.comp_apply, map_sum]

theorem push_injective (f : X → Y) (hf : Function.Injective f) (T : X → K) (x : X) :
    push f T (f x) = T x :=
  finsum_eq_single (fun z : {z // f z = f x} => T z) ⟨x, rfl⟩ fun z h => (h (Subtype.ext (hf z.2))).elim

theorem push_apply_ne_zero {f : X → Y} {T : X → K} {y : Y} (h : push f T y ≠ 0) :
    ∃ x, f x = y ∧ T x ≠ 0 := by
  by_contra! h'
  apply h
  simp [push, fun x : {x // f x = y} => h' x x.2]

theorem push_of_notMem (f : X → Y) (T : X → K) {y : Y} (h : y ∉ Set.range f) :
    push f T y = 0 := by
  by_contra hn
  obtain ⟨x, hx, _⟩ := push_apply_ne_zero hn
  exact h ⟨x, hx⟩

@[simp]
theorem push_id (T : X → K) : push id T = T :=
  funext (push_injective id Function.injective_id T)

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

theorem expand_of_notMem (V : View S X) (T : X → K) {y : V.Space}
    (h : y ∉ Set.range V.encode) : V.expand T y = 0 :=
  push_of_notMem _ _ h

variable [Finite X]

theorem expand_hom (V : View S X) {K' : Type} [AddCommMonoid K']
    {F : Type*} [FunLike F K K'] [AddMonoidHomClass F K K'] (h : F) (T : X → K) :
    V.expand (h ∘ T) = h ∘ V.expand T :=
  push_hom ..

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.View
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Arch_ProductFormula
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instFiniteDimensionalRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instProperSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.splitRows_new _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.splitRows_row _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.splitRows_tap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.splitTap_new _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.splitTap_row _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.splitTap_tap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.splitTaps_new _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.splitTaps_row _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.splitTaps_tap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.swap_block _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.swap_i _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.swap_j _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.swap_x _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.swap_y _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.Transcendence.Arith.Adele.algebraMap_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Adele.smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.apply_diag _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.coe_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_div _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_mul _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_pow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_zpow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.orderOf_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_twist _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_id _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_mul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_one _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_uniformizer _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Idele.block_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.block_packs _root_.OAI.NumberTheory.Transcendence.Arith.Idele.count_ideal _root_.OAI.NumberTheory.Transcendence.Arith.Idele.diag_apply_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.extend_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.extend_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.map_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Above.val_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_equivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivReal_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.base_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_mapUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.map_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.map_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subgroup_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subring_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_map _root_.OAI.NumberTheory.Transcendence.Arith.Place.relDeg_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.resEmb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.subgroup_inf _root_.OAI.NumberTheory.Transcendence.Arith.Place.subring_inf _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.comap_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.fin_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.inf_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Product formula comparison of pressures

Shift the score of a graded array down (or up, depending on sign)
proportionally to a weight making the coefficients absolutely summable.
Then compare the new cold pressure and the old pressure at a finite family
of thermal places. As in ERH §11.3, apply the arithmetic price comparison
to a single common sector.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch

open NumberField OAI.NumberTheory.Transcendence Arith Tensor

variable {K A : Type} [Field K] [NumberField K] [Field A]

section View
variable {X : Type} {V : View Plane X}

/-- Product formula applies also to sparse layouts described by separating views. -/
theorem pf_view {H : ColdPrice A} {i : K →+* A} (pf : H.ProductFormulaAt i)
    [Finite X] (sep : V.Separates)
    {T : X → K} (hne : T ≠ 0) (hint : ∀ x, IsIntegral ℤ (T x))
    (s : Finset (FinPlace K)) {τ : ℝ} (hτ : 0 < τ) :
    ∃ P : ∀ v : s, H.Sample i τ v,
      0 ≤ (∑ v : s, v.val.place.weight *
        (((P v).price.cost V (i ∘ T)).unbotD 0 - (H.cost V (i ∘ T)).unbotD 0)) +
        τ * Price.arch T := by
  have ne : V.expand T ≠ 0 := (sep.expand_eq_zero T).not.mpr hne
  have int : ∀ y, IsIntegral ℤ (V.expand T y) := by
    intro y
    by_cases hy : y ∈ Set.range V.encode
    · obtain ⟨x, rfl⟩ := hy
      rw [sep.expand_encode T]
      exact hint x
    · rw [V.expand_of_notMem T hy]
      exact isIntegral_zero
  have arch : Price.arch T = Price.arch (V.expand T) := by
    unfold Price.arch Price.archEu
    let := Fintype.ofFinite X
    let := Fintype.ofFinite V.Space
    refine Finset.sum_congr rfl fun v _ =>
      congrArg (fun x => (Place.inf v).weight * Real.log (Real.sqrt x)) ?_
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    exact Fintype.sum_of_injective V.encode sep.injective _ _
      (fun y hy => by simp [V.expand_of_notMem T hy]) (fun x => by rw [sep.expand_encode T])
  unfold Price.cost
  rw [V.expand_hom i T, arch]
  exact pf V.layout ne int s hτ

end View

open Graded
variable {L X I : Type} [Finite L] [Finite X] [Finite I]

private theorem pf_arithmetic {V : Type} [Fintype V]
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (M : ℝ) (hM : M = ∑ v, w v)
    (n : ℝ) (hn : 0 < n) (C c arch τ : ℝ)
    (hτ : 0 ≤ τ) (harch : arch ≤ n * C + c)
    (cost neg pos negPrice : ℝ) (thermal posPrice : V → ℝ)
    (hpf : 0 ≤ (∑ v, w v * (thermal v - cost)) + τ * arch)
    (hneg : M * (n * negPrice) ≤ M * (cost + neg) + τ * n)
    (hsco : M * (pos - neg) = τ * c)
    (hprice : ∀ v, (thermal v + pos) / n ≤ posPrice v) :
    M * negPrice ≤ (∑ v, w v * posPrice v) + τ * (C + 1) := by
  apply le_of_mul_le_mul_left _ hn
  have hp : ∑ v, w v * thermal v + M * pos ≤ n * ∑ v, w v * posPrice v := by
    rw [hM, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [← mul_add, mul_comm n, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hn).mp (hprice v)) (hw v)
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← hM] at hpf
  linarith [mul_le_mul_of_nonneg_left harch hτ]

/-- Product formula estimate on a graded array. Here `neg` and `pos` are the
systems with and without the score adjustment respectively; `budget` is the
absolute-summability penalty. `r` is the (assumed real) cold pressure;
`q` is the (assumed real) family of pressures for thermal samples. -/
theorem pf_pressure {H : ColdPrice A} {i : K →+* A}
    (pf : H.ProductFormulaAt i)
    (a : L → Deg X I → 𝓞 K) (budget : Deg X I →+ ℝ)
    (hs : ∀ v : InfinitePlace K, Summable fun p : L × Deg X I =>
      v (a p.1 p.2) * Real.exp (-budget p.2)) :
    ∃ C : ℝ, ∀ (s : Finset (FinPlace K)) (M τ : ℝ) (_ : M = ∑ v : s, v.val.place.weight)
      (_ : 0 < M) (_ : 0 < τ)
      (neg pos : Graded A L X I)
      (_ : ∀ n d, neg.sectorView n d = pos.sectorView n d)
      (_ : neg.coeff = fun l d => i (a l d))
      (_ : pos.coeff = fun l d => i (a l d))
      (_ : ∀ d, M * (pos.score d - neg.score d) = τ * budget d)
      (r : ℝ) (q : ∀ v : s, H.Sample i τ v → ℝ)
      (_ : neg.pressure H.toPrice = r)
      (_ : ∀ v P, pos.pressure (P : H.Sample i τ v.val).price = q v P),
      ∃ P : ∀ v : s, H.Sample i τ v,
        M * r ≤ (∑ v, v.val.place.weight * q v (P v)) + τ * C := by
  obtain ⟨C, hC⟩ := arch_words (fun p : L × Deg X I => (a p.1 p.2 : K)) (fun p => budget p.2) hs
  refine ⟨C + 1, ?_⟩
  intro s M τ hm hM hτ neg pos view cn cp score r q hr hq
  -- One sector close to the optimum at the adjusted score
  obtain ⟨n, hn, d, ne, near⟩ :=
    (neg.lt_pressure_iff (p := H.toPrice) (e := ((r - τ / M : ℝ) : EReal))).mp <| by
      rw [hr]
      exact EReal.coe_lt_coe_iff.mpr (sub_lt_self _ (div_pos hτ hM))
  rw [EReal.coe_lt_coe_iff] at near
  have same : pos.sector n d = neg.sector n d := by funext; simp only [sector, cn, cp]
  -- Lift this sector to an integral tensor over the number field
  let T (x : (Fin n → L) × Word n d) : K := ∏ j, (a (x.1 j) (x.2 j) : K)
  have map : i ∘ T = neg.sector n d := by
    funext
    simp only [Function.comp_apply, T, map_prod, sector, cn]
  have ne' : T ≠ 0 := fun h => ne (by rw [← map, h]; ext; simp)
  have int (x) : IsIntegral ℤ (T x) :=
    show T x ∈ (integralClosure ℤ K) from
      prod_mem fun j _ => (a (x.1 j) (x.2 j)).property
  have harch : Price.arch T ≤ n * C + budget d := by
    refine hC n (fun (x : (Fin n → L) × Word n d) j => (x.1 j, x.2 j)) ?_ _ ?_ T (fun _ => rfl) ne'
    · intro x y h
      exact Prod.ext (funext fun j => congrArg Prod.fst (congrFun h j))
        (Word.ext fun j => congrArg Prod.snd (congrFun h j))
    · intro x
      simp only [← map_sum, Word.sum_eq]
  -- Samples may depend on the near-optimal sector
  obtain ⟨P, hP⟩ := pf_view pf (neg.sectorView_separates n d) ne' int s hτ
  rw [map] at hP
  have n_pos : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨P, pf_arithmetic (fun v : s => v.val.place.weight) (fun v => v.val.place.weight_pos.le)
    M hm n n_pos C _ _ _ hτ.le harch ((neg.cost H.toPrice n d).unbotD 0) _ _ _
    (fun v => (neg.cost (P v).price n d).unbotD 0) _ hP ?_ (score d) ?_⟩
  · rw [rate, sub_lt_iff_lt_add, div_add_div _ _ n_pos.ne' hM.ne',
      lt_div_iff₀ (mul_pos n_pos hM)] at near
    linarith
  · intro v
    have h := pos.rate_le_pressure (P v).price hn (same.symm ▸ ne)
    simpa only [hq, rate, Graded.cost, same, ← view, EReal.coe_le_coe_iff] using h

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Bose_Signal
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.powers_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_unit _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.share_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.share_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Signals

Signals in a Bose system: a polynomial for each label. A few pointwise algebra maps
used throughout ERH Chapters on pressure and its applications.
-/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

namespace Signal

variable {R S L L' X Y Z : Type} [CommRing R] [CommRing S]

theorem rename_apply (f : X → Y) (z : Signal R L X) (l : L) :
    rename f z l = MvPolynomial.rename f (z l) := rfl

theorem map_apply (f : R →+* S) (z : Signal R L X) (l : L) :
    map f z l = MvPolynomial.map f (z l) := rfl

@[simp]
theorem rename_id (z : Signal R L X) : rename id z = z := by
  funext l
  simp [rename_apply]

theorem rename_rename (f : X → Y) (g : Y → Z) (z : Signal R L X) :
    rename g (rename f z) = rename (g ∘ f) z :=
  funext fun _ => MvPolynomial.rename_rename _ _ _

end Signal

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Bose_Weight
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Weights

Weights used with Bose systems: one power series for each label.
-/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

namespace BoseWeight

variable {R S L L' X Y Z : Type} [CommRing R] [CommRing S]

theorem rename_apply [Finite X] (f : X → Y) (z : BoseWeight R L X) (l : L) :
    rename f z l = MvPowerSeries.rename f (z l) := rfl

theorem map_apply (f : R →+* S) (z : BoseWeight R L X) (l : L) :
    map f z l = MvPowerSeries.map f (z l) := rfl

@[simp]
theorem rename_id [Finite X] (z : BoseWeight R L X) : rename id z = z := by
  funext l
  simp [rename_apply]

theorem rename_rename [Finite X] [Finite Y] (f : X → Y) (g : Y → Z) (z : BoseWeight R L X) :
    rename g (rename f z) = rename (g ∘ f) z :=
  funext fun _ => MvPowerSeries.rename_rename _ _ _

end BoseWeight

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_PL_Pair
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Bose_Coeff
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic identities on coefficients and scores
-/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

theorem coe_map {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (p : MvPolynomial σ R) :
    ↑(MvPolynomial.map φ p) = MvPowerSeries.map φ (p : MvPowerSeries σ R) := by
  ext
  simp [MvPolynomial.coeff_map]

open Graded

variable {R S S' K L X : Type} [CommRing R] [CommRing S] [CommRing S'] [Field K]
  (T : Bose R L X)

lemma powers_map (φ : R →+* S) (d : T.I →₀ ℕ) :
    (T.map φ).powers d = Signal.map φ (T.powers d) := by
  simp only [powers, map_finsuppProd, map_pow]
  rfl

variable (t : ℝ)

lemma graded_coeff (w : BoseWeight R L X) (l : L) (d : Deg X T.I) :
    (T.graded t w).coeff l d =
      MvPowerSeries.coeff d.1 (w l * (T.powers d.2 l : MvPowerSeries X R)) := rfl

lemma graded_map_coeff (φ : R →+* S) (w : BoseWeight R L X) (l : L) (d : Deg X T.I) :
    ((T.map φ).graded t (BoseWeight.map φ w)).coeff l d = φ ((T.graded t w).coeff l d) := by
  erw [graded_coeff, BoseWeight.map_apply, powers_map, Signal.map_apply, coe_map,
    ← map_mul, MvPowerSeries.coeff_map]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Arch_Bose
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_unit _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.splitRows_new _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.splitRows_row _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.splitRows_tap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.splitTap_new _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.splitTap_row _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.splitTap_tap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.splitTaps_new _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.splitTaps_row _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.splitTaps_tap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.loweredDual_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.share_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.share_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideFacet_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideFacet_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_dual _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.swap_block _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.swap_i _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.swap_j _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.swap_x _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.swap_y _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pricing.adjust_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Product formula on a Bose system with budgets for the rows and taps

As an archimedean growth hypothesis we use weighted ℓ¹ bounds just on the
finitely many tap polynomials. The absolute summability lemma then lets us
use the product formula at pressure level.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch

open Graded NumberField OAI.NumberTheory.Transcendence Arith

variable {K A L X : Type} [Field K] [Field A]

variable (T : Bose (𝓞 K) L X) (a : X → ℝ) (b : T.I → ℝ)

private theorem score_apply (d : Deg X T.I) (t : ℝ) :
    T.score t d =
      (d.2.sum (fun i n => n * (T.loc i).b) - d.1.sum (fun x n => n * (T.row x).b)) / t := rfl

private theorem score_damp (d : Deg X T.I) (c t : ℝ) :
    T.score t d - (damp T a b c).score t d = (c * budget T a b d) / t := by
  unfold budget
  erw [score_apply, score_apply, score_apply, div_one, ← sub_div]
  simp only [damp, Bose.place]
  congr 1
  simp_rw [mul_sub, mul_left_comm _ c, Finsupp.sum_sub, ← Finsupp.mul_sum]
  abel

variable [Finite L] [Finite X]

private theorem summable
    (h : ∀ v i l, MvPolynomial.l1 (normIntegral v) (radius ∘ a) (T.tap i l) < Real.exp (b i))
    (v : InfinitePlace K) :
    Summable (fun p : L × Deg X T.I =>
      v ((T.graded 1 1).coeff p.1 p.2) * Real.exp (-budget T a b p.2)) := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite T.I
  let := Fintype.ofFinite L
  refine (summable_prod_of_nonneg ?_).mpr ⟨fun l => ?_, (hasSum_fintype _).summable⟩
  · exact fun _ => mul_nonneg (v.val.nonneg _) (Real.exp_nonneg _)
  have H := summable_weighted (normIntegral v) a b (fun i => T.tap i l) (fun i => h v i l)
  have formula (d : Deg X T.I) :
      budget T a b d = (∑ i, d.2 i * b i) - ∑ x, d.1 x * a x := by
    unfold budget
    erw [score_apply, div_one]
    simp only [Bose.place]
    rw [Finsupp.sum_fintype, Finsupp.sum_fintype] <;> simp
  simp_rw [formula, Bose.graded_coeff, Pi.one_apply, one_mul, MvPolynomial.coeff_coe,
    Bose.powers, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finset.prod_apply, Pi.pow_apply]
  exact H

variable [NumberField K]

/-- Product formula estimate for a Bose system over algebraic integers satisfying weighted ℓ¹ budgets.

Here `M` is total weight of `s`, `c` the damping factor, `t` the scale converting
displayed intercepts to score units (by division), and `τ = M * c / t` the
thermal parameter. `r` and `q` should be (real) pressure in each case.

The conclusion is at the level of raw pressure: in the sensors application
this still includes the dummy terms. We will subtract these using that they
are insensitive to the common shift within a sensor. -/
theorem pf_bose
    (h : ∀ v j l, MvPolynomial.l1 (normIntegral v) (radius ∘ a) (T.tap j l) < Real.exp (b j))
    {H : ColdPrice A} {i : K →+* A} (pf : H.ProductFormulaAt i) :
    let f := i.comp (algebraMap (𝓞 K) K)
    ∃ C : ℝ, ∀ (s : Finset (FinPlace K)) (M c t τ : ℝ),
      M = ∑ v : s, v.val.place.weight → 0 < M →
      τ = M * c / t → 0 < τ →
      ∀ (r : ℝ) (q : ∀ v : s, H.Sample i τ v → ℝ),
      (((damp T a b c).map f).graded t 1).pressure H.toPrice = r →
      (∀ v P, ((T.map f).graded t 1).pressure (P : H.Sample i τ v.val).price = q v P) →
      ∃ P : ∀ v : s, H.Sample i τ v,
        M * r ≤ (∑ v, v.val.place.weight * q v (P v)) + τ * C := by
  intro f
  obtain ⟨C, hC⟩ := pf_pressure pf _ _ (summable T a b h)
  refine ⟨C, ?_⟩
  intro s M c t τ hm hM hτ hτ' r q hr hq
  have coeff : ((T.map f).graded t 1).coeff =
      fun l d => f ((T.graded 1 1).coeff l d) := by
    funext l d
    have := T.graded_map_coeff t f 1 l d
    rw [map_one] at this
    exact this
  exact hC s M τ hm hM hτ'
    (((damp T a b c).map f).graded t 1)
    ((T.map f).graded t 1)
    (fun _ _ => rfl)
    coeff coeff
    (fun d => by
      change M * (T.score t d - (damp T a b c).score t d) = _
      rw [score_damp, hτ]
      ring)
    r q hr hq

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Mask_Apply
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.powers_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_unit _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Applying masks

Adding one mask or a finite family to a Bose system. When adding
a family, the inputs of the masks must all be signals of the original
system (hence no input depends on the new rows of another mask).
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {R L X α : Type} [CommRing R]

namespace Mask

variable (M : Mask)

lemma sum_share (j : M.Y → X) (z : Signal R L X) :
    ∑ c, M.share j z c = z := by
  rw [Fintype.sum_option]
  simp

end Mask

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Mask_Defs
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Normalized pressure of a mask family
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

namespace Bose

variable {R K L X α : Type} [CommRing R] [Field K] [Finite L] [Finite X]

lemma normPress_eq [Fintype α] (T : Bose R L X) (P : Pricing R K) (t : ℝ)
    (M : α → Mask) (z : α → Signal R L X) (w : BoseWeight K L X) :
    T.normPress P t M z w =
      (T.masks M z).press P t (BoseWeight.rename Sum.inl w) -
        (↑(∑ i, (M i).dummy t) : EReal) := by
  rw [normPress, finsum_eq_sum_of_fintype]

end Bose
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Sensor_Tent
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Horizontal sensor profiles

Chapter "Activation" defines two-clause *sensors*: the increasing branch is
tapped on the input minus a fresh row, and the decreasing branch on that row.
This file is the geometry/data for sensors. Both branches are finite maxima of
lines; often, outside the gain lemma, each is just one line.

We permit sensors with nonpositive peak and decreasing branch with nonpositive
intercept. Only essential strict conditions at horizontal coordinate 0: first
branch negative and strictly below second branch, and a unique prescribed
top line for the decreasing branch at 0. These conditions are preserved by
lowering both branches uniformly, even by amounts larger than the peak.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
open Filter Topology

namespace Line

theorem mono {l : Line} (h : 0 ≤ l.a) : Monotone l :=
  fun _ _ h' ↦ add_le_add_left (mul_le_mul_of_nonneg_left h' h) _

theorem anti {l : Line} (h : l.a ≤ 0) : Antitone l :=
  fun _ _ h' ↦ add_le_add_left (mul_le_mul_of_nonpos_left h' h) _

end Line

namespace Tent

variable (t : Tent) {x y : ℝ}

theorem row_le (x : ℝ) : t.row x ≤ t.g x :=
  Finset.le_sup' (t.branch · x) (Finset.mem_univ none)

theorem side_le (x : ℝ) (j : t.J) : t.side j x ≤ t.g x :=
  Finset.le_sup' (t.branch · x) (Finset.mem_univ (some j))

theorem f_le : t.f x ≤ y ↔ ∀ i, t.head i x ≤ y := by simp [f]

theorem g_le : t.g x ≤ y ↔ t.row x ≤ y ∧ ∀ j, t.side j x ≤ y := by simp [g, branch, Option.forall]

theorem f_mono : Monotone t.f := fun _ _ h ↦
  Finset.sup'_mono_fun (fun i _ ↦ Line.mono (t.head_pos i).le h)

theorem g_anti : Antitone t.g := fun _ _ h ↦
  Finset.sup'_mono_fun (fun i _ ↦ Line.anti (l := t.branch i) (by
    cases i with
    | none => exact t.row_neg.le
    | some j => exact (t.side_neg j).le) h)

theorem f_lt_row : t.f 0 < t.row.b := t.f_lt.mpr fun i ↦ by simpa using t.head_lt i

@[simp] theorem g_zero : t.g 0 = t.row.b := by
  refine le_antisymm (t.g_le.mpr ⟨by simp, fun j ↦ ?_⟩) (by simpa using t.row_le 0)
  simpa using (t.side_lt j).le

@[simp] theorem W_zero : t.W 0 = t.f 0 := min_eq_left (by simpa using t.f_lt_row.le)

theorem exists_validCut : ∃ d, t.ValidCut d := by
  have h : ∀ᶠ d in 𝓝[>] (0 : ℝ), t.ValidCut d := by
    have h₁ : ∀ᶠ d in 𝓝 (0 : ℝ), t.f d < 0 :=
      t.continuous_f.continuousAt.eventually (gt_mem_nhds t.f_neg)
    have h₂ : ∀ᶠ d in 𝓝 (0 : ℝ), t.f d < t.g d :=
      t.continuous_f.continuousAt.eventually_lt t.continuous_g.continuousAt
        (by simpa using t.f_lt_row)
    filter_upwards [self_mem_nhdsWithin, (h₁.and h₂).filter_mono nhdsWithin_le_nhds] with d hd h
    exact ⟨hd, h.1.le, h.2.le⟩
  exact h.exists

/-- Global upper bound for the tent. -/
theorem W_le (x : ℝ) : t.W x ≤ t.row.b := by
  rcases le_total x 0 with h | h
  · exact (min_le_left _ _).trans ((t.f_mono h).trans t.f_lt_row.le)
  · exact (min_le_right _ _).trans ((t.g_anti h).trans (le_of_eq t.g_zero))

theorem ValidCut.nonpos {t : Tent} {d : ℝ} (h : t.ValidCut d) (hx : x ≤ d) :
    t.W x ≤ 0 :=
  (min_le_left _ _).trans ((t.f_mono hx).trans h.2.1)

@[simp] theorem g_straight (u v : Line) (hu hv hn hl) (x : ℝ) :
    (straight u v hu hv hn hl).g x = v x :=
  le_antisymm ((g_le _).mpr ⟨le_rfl, fun i ↦ Empty.elim i⟩) (row_le (straight u v hu hv hn hl) _)

@[simp] theorem f_lower (r x : ℝ) : (t.lower r).f x = t.f x - max r 0 := by
  apply eq_of_forall_ge_iff
  intro
  simp only [f_le, sub_le_iff_le_add, lower, Line.lower_apply]

@[simp] theorem g_lower (r x : ℝ) : (t.lower r).g x = t.g x - max r 0 := by
  apply eq_of_forall_ge_iff
  intro
  simp only [g_le, sub_le_iff_le_add, lower, Line.lower_apply]

@[simp] theorem W_lower (r x : ℝ) : (t.lower r).W x = t.W x - max r 0 := by
  simp [W, sub_eq_add_neg, min_add_add_right]

end Tent

namespace Sensors

variable {R R' L : Type} (S T : Sensors R L)

variable {S} {z : L → R} {t : Tent}

theorem Has.inl (h : S.Has z t) : (S ++ T).Has z t := by
  rcases h with ⟨i, rfl, rfl⟩
  exact ⟨Sum.inl i, rfl, rfl⟩

theorem Has.inr (h : S.Has z t) : (T ++ S).Has z t := by
  rcases h with ⟨i, rfl, rfl⟩
  exact ⟨Sum.inr i, rfl, rfl⟩

variable (S)

theorem lower_append (r : S.I → ℝ) (r' : T.I → ℝ) :
    (S ++ T).lower (Sum.elim r r') = S.lower r ++ T.lower r' := by
  change (S.append T).lower _ = (S.lower r).append _
  unfold append lower
  congr 1
  funext i
  cases i <;> rfl

theorem sum_append {M : Type*} [AddCommMonoid M] (f : (S ++ T).I → M) :
    ∑ i, f i = (∑ i, f (Sum.inl i)) + ∑ i, f (Sum.inr i) :=
  Fintype.sum_sum_type _

end Sensors
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_Geometry_Axis
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.instContinuousMapClassPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows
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
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Sensor_Mask
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_toPL _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.loweredDual_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.share_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.share_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_dual _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pricing.adjust_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Sensor as mask -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
open OAI.NumberTheory.Transcendence.Tensor

lemma Line.pair_lower (l : Line) (r : ℝ) :
    (l.lower r).pair = l.pair + ⟨0, -r⟩ := by
  apply Pair.ext <;> simp [sub_eq_add_neg]

namespace Tent

variable (t : Tent)

@[simp] lemma mask_sideProfile (y) (P : Plane) :
    t.mask.sideProfile y P = t.g (P 0) := by
  apply eq_of_forall_ge_iff
  intro
  simp [Mask.sideProfile, Option.forall, g_le, mask, Mask.sideFacet]

@[simp] lemma mask_profile (P : Plane) :
    t.mask.profile P = t.W (P 0) := by
  apply eq_of_forall_le_iff
  intro
  simp [Mask.profile, Option.forall, W, Mask.clause]

lemma mask_lower (r : ℝ) : (t.lower r).mask = t.mask.shift (-max r 0) := by
  simp [Mask.shift, mask, lower, Line.pair_lower]

end Tent

namespace Sensors

variable {R L : Type} (S : Sensors R L)

lemma neg (i : S.I) : (S.masks i).profile 0 < 0 :=
  (S.tent i).mask_neg

end Sensors
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Sensor_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sensor systems and prices

A sensor has one input and the two-clause mask of a tent over the
horizontal coordinate. Here we equip a sensor family with labels and a
price, and pass to the barred limit.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
open Filter

lemma barFilter_le : barFilter ≤ atTop := Ultrafilter.of_le _

lemma barFilter_pos : ∀ᶠ t in barFilter, 0 < t :=
  (eventually_gt_atTop 0).filter_mono barFilter_le

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Arch_Sensor
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Product formula with sensor penalties

We apply the weighted ℓ¹ version of the archimedean sector estimate
to the simple affine taps of sensors. The result compares pressures
with the appropriate penalties on intercepts. For raw pressures;
normalization will require separate control of changes of dummies.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch

open NumberField OAI.NumberTheory.Transcendence Tensor Arith
open Real MvPolynomial

private theorem head_budget {K X : Type} [Field K] (v : InfinitePlace K) (a : X → ℝ)
    (x : X) (h R : ℝ) (hx : a x = h + R) (z : 𝓞 K) (hz : v z ≤ exp h) :
    l1 (normIntegral v) (radius ∘ a) (C z - MvPolynomial.X x) <
      exp (h + R + exp (-R)) := by
  refine lt_of_le_of_lt (map_sub_le_add _ _ _) ?_
  rw [l1_C, l1_X, map_one, one_mul]
  change v z + exp (a x) < _
  rw [hx, exp_add (h + R)]
  calc
    _ ≤ exp h + exp (h + R) := by gcongr
    _ = exp (h + R) * (exp (-R) + 1) := by rw [mul_add, mul_one, ← exp_add]; ring_nf
    _ < _ := mul_lt_mul_of_pos_left (add_one_lt_exp (exp_pos _).ne') (exp_pos _)

variable {K A L : Type} [Field K] [Field A] (S : Sensors (𝓞 K) L)
  (V : View Plane L) (h R δ : S.I → ℝ)

private theorem budget_ok (hd : ∀ i, 0 < δ i)
    (hz : ∀ i l (v : InfinitePlace K), v (S.z i l) ≤ exp (h i)) :
    ∀ v j l, l1 (normIntegral v) (radius ∘ rowBudget S h R) ((S.bose V).tap j l) <
      exp (tapBudget S h R δ j) := by
  intro v j l
  change Taps S at j
  rcases j with j | ⟨i, f | ⟨y, g⟩⟩
  · exact j.elim
  · -- Head tap
    let row (y : (S.masks i).Y) : Rows S := .inr ⟨i, y⟩
    change l1 (normIntegral v) (radius ∘ rowBudget S h R)
      ((Signal.rename (Sum.inl : Empty → Rows S) (Signal.C (S.z i)) -
        ∑ y, Signal.var (L := L) (R := 𝓞 K) (row y)) l) < _
    rw [Signal.rename_C]
    rw [Fintype.sum_unique]
    exact head_budget v _ (row default) _ _ rfl _ (hz i l v)
  · -- Side tap
    change l1 (normIntegral v) (radius ∘ rowBudget S h R) (X (Sum.inr ⟨i, y⟩)) <
      exp (h i + R i + δ i)
    rw [l1_X, map_one, one_mul]
    exact exp_lt_exp.mpr (lt_add_of_pos_right _ (hd i))

private theorem damp_bose (hb : ∀ i, 0 ≤ h i + R i) (hd : ∀ i, 0 < δ i)
    (u : ℝ) (hu : 0 ≤ u) :
    damp (S.bose V) (rowBudget S h R) (tapBudget S h R δ) u =
      (S.damp (fun i => u * (h i + R i)) (fun i => u * exp (-R i))
        (fun i => u * δ i)).bose V := by
  let U := (S.damp (fun i => u * (h i + R i)) (fun i => u * exp (-R i))
      (fun i => u * δ i)).bose V
  change _ = (S.bose V).place U.row U.loc
  unfold damp
  congr 1
  · funext x
    change Rows S at x
    rcases x with x | ⟨i, y⟩
    · exact x.elim
    refine Pair.ext rfl ?_
    change (S.tent i).row.b - u * (h i + R i) =
      (S.tent i).row.b - max (u * (h i + R i)) 0
    rw [max_eq_left (mul_nonneg hu (hb i))]
  · funext j
    change Taps S at j
    rcases j with j | ⟨i, f | ⟨y, g⟩⟩
    · exact j.elim
    · refine Pair.ext rfl ?_
      change ((S.tent i).head f).b - u * (h i + R i + exp (-R i)) =
        ((S.tent i).head f).b - (max (u * (h i + R i)) 0 + max (u * exp (-R i)) 0)
      rw [max_eq_left (mul_nonneg hu (hb i)), max_eq_left (mul_nonneg hu (exp_nonneg _)),
        ← mul_add]
    · refine Pair.ext rfl ?_
      change ((S.tent i).side g).b - u * (h i + R i + δ i) =
        ((S.tent i).side g).b - (max (u * (h i + R i)) 0 + max (u * δ i) 0)
      rw [max_eq_left (mul_nonneg hu (hb i)), max_eq_left (mul_nonneg hu (hd i).le),
        ← mul_add]

variable [NumberField K] [Finite L]

/-- Archimedean product formula bound for sensors, in terms of real values of the raw
pressures (including dummies). The constant is uniform in finite set,
scale, and shift parameter.

Here `h i` is a log-width bound, `R i` controls the common shift
versus the extra cost on the head (we can take that cost exactly
`exp (-R i)`), and `δ i` is a side error which can be taken arbitrarily
small (before passing to large display scale `t`). -/
theorem pf_sensor (hb : ∀ i, 0 ≤ h i + R i) (hd : ∀ i, 0 < δ i)
    (hz : ∀ i l (v : InfinitePlace K), v (S.z i l) ≤ exp (h i))
    {H : ColdPrice A} {ι : K →+* A} (pf : H.ProductFormulaAt ι) :
    ∃ C : ℝ, ∀ (s : Finset (FinPlace K)) (M c t : ℝ)
      (_ : M = ∑ v : s, v.val.place.weight)
      (_ : 0 < M) (hc : 0 < c) (ht : 0 < t),
      let U := S.damp (fun i => c / M * (h i + R i)) (fun i => c / M * exp (-R i))
        (fun i => c / M * δ i)
      ∀ (r : ℝ) (q : ∀ v : s, H.Sample ι (c / t) v → ℝ),
        (U.bose V).press (H.global ι) t = r →
        (∀ (v : s) (P : H.Sample ι (c / t) v),
          (S.bose V).press (P.pricing (div_pos hc ht).le) t = q v P) →
        ∃ P : ∀ v : s, H.Sample ι (c / t) v,
          M * r ≤ (∑ v, v.val.place.weight * q v (P v)) + c / t * C := by
  obtain ⟨C, hC⟩ := pf_bose (S.bose V) (rowBudget S h R) (tapBudget S h R δ)
    (budget_ok S V h R δ hd hz) pf
  refine ⟨C, ?_⟩
  intro s M c t hm hM hc ht U r q hr hq
  refine hC s M (c / M) t (c / t) hm hM ?_ (div_pos hc ht) r q ?_ hq
  · rw [mul_div_cancel₀ _ hM.ne']
  · rw [damp_bose S V h R δ hb hd _ (div_pos hc hM).le]
    exact hr

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Bose_Basic
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary tap rules

Functoriality of taps under embeddings, coefficient maps and label pullbacks,
and elementary closure properties.
-/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

open OAI.NumberTheory.Transcendence.Tensor

variable {R S L L' X Y Z : Type} [CommRing R] [CommRing S]
  {T : Bose R L X} {U : Bose R L Y}
  {x y : Signal R L X} {a : Pair} {f g : PL}

/-! ## Functoriality -/

section transport

variable {V : Bose S L' Y}

/-- Transport tap derivations when primitive taps can be transported. -/
lemma Taps.transport (hx : T.Taps x a) (F : Signal R L X →+* Signal S L' Y)
    (ht : ∀ i, V.Taps (F (T.tap i)) (T.loc i))
    (hr : ∀ x, V.Taps (F (Signal.var x)) (T.row x))
    (hc : ∀ {z : L → R} {s}, T.label.center.Has s z → V.Taps (F (Signal.C z)) ⟨s, 0⟩) :
    V.Taps (F x) a := by
  induction hx with
  | tap i => exact ht i
  | row x => exact hr x
  | has hz => exact hc hz
  | zero => rw [map_zero]; exact .zero _
  | add _ _ ix iy => rw [map_add]; exact .add ix iy
  | mul _ _ ix iy => rw [map_mul]; exact .mul ix iy
  | convex _ _ hu hv huv ia ib => exact .convex ia ib hu hv huv
  | lower _ h ix => exact .lower ix h

lemma Read.transport (hx : T.Read x f) (F : Signal R L X →+ Signal S L' Y)
    (ht : ∀ {x a}, T.Taps x a → V.Taps (F x) a) :
    V.Read (F x) f := by
  induction hx with
  | tap h => exact .tap (ht h)
  | add _ _ ix iy => rw [map_add]; exact .add ix iy
  | sup _ _ ix iy => exact .sup ix iy
  | mono _ h ix => exact .mono ix h

end transport

lemma Embeds.taps {e : X → Y} (h : T.Embeds U e) (hx : T.Taps x a) :
    U.Taps (Signal.rename e x) a := by
  refine hx.transport (Signal.rename e).toRingHom h.tap (fun u => ?_) (fun hz => ?_)
  · simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Signal.rename_var, ← h.row]
    exact .row _
  · simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Signal.rename_C]
    exact .has fun _ _ hr => hz (h.label hr)

lemma Embeds.read {e : X → Y} (h : T.Embeds U e) (hx : T.Read x f) :
    U.Read (Signal.rename e x) f :=
  hx.transport (Signal.rename e).toAddMonoidHom h.taps

/-! ## Embeddings -/

lemma embeds_id {T' : Bose R L X}
    (hl : T.label.center ≤ T'.label.center) (hr : T'.row = T.row)
    (ht : ∀ i, T'.Taps (T.tap i) (T.loc i)) :
    T.Embeds T' id where
  inj := Function.injective_id
  label := hl
  row u := congrFun hr u
  tap i := by simpa only [Signal.rename_id] using ht i

lemma Embeds.refl (T : Bose R L X) : T.Embeds T id := embeds_id le_rfl rfl Taps.tap

lemma Embeds.trans {V : Bose R L Z} {e : X → Y} {d : Y → Z}
    (h : T.Embeds U e) (h' : U.Embeds V d) : T.Embeds V (d ∘ e) where
  inj := h'.inj.comp h.inj
  label := h.label.trans h'.label
  row u := (h'.row _).trans (h.row _)
  tap i := by rw [← Signal.rename_rename]; exact h'.taps (h.tap i)

lemma embeds_addRows (T : Bose R L X) (r : Y → Pair) :
    T.Embeds (T.addRows r) Sum.inl where
  inj := Sum.inl_injective
  label := le_rfl
  row _ := rfl
  tap i := Taps.tap (T := T.addRows r) i

lemma Embeds.addRows {r : Z → Pair} {e : X ⊕ Z → Y}
    (h : T.Embeds U (e ∘ Sum.inl)) (hi : Function.Injective e)
    (hr : ∀ z, U.row (e (.inr z)) = r z) : (T.addRows r).Embeds U e where
  inj := hi
  label := h.label
  row := Sum.rec h.row hr
  tap i := by
    change U.Taps (Signal.rename e (Signal.rename Sum.inl (T.tap i))) (T.loc i)
    rw [Signal.rename_rename]
    exact h.tap i

section
variable {J : Type} [Finite J] (T : Bose R L X) (b : J → Pair) (z : J → Signal R L X)

lemma embeds_addTaps : T.Embeds (T.addTaps b z) id :=
  embeds_id le_rfl rfl fun i => Taps.tap (T := T.addTaps b z) (Sum.inl i)

end

lemma Embeds.addTaps {J : Type} [Finite J] {b : J → Pair} {z : J → Signal R L X}
    {e : X → Y} (h : T.Embeds U e)
    (ht : ∀ j, U.Taps (Signal.rename e (z j)) (b j)) :
    (T.addTaps b z).Embeds U e where
  inj := h.inj
  label := h.label
  row := h.row
  tap := by
    rintro (i | j)
    · exact h.tap i
    · exact ht j

/-! ## Linear operations -/

lemma Taps.center (z : L → R) : T.Taps (Signal.C z) 0 :=
  .has fun _ _ hr => congrArg z (hr.2 rfl)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Bose_Universal
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Universal properties of Bose system constructions

Embeddings out of a system extended by new rows or taps are specified
simply by exhibiting an embedding of the old system and the corresponding
rows or taps in the target system.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

variable {R L X Y Z J : Type} [CommRing R] [Finite J]
  {T : Bose R L X} {U : Bose R L Y}

lemma addRows_embeds_iff {r : Z → Pair} {e : X ⊕ Z → Y} (he : Function.Injective e) :
    (T.addRows r).Embeds U e ↔
      T.Embeds U (e ∘ Sum.inl) ∧ ∀ z, U.row (e (.inr z)) = r z :=
  ⟨fun h => ⟨(T.embeds_addRows r).trans h, fun z => h.row (.inr z)⟩,
    fun h => h.1.addRows he h.2⟩

lemma addTaps_embeds_iff {b : J → Pair} {z : J → Signal R L X} {e : X → Y} :
    (T.addTaps b z).Embeds U e ↔
      T.Embeds U e ∧ ∀ j, U.Taps (Signal.rename e (z j)) (b j) :=
  ⟨fun h => ⟨(T.embeds_addTaps b z).trans h, fun j => h.tap (.inr j)⟩,
    fun h => h.1.addTaps h.2⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Bose_Yoneda
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.powers_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pricing.adjust_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A reindexing shortcut for pressure

One often wants to show two systems, presented somewhat differently,
are isomorphic and so have the same pressure. Instead of chasing
explicit isomorphisms on the tap indices or constructing embeddings
each way, it is convenient to do this by a Yoneda trick, comparing
existence of embeddings into arbitrary other systems.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.LawAt

variable {R K L X Y : Type} [CommRing R] [Field K] [Finite L] [Finite X] [Finite Y]
  {P : Pricing R K} {t : ℝ} (law : LawAt P t)
  {T : Bose R L X} {U : Bose R L Y}

include law

/-- Two Bose systems have equal pressure if existence of embeddings
to arbitrary other systems is equivalent, over a fixed row equivalence
carrying one weight to the other. -/
lemma press_yoneda {w : BoseWeight K L X} {v : BoseWeight K L Y}
    (e : X ≃ Y) (hw : BoseWeight.rename e w = v)
    (h : ∀ {Z : Type} [Finite Z] (V : Bose R L Z) (f : Y → Z), Function.Injective f →
      (T.Embeds V (f ∘ e) ↔ U.Embeds V f)) :
    T.press P t w = U.press P t v := by
  subst v
  apply le_antisymm
  · exact law.press_mono ((h U id Function.injective_id).mpr (.refl _)) w
  · have ht : U.Embeds T e.symm := (h T e.symm e.symm.injective).mp (by
      simpa using Embeds.refl T)
    simpa [BoseWeight.rename_rename] using law.press_mono ht (BoseWeight.rename e w)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.LawAt
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Mask_Embedding
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_sideProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.powers_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_unit _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Applied masks and their universal property

The predicate `M.Applied T j z` expresses that the system `T` has the
rows and taps associated to applying mask `M` to signal `z`, with
rows indexed by `j`. In this file we use it to characterize embeddings
out of `T.mask M z` or `T.masks M z`.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {R L X Z α : Type} [CommRing R] [Finite α]

namespace Mask

variable (M : Mask)

lemma rename_share (f : X → Z) (j : M.Y → X) (z : Signal R L X) (c : Option M.Y) :
    Signal.rename f (M.share j z c) = M.share (f ∘ j) (Signal.rename f z) c := by
  cases c <;> simp

lemma rename_tapSig (f : X → Z) (j : M.Y → X) (z : Signal R L X) (i : M.Tap) :
    Signal.rename f (M.tapSig j z i) = M.tapSig (f ∘ j) (Signal.rename f z) i := by
  cases i
  · exact M.rename_share f j z none
  · exact Signal.rename_var f _

namespace Applied

variable {M} {T : Bose R L X} {j : M.Y → X} {z : Signal R L X} (h : M.Applied T j z)

include h

lemma head (i : M.I) : T.Taps (M.share j z none) (M.head i) :=
  h.tap (.inl i)

lemma side (y : M.Y) (i : M.J y) : T.Taps (Signal.var (j y)) (M.side y i) :=
  h.tap (.inr ⟨y, i⟩)

lemma sideFacet (y : M.Y) (i : Option (M.J y)) :
    T.Taps (Signal.var (j y)) (M.sideFacet y i) := by
  cases i with
  | none => rw [sideFacet_none, ← h.row]; exact .row _
  | some i => exact h.side y i

end Applied
end Mask

namespace Bose

lemma mask_embeds_iff
    {T : Bose R L X} {U : Bose R L Z} {M : Mask} {z : Signal R L X} {f : X ⊕ M.Y → Z}
    (hf : Function.Injective f) :
    (T.mask M z).Embeds U f ↔
      T.Embeds U (f ∘ Sum.inl) ∧
      M.Applied U (f ∘ Sum.inr) (Signal.rename (f ∘ Sum.inl) z) := by
  simp only [mask, addTaps_embeds_iff, addRows_embeds_iff hf, Mask.rename_tapSig,
    Signal.rename_rename, and_assoc]
  exact and_congr_right' ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.row, h.tap⟩⟩

lemma masks_embeds_iff
    {T : Bose R L X} {U : Bose R L Z} {M : α → Mask} {z : α → Signal R L X}
    {f : X ⊕ (Σ i, (M i).Y) → Z} (hf : Function.Injective f) :
    (T.masks M z).Embeds U f ↔
      T.Embeds U (f ∘ Sum.inl) ∧
      ∀ i, (M i).Applied U (fun y => f (.inr ⟨i, y⟩)) (Signal.rename (f ∘ Sum.inl) (z i)) := by
  simp only [masks, addTaps_embeds_iff, addRows_embeds_iff hf, Mask.rename_tapSig,
    Signal.rename_rename, and_assoc, Sigma.forall, ← forall_and]
  exact and_congr_right' (forall_congr' fun i => ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.row, h.tap⟩⟩)

variable (T : Bose R L X)

lemma embeds_mask (M : Mask) (z : Signal R L X) :
    T.Embeds (T.mask M z) Sum.inl :=
  ((mask_embeds_iff Function.injective_id).mp (.refl _)).1

lemma applied_mask (M : Mask) (z : Signal R L X) :
    M.Applied (T.mask M z) Sum.inr (Signal.rename Sum.inl z) :=
  ((mask_embeds_iff Function.injective_id).mp (.refl _)).2

lemma applied_masks (M : α → Mask) (z : α → Signal R L X) (i : α) :
    (M i).Applied (T.masks M z) (fun y => Sum.inr ⟨i, y⟩) (Signal.rename Sum.inl (z i)) :=
  ((masks_embeds_iff Function.injective_id).mp (.refl _)).2 i

end Bose
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Mask_Reindex
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reordering mask applications

Equalities on pressure including in the presence of a weight,
using the Yoneda trick and the universal property of mask application.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

private lemma sub_sum (a : EReal) (b c : ℝ) : a - (↑(b + c) : EReal) = a - c - b := by
  rw [sub_eq_add_neg, ← EReal.coe_neg, neg_add_rev, EReal.coe_add, ← add_assoc]
  rfl

section

variable {R K L X α β : Type} [CommRing R] [Field K]
  [Finite L] [Finite X] [Finite α] [Finite β]
  [Law] (T : Bose R L X) (P : Pricing R K) {t : ℝ} (ht : 0 < t) (w : BoseWeight K L X)

include ht

lemma press_masks_empty [IsEmpty α] (M : α → Mask) (x : α → Signal R L X) :
    (T.masks M x).press P t (BoseWeight.rename Sum.inl w) = T.press P t w := by
  let e := Equiv.sumEmpty X (Σ i, (M i).Y)
  apply (Law.at_scale P ht).press_yoneda e
  · rw [BoseWeight.rename_rename]
    exact BoseWeight.rename_id w
  · intro Z _ V f hf
    rw [masks_embeds_iff (hf.comp e.injective)]
    exact ⟨And.left, fun h => ⟨h, isEmptyElim⟩⟩

lemma normPress_empty [IsEmpty α] (M : α → Mask) (x : α → Signal R L X) :
    T.normPress P t M x w = T.press P t w := by
  rw [normPress, finsum_of_isEmpty, EReal.coe_zero, sub_zero, press_masks_empty _ _ ht]

/-- Normalized pressure is invariant under reindexing masks. -/
lemma normPress_equiv (e : α ≃ β)
    {M : α → Mask} {x : α → Signal R L X} {N : β → Mask} {y : β → Signal R L X}
    (hM : ∀ i, M i = N (e i)) (hx : ∀ i, x i = y (e i)) :
    T.normPress P t M x w = T.normPress P t N y w := by
  obtain rfl : M = (fun i => N (e i)) := funext hM
  obtain rfl : x = y ∘ e := funext hx
  unfold normPress
  congr 1
  · let d := Equiv.sumCongr (.refl X) (Equiv.sigmaCongrLeft (β := fun i => (N i).Y) e)
    apply (Law.at_scale P ht).press_yoneda d
    · rw [BoseWeight.rename_rename]; rfl
    · intro Z _ V f hf
      rw [masks_embeds_iff (hf.comp d.injective), masks_embeds_iff hf]
      rw [e.surjective.forall]
      rfl
  · exact congrArg _ (finsum_comp_equiv e (f := fun i => (N i).dummy t))

/-- Compute family pressure recursively, peeling off one mask. -/
lemma normPress_option (M : Option α → Mask) (x : Option α → Signal R L X) :
    T.normPress P t M x w =
      (T.mask (M none) (x none)).normPress P t
        (fun i => M (some i)) (fun i => Signal.rename Sum.inl (x (some i)))
        (BoseWeight.rename Sum.inl w) -
      (↑((M none).dummy t) : EReal) := by
  let := Fintype.ofFinite α
  rw [normPress_eq, Fintype.sum_option, sub_sum, normPress_eq]
  congr 2
  let e := (Equiv.sumCongr (.refl X) (sigmaOption (fun i => (M i).Y))).trans
    (.symm (.sumAssoc _ _ _))
  apply (Law.at_scale P ht).press_yoneda e
  · rw [BoseWeight.rename_rename, BoseWeight.rename_rename]; rfl
  · intro Z _ V f hf
    rw [masks_embeds_iff (hf.comp e.injective), masks_embeds_iff hf,
      mask_embeds_iff (hf.comp Sum.inl_injective)]
    simp only [Option.forall, Signal.rename_rename, and_assoc]
    rfl

lemma normPress_split (M : α → Mask) (x : α → Signal R L X) (i : α) :
    T.normPress P t M x w =
      (T.mask (M i) (x i)).normPress P t
        (fun j : {j // j ≠ i} => M j) (fun j => Signal.rename Sum.inl (x j))
        (BoseWeight.rename Sum.inl w) -
      (↑((M i).dummy t) : EReal) := by
  classical
  let e := Equiv.optionSubtypeNe i
  rw [← T.normPress_equiv P ht w e (M := M ∘ e) (x := x ∘ e) (fun _ => rfl) (fun _ => rfl)]
  exact T.normPress_option P ht w (M ∘ e) (x ∘ e)

/-- Two families can be applied in either order (all inputs
signals in the original system). -/
lemma press_masks_masks_comm
    (M : α → Mask) (x : α → Signal R L X) (N : β → Mask) (y : β → Signal R L X) :
    ((T.masks M x).masks N (fun j => Signal.rename Sum.inl (y j))).press P t
        (BoseWeight.rename Sum.inl (BoseWeight.rename Sum.inl w)) =
      ((T.masks N y).masks M (fun i => Signal.rename Sum.inl (x i))).press P t
        (BoseWeight.rename Sum.inl (BoseWeight.rename Sum.inl w)) := by
  let e := swapRight X (Σ i, (M i).Y) (Σ j, (N j).Y)
  apply (Law.at_scale P ht).press_yoneda e
  · simp only [BoseWeight.rename_rename]
    rfl
  · intro Z _ V f hf
    have h := hf.comp e.injective
    rw [masks_embeds_iff h, masks_embeds_iff (h.comp Sum.inl_injective),
      masks_embeds_iff hf, masks_embeds_iff (hf.comp Sum.inl_injective)]
    simp only [Signal.rename_rename, and_assoc]
    exact and_congr_right' and_comm

lemma press_masks_mask_comm
    (M : α → Mask) (x : α → Signal R L X) (N : Mask) (y : Signal R L X) :
    ((T.masks M x).mask N (Signal.rename Sum.inl y)).press P t
        (BoseWeight.rename Sum.inl (BoseWeight.rename Sum.inl w)) =
      ((T.mask N y).masks M (fun i => Signal.rename Sum.inl (x i))).press P t
        (BoseWeight.rename Sum.inl (BoseWeight.rename Sum.inl w)) := by
  let e := swapRight X (Σ i, (M i).Y) N.Y
  apply (Law.at_scale P ht).press_yoneda e
  · simp only [BoseWeight.rename_rename]
    rfl
  · intro Z _ V f hf
    have h := hf.comp e.injective
    rw [mask_embeds_iff h, masks_embeds_iff (h.comp Sum.inl_injective),
      masks_embeds_iff hf, mask_embeds_iff (hf.comp Sum.inl_injective)]
    simp only [Signal.rename_rename, and_assoc]
    exact and_congr_right' and_comm

/-- Split off an arbitrary mask to be applied last. -/
lemma press_masks_split (M : α → Mask) (x : α → Signal R L X) (i : α) :
    (T.masks M x).press P t (BoseWeight.rename Sum.inl w) =
      ((T.masks (fun j : {j // j ≠ i} => M j) (fun j => x j)).mask (M i)
        (Signal.rename Sum.inl (x i))).press P t
        (BoseWeight.rename Sum.inl (BoseWeight.rename Sum.inl w)) := by
  classical
  let := Fintype.ofFinite α
  rw [press_masks_mask_comm _ _ ht]
  have h := T.normPress_split P ht w M x i
  rw [normPress_eq, normPress_eq, ← sub_sum,
    ← Fintype.sum_eq_add_sum_subtype_ne (fun j => (M j).dummy t) i] at h
  simpa only [EReal.sub_add_cancel] using
    congrArg (· + (↑(∑ j, (M j).dummy t) : EReal)) h

end
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Mask_Compare
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_sideProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.powers_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_unit _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pricing.adjust_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Normalization and comparison for mask families

The lower mask law means that, after subtracting each dummy cost,
adding masks can only increase pressure. This gives a comparison
principle: to bound normalized pressure for a family `M` in terms of
that of `N`, it suffices to bound `M` relative to a system with `N`
already present.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

variable {R K L X α β : Type} [CommRing R] [Field K]
  [Finite L] [Finite X] [Finite α] [Finite β]
  [Mask.Law] (T : Bose R L X) (P : Pricing R K) {t : ℝ} (ht : 0 < t) (w : BoseWeight K L X)
  (M : α → Mask) (x : α → Signal R L X) (N : β → Mask) (y : β → Signal R L X)

include ht

lemma press_le_normPress : T.press P t w ≤ T.normPress P t M x w := by
  induction h : Nat.card α using Nat.strong_induction_on generalizing X α with
  | h n ih =>
    cases isEmpty_or_nonempty α with
    | inl _ => exact le_of_eq (T.normPress_empty P ht w M x).symm
    | inr hα =>
      obtain ⟨i⟩ := hα
      rw [T.normPress_split P ht w M x i, EReal.le_sub_iff_add_le (by simp) (by simp)]
      have hlt : Nat.card {j // j ≠ i} < n := by
        rw [← h]
        exact Finite.card_subtype_lt fun hi => hi rfl
      exact (Mask.Law.lower T P ht w _ _).trans (ih _ hlt _ _ _ _ rfl)

lemma normPress_add_le :
    T.normPress P t M x w + (↑(∑ᶠ j, (N j).dummy t) : EReal) ≤
      (T.masks N y).normPress P t M (fun i => Signal.rename Sum.inl (x i))
        (BoseWeight.rename Sum.inl w) := by
  rw [normPress, normPress, ← press_masks_masks_comm _ _ ht,
    sub_eq_add_neg, add_right_comm, ← sub_eq_add_neg]
  refine EReal.sub_le_sub ?_ le_rfl
  exact EReal.add_le_of_le_sub ((T.masks M x).press_le_normPress P ht _ N _)

/-- Compare two families by adding one family to a system with the other. -/
lemma normPress_compare {C : EReal}
    (h : (T.masks N y).normPress P t M (fun i => Signal.rename Sum.inl (x i))
        (BoseWeight.rename Sum.inl w) ≤
      (T.masks N y).press P t (BoseWeight.rename Sum.inl w) + C) :
    T.normPress P t M x w ≤ T.normPress P t N y w + C := by
  conv_rhs => lhs; rw [normPress]
  rw [sub_eq_add_neg, add_right_comm, ← sub_eq_add_neg,
    EReal.le_sub_iff_add_le (by simp) (by simp)]
  exact (T.normPress_add_le P ht w M x N y).trans h

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_MaskPrice_Basic
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_profile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_sideProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.powers_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_unit _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_toPL _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.loweredDual_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_dual _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pricing.adjust_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.center_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_id _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_empty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copy_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copy_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.expand_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.has_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.join_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.join_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.map_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.map_id _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_finset_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.separates_map_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_layout _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_map _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.norm_axis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Real-valuedness and basic properties of mask price

Negative profile at zero ensures real-values: upper bound by the mask law
with the read from the full label at zero, lower bound general.
-/

section

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Pricing

variable {R K L α : Type} [CommRing R] [Field K] [Finite L] [Nonempty L]

lemma maskPrice_empty [Bose.Law] [Finite α] [IsEmpty α]
    (P : Pricing R K) {t : ℝ} (ht : 0 < t) (V : View Plane L)
    (M : α → Mask) (x : α → L → R) :
    P.maskPrice t V M x = P.price.center V := by
  rw [maskPrice, Bose.normPress_empty _ _ ht, (Bose.Law.at_scale P ht).press_empty,
    EReal.toReal_coe]

variable [Mask.Law] (P : Pricing R K) {t : ℝ} (ht : 0 < t)
  (V : View Plane L) {M : α → Mask} (hM : ∀ i, (M i).profile 0 < 0) (x : α → L → R)
include ht

private lemma lower [Finite α] (M : α → Mask) (x : α → L → R) :
    ↑(P.price.center V) ≤ (Bose.empty R V).normPress P t M (fun i => Signal.C (x i)) := by
  rw [← (Bose.Law.at_scale P ht).press_empty]
  exact Bose.press_le_normPress _ _ ht _ _ _

include hM

private lemma finite_aux [Finite α] :
    ((Bose.empty R V).masks M (fun i => Signal.C (x i))).press P t
      (BoseWeight.rename Sum.inl 1) ≠ ⊤ := by
  induction h : Nat.card α using Nat.strong_induction_on generalizing α with
  | h n ih =>
    cases isEmpty_or_nonempty α with
    | inl _ =>
      rw [Bose.press_masks_empty _ _ ht, (Bose.Law.at_scale P ht).press_empty]
      simp
    | inr hα =>
      obtain ⟨i⟩ := hα
      rw [Bose.press_masks_split _ _ ht _ _ _ i, Signal.rename_C]
      apply ne_top_of_le_ne_top _ (Mask.Law.upper _ P ht _ _ (.tap (Bose.Taps.center _))
        (by simpa using hM i))
      refine EReal.add_ne_top (EReal.add_ne_top ?_ (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
      have hlt : Nat.card {j // j ≠ i} < n := by
        rw [← h]
        exact Finite.card_subtype_lt fun hi => hi rfl
      exact ih _ hlt (M := fun j : {j // j ≠ i} => M j) (fun j => hM j) (fun j => x j) rfl

lemma coe_maskPrice [Finite α] :
    (↑(P.maskPrice t V M x) : EReal) =
      (Bose.empty R V).normPress P t M (fun i => Signal.C (x i)) := by
  refine EReal.coe_toReal ?_ ((EReal.bot_lt_coe _).trans_le (lower P ht V M x)).ne'
  rw [Bose.normPress, sub_eq_add_neg]
  exact EReal.add_ne_top (finite_aux P ht V hM x) (by simp)

lemma press_maskBose [Fintype α] :
    (V.maskBose M x).press P t = (↑(P.maskPrice t V M x + ∑ i, (M i).dummy t) : EReal) := by
  rw [EReal.coe_add, coe_maskPrice P ht V hM, Bose.normPress_eq, EReal.sub_add_cancel, map_one]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Pricing
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_PL_Cvx
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

lemma cvx_sup'_pl {s : Finset Pair} (hs : s.Nonempty) :
    (s.sup' hs Pair.pl).Cvx := ⟨_, _, rfl⟩

/-! ### Recession -/

open Filter Topology

end PL
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_PL_Match
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_profile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_sideProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_toPL _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.loweredDual_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideFacet_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideFacet_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_dual _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pricing.adjust_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.norm_axis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Matching affine pairs

For finite sets of pairs `s` and `t`, Fourier--Motzkin elimination supplies a
finite set of matches in the convex hulls (`Pair.matching`). Any upper bound on
the matched evaluations at `X` can be realized as an upper bound for all
`p ∈ s`, `q ∈ t` on a common splitting `P + Q = X` of the momentum. We'll use it
both for exact infimal convolution and to recognize affine minorants of finite
maxima (needed to interpolate taps).
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis


namespace Pair

variable {s : Finset Pair}

/-- Any pair below an envelope is dominated by interpolation in the convex
hull (same site, possibly lower intercept). -/
lemma dominated_of_le {a : Pair} (hs : s.Nonempty) (ha : a.pl ≤ s.sup' hs Pair.pl) :
    ∃ p ∈ convexHull ℝ (s : Set Pair), p.site = a.site ∧ a.b ≤ p.b := by
  let q : Pair := ⟨a.site, -a.b⟩
  obtain ⟨u, hu, elim⟩ := matching s {q}
  -- If all matches cost at most `r` at zero, then `0 ≤ r` by elimination.
  have h (r) (hr : ∀ x ∈ u, x.1 0 + x.2.b ≤ r) : 0 ≤ r := by
    obtain ⟨P, Q, e, h⟩ := elim 0 r hr
    have he : Q = -P := by linear_combination (norm := abel) e
    subst Q
    have hp := ha P
    rw [PL.sup'_apply] at hp
    obtain ⟨p, hp', hp⟩ := (Finset.le_sup'_iff hs).mp hp
    specialize h p hp' q (Finset.mem_singleton_self _)
    have : q (-P) = -a P := by simp [q, apply_def] <;> ring
    rw [this] at h
    change a P ≤ p P at hp
    linarith only [h, hp]
  have hn : u.Nonempty := by
    by_contra hempty
    specialize h (-1) (fun _ hx => (hempty ⟨_, hx⟩).elim)
    linarith
  obtain ⟨x, hx, hmax⟩ := u.exists_max_image (fun x => x.1 0 + x.2.b) hn
  specialize h _ hmax
  obtain ⟨h₁, h₂, he⟩ := hu x hx
  have hq : x.2 = q := by simpa using h₂
  rw [hq] at h he
  exact ⟨_, h₁, he, sub_nonneg.mp (by simpa [q, sub_eq_add_neg] using h)⟩

lemma mem_of_le {A : Set Pair} (hA : Convex ℝ A)
    (down : ∀ x a b, b ≤ a → Pair.mk x a ∈ A → Pair.mk x b ∈ A)
    (hs : s.Nonempty) (h : (s : Set Pair) ⊆ A)
    {p : Pair} (hp : p.pl ≤ s.sup' hs Pair.pl) : p ∈ A := by
  obtain ⟨q, hq, e, hb⟩ := dominated_of_le hs hp
  apply down p.site q.b p.b hb
  rw [← e]
  exact convexHull_min h hA hq

lemma pl_le_iff (p q : Pair) :
    p.pl ≤ q.pl ↔ p.site = q.site ∧ p.b ≤ q.b := by
  constructor
  · intro h
    obtain ⟨r, hr, he, hb⟩ := dominated_of_le (a := p) (Finset.singleton_nonempty q) (by simpa)
    have : r = q := by simpa using hr
    subst r
    exact ⟨he.symm, hb⟩
  · rintro ⟨he, hb⟩ P
    simpa [apply_def, he]

end Pair
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Bose_TapPL
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tap/read calculus

Elementary sums and powers of reads and tapped reads. In particular in
characteristic `p`, we can raise an arbitrary read to a `p`-power.
Also, closure of tapped reads under maxima and products.
-/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

open OAI.NumberTheory.Transcendence.Tensor

variable {R L X : Type} [CommRing R] {T : Bose R L X}
  {x y : Signal R L X} {f g : PL} {ι : Type*}

/-! ## Sums and comparisons -/

lemma Read.sup' {s : Finset ι} (hs : s.Nonempty) {f : ι → PL}
    (h : ∀ i ∈ s, T.Read x (f i)) : T.Read x (s.sup' hs f) :=
  Finset.sup'_induction hs _ (fun _ h₁ _ h₂ => h₁.sup h₂) h

lemma Read.zero (f : PL) : T.Read 0 f := by
  induction f using PL.induction with
  | pair a => exact .tap (.zero a)
  | sup _ _ h h' => exact h.sup h'
  | inf _ _ h _ => exact h.mono inf_le_left

lemma Read.add_same (hx : T.Read x f) (hy : T.Read y f) :
    T.Read (x + y) f :=
  (hx.add hy).mono (le_inf le_rfl le_rfl)

lemma Read.sum {s : Finset ι} {z : ι → Signal R L X}
    (h : ∀ i ∈ s, T.Read (z i) f) : T.Read (∑ i ∈ s, z i) f :=
  Finset.sum_induction _ (fun x => T.Read x f) (fun _ _ => Read.add_same) (.zero f) h

namespace Tapped

/-- A tapped read implies a read. -/
lemma read (hx : T.Tapped x f) : T.Read x f := by
  obtain ⟨⟨s, hs, rfl⟩, h⟩ := hx
  exact .sup' hs fun _ ha => .tap (h _ (Finset.le_sup' _ ha))

end Tapped

/-! ## Powers -/

/-! ## Maxima and products of tapped reads -/

lemma Taps.tapped {a : Pair} (hx : T.Taps x a) : T.Tapped x a.pl := by
  refine ⟨a.cvx, fun b hb => ?_⟩
  obtain ⟨e, h⟩ := (b.pl_le_iff a).mp hb
  change T.Taps x ⟨b.site, b.b⟩
  rw [e]
  exact hx.lower h

/-- A finite set of taps gives all taps under the corresponding profile.
Uses the downward convex hull characterization. -/
lemma tapped_sup'_pl {s : Finset Pair} (hs : s.Nonempty) (h : ∀ a ∈ s, T.Taps x a) :
    T.Tapped x (s.sup' hs Pair.pl) :=
  ⟨PL.cvx_sup'_pl hs, fun _ ha =>
    Pair.mem_of_le (A := {a | T.Taps x a})
      (fun _ ha _ hb _ _ => Taps.convex ha hb)
      (fun _ _ _ hab ha => Taps.lower ha hab) hs (fun {_} => h _) ha⟩

lemma Tapped.sup (hf : T.Tapped x f) (hg : T.Tapped x g) :
    T.Tapped x (f ⊔ g) := by
  classical
  obtain ⟨s, hs, rfl⟩ := hf.1
  obtain ⟨u, hu, rfl⟩ := hg.1
  rw [← Finset.sup'_union hs hu]
  refine tapped_sup'_pl _ fun a ha => ?_
  rcases Finset.mem_union.mp ha with ha | ha
  · exact hf.2 a (Finset.le_sup' _ ha)
  · exact hg.2 a (Finset.le_sup' _ ha)

lemma Tapped.finSup [Finite ι] [Nonempty ι] {f : ι → PL}
    (h : ∀ i, T.Tapped x (f i)) : T.Tapped x (finSup f) :=
  finSup_induction (fun _ _ => Tapped.sup) h

lemma Read.finSup [Finite ι] [Nonempty ι] {f : ι → PL}
    (h : ∀ i, T.Read x (f i)) : T.Read x (finSup f) :=
  finSup_induction (fun _ _ => Read.sup) h

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Mask_Read
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reading from applied masks

For each clause we can read its share at the corresponding profile,
indeed by taps because the clause is convex. Thus we can read
the input signal at the whole mask profile.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {R L X : Type} [CommRing R]

namespace Mask.Applied

variable {M : Mask} {T : Bose R L X} {j : M.Y → X} {z : Signal R L X}
  (h : M.Applied T j z)

include h

lemma tappedShare (c : Option M.Y) :
    T.Tapped (M.share j z c) (M.clause c) := by
  cases c with
  | none => exact Bose.Tapped.finSup fun i => (h.head i).tapped
  | some y => exact Bose.Tapped.finSup fun i => (h.sideFacet y i).tapped

lemma read : T.Read z M.profile := by
  rw [← M.sum_share j z]
  exact .sum fun c _ => (h.tappedShare c).read.mono (finInf_le M.clause c)

end Mask.Applied

namespace Bose

variable {α : Type} [Finite α] (T : Bose R L X)

lemma read_mask (M : Mask) (z : Signal R L X) :
    (T.mask M z).Read (Signal.rename Sum.inl z) M.profile :=
  (T.applied_mask M z).read

end Bose
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_MaskPrice_Read
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading genuine signals from a family of masks -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {R L α : Type} [CommRing R] [Finite α]
variable (V : View Plane L) (M : α → Mask) (x : α → L → R)

lemma applied_maskBose (i : α) :
    (M i).Applied (V.maskBose M x) (fun y => Sum.inr ⟨i, y⟩) (Signal.C (x i)) := by
  simpa only [Signal.rename_C] using
    (Bose.empty R V).applied_masks M (fun j => Signal.C (x j)) i

lemma read_maskBose (i : α) :
    (V.maskBose M x).Read (Signal.C (x i)) (M i).profile :=
  (V.applied_maskBose M x i).read

end OAI.NumberTheory.ExtendedRiemannHypothesis.View
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Mask_Affine
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_profile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_sideProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_toPL _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.loweredDual_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.share_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.share_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_dual _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pricing.adjust_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.norm_axis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Translating and scaling masks
-/

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Mask

variable (M : Mask)

/-!
We prove formulas for profiles pointwise to reuse monotonicity.
-/

lemma shift_sideFacet (c : ℝ) (y : M.Y) (j : Option (M.J y)) :
    (M.shift c).sideFacet y j = M.sideFacet y j + ⟨0, c⟩ := by
  cases j <;> rfl

@[simp]
lemma shift_sideProfile_apply (c : ℝ) (y : M.Y) (x : Plane) :
    (M.shift c).sideProfile y x = M.sideProfile y x + c := by
  simp only [sideProfile, PL.finSup_apply]
  rw [monotone_finSup (show Monotone (· + c) from fun _ _ h => add_le_add_left h _)]
  simp [shift_sideFacet]

@[simp]
lemma shift_clause_apply (c : ℝ) (k : Option M.Y) (x : Plane) :
    (M.shift c).clause k x = M.clause k x + c := by
  cases k with
  | none => exact M.shift_headProfile_apply c x
  | some y => exact M.shift_sideProfile_apply c y x

@[simp]
lemma shift_profile_apply (c : ℝ) (x : Plane) :
    (M.shift c).profile x = M.profile x + c := by
  simp only [profile, PL.finInf_apply]
  rw [monotone_finInf (show Monotone (· + c) from fun _ _ h => add_le_add_left h _)]
  simp

lemma dummyProfile_apply (x : Plane) :
    M.dummyProfile x =
      M.headProfile x - M.profile x + ∑ y, (M.sideProfile y x - M.row y x) := by
  simp [dummyProfile]

@[simp]
lemma shift_dummyProfile (c : ℝ) :
    (M.shift c).dummyProfile = M.dummyProfile := by
  ext x
  simp [dummyProfile_apply]

lemma shift_tapLoc (c : ℝ) (k : M.Tap) :
    (M.shift c).tapLoc k = M.tapLoc k + ⟨0, c⟩ := by
  cases k <;> rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Mask
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Measure_Hinge
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_profile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_sideProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_toPL _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.loweredDual_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_clause_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_dummyProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_profile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_sideProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideFacet_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideFacet_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_dual _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pricing.adjust_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.norm_axis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Hinge sums and Bose integrability

For a hinge `P ↦ (p P)⁺` vanishing near zero (`p.b < 0`),
`integral_pair_bose` gives the explicit Bose integral (hinge formula).
Finite sums of such hinges are likewise integrable, and can serve as
majorants for other functions of linear growth vanishing near zero.
-/

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Real Filter MeasureTheory
open scoped Topology RealInnerProductSpace
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open BoseMeasure

section

variable {p : Pair} {t : ℝ}

namespace BoseMeasure

namespace IsSum

variable {f : PL}

theorem nonneg (hf : IsSum f) : 0 ≤ f := by
  induction hf with
  | zero => exact le_rfl
  | hinge _ => exact posPart_nonneg _
  | add _ _ ih jh => exact add_nonneg ih jh

end IsSum

/-! ### Four-hinge buffer -/

local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

private theorem buffer_apply (a : ℝ) (P : Plane) :
    buffer a P = ∑ i, ((⟪e i, P⟫ - a)⁺ + (⟪-e i, P⟫ - a)⁺) := by
  rw [buffer, PL.sum_apply]
  simp [posPart_def, sub_eq_add_neg]

variable {a : ℝ} {P : Plane}

theorem buffer_sum (ha : 0 < a) : IsSum (buffer a) := by
  rw [buffer, Fin.sum_univ_two]
  exact .add (.add (.hinge (neg_neg_of_pos ha)) (.hinge (neg_neg_of_pos ha)))
    (.add (.hinge (neg_neg_of_pos ha)) (.hinge (neg_neg_of_pos ha)))

/-- Buffer pays at least half the norm past radius `4*a`. -/
theorem buffer_bound (h : 4 * a ≤ ‖P‖) : ‖P‖ ≤ 2 * buffer a P := by
  have : ‖P‖ ≤ buffer a P + 2 * a := by
    nth_rw 1 [← (e).sum_repr' P]
    refine (norm_sum_le ..).trans ?_
    rw [buffer_apply, show 2*a = ∑ _i : Fin 2, a by simp, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_smul, (e).norm_eq_one, mul_one, Real.norm_eq_abs, inner_neg_left]
    generalize ⟪e i, P⟫ = x
    exact abs_le'.mpr ⟨by linarith [le_posPart (x-a), posPart_nonneg (-x-a)],
      by linarith [le_posPart (-x-a), posPart_nonneg (x-a)]⟩
  linarith

/-- Any function vanishing near the origin, of at most linear growth, can be
majorized by a scaled four-hinge buffer. -/
theorem exists_buffer {f : Plane → ℝ}
    (hz : ∀ᶠ P in 𝓝 0, f P = 0) (hg : ∃ C, ∀ P, f P ≤ C * (1 + ‖P‖)) :
    ∃ a > 0, ∃ c ≥ 0, ∀ P, f P ≤ c * buffer a P := by
  obtain ⟨C, hC⟩ := hg
  have hC0 : 0 ≤ C := by simpa [hz.self_of_nhds] using hC 0
  obtain ⟨r, hr, hz⟩ := Metric.eventually_nhds_iff.mp hz
  have ha : 0 < r/4 := by positivity
  refine ⟨r/4, ha, C * (1/r + 1) * 2, by positivity, fun P => ?_⟩
  rcases lt_or_ge ‖P‖ r with h | h
  · rw [hz (by simpa using h)]
    exact mul_nonneg (by positivity) ((buffer_sum ha).nonneg P)
  calc
    f P ≤ C * (1 + ‖P‖) := hC _
    _ ≤ C * ((1/r + 1) * ‖P‖) := by
      apply mul_le_mul_of_nonneg_left _ hC0
      field_simp
      linarith
    _ ≤ C * ((1/r + 1) * (2 * buffer (r/4) P)) := by
      gcongr
      exact buffer_bound (by linarith)
    _ = _ := by ring

theorem exists_sum {f : Plane → ℝ}
    (hz : ∀ᶠ P in 𝓝 0, f P = 0) (hg : ∃ C, ∀ P, f P ≤ C * (1 + ‖P‖)) :
    ∃ s, IsSum s ∧ f ≤ s := by
  obtain ⟨_, ha, _, hc, h⟩ := exists_buffer hz hg
  exact ⟨_, (buffer_sum ha).smul hc, h⟩

theorem norm_le (f : PL) (hz : f 0 = 0) :
    ∃ C ≥ 0, ∀ P, ‖f P‖ ≤ C * ‖P‖ := by
  obtain ⟨C, h⟩ := f.exists_lipschitz
  exact ⟨C, C.coe_nonneg, fun P => by simpa [hz] using h.dist_le_mul P 0⟩

theorem linear_growth (f : PL) (hz : f 0 = 0) :
    ∃ C, ∀ P, ‖f P‖ ≤ C * (1 + ‖P‖) := by
  obtain ⟨C, hc, h⟩ := norm_le f hz
  exact ⟨C, fun P => (h P).trans (by gcongr; linarith)⟩

end BoseMeasure

/-- Bose integrability from vanishing near zero and at-most-linear growth. -/
theorem integrable_bose_of_le {f : Plane → ℝ} (hm : Measurable f)
    (hz : ∀ᶠ P in 𝓝 0, f P = 0) (hg : ∃ C, ∀ P, ‖f P‖ ≤ C * (1 + ‖P‖)) (t : ℝ) :
    Integrable f (bose t) := by
  obtain ⟨_, hs, h⟩ := exists_sum (f := fun P => ‖f P‖)
    (hz.mono fun _ h => norm_eq_zero.mpr h) hg
  exact (hs.integrable t).mono' hm.aestronglyMeasurable (Eventually.of_forall h)

/-- A PL function vanishing near zero is Bose integrable. -/
theorem PL.integrable_bose (h : PL) (h0 : ∀ᶠ P in 𝓝 0, h P = 0) (t : ℝ) :
    Integrable h (bose t) :=
  integrable_bose_of_le h.continuous.measurable h0 (linear_growth h h0.self_of_nhds) t

end

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Mask_Integrable
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_profile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_sideProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_toPL _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.loweredDual_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.share_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.share_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_dual _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pricing.adjust_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.norm_axis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integrability for masks

The strict conditions at the origin ensure that the pressure
increments estimated by profiles have integrable Bose kernels,
despite the singularity of the measure.
-/

section

open Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

lemma PL.eventually_lt {f g : PL} {x : OAI.NumberTheory.Transcendence.Tensor.Plane} (h : f x < g x) :
    ∀ᶠ p in 𝓝 x, f p < g p :=
  f.continuous.continuousAt.eventually_lt g.continuous.continuousAt h

lemma PL.integrable_excess {f g : PL} (h : f 0 < g 0) (t : ℝ) :
    Integrable (fun p => (f p - g p)⁺) (bose t) := by
  apply ((f - g) ⊔ 0).integrable_bose _ t
  filter_upwards [eventually_lt h] with p hp
  exact posPart_eq_zero.mpr (sub_nonpos.mpr hp.le)

namespace Mask

variable (M : Mask)

lemma eventually_sideProfile (y : M.Y) :
    ∀ᶠ p in 𝓝 0, M.sideProfile y p = M.row y p := by
  have h : ∀ᶠ p in 𝓝 0, ∀ j, (M.side y j).pl p < (M.row y).pl p :=
    eventually_all.mpr fun j => PL.eventually_lt (by simpa using M.side_lt y j)
  filter_upwards [h] with p hp
  refine le_antisymm ?_ (M.row_le y p)
  rw [sideProfile, PL.finSup_apply]
  apply finSup_le
  rintro (_|j)
  · exact le_rfl
  · exact (hp j).le

lemma eventually_profile : ∀ᶠ p in 𝓝 0, M.profile p = M.headProfile p := by
  have h : ∀ᶠ p in 𝓝 0, ∀ y, M.headProfile p < M.sideProfile y p :=
    eventually_all.mpr fun y => PL.eventually_lt (by simpa using M.headProfile_lt y)
  filter_upwards [h] with p hp
  refine le_antisymm (M.profile_le_head p) ?_
  rw [profile, PL.finInf_apply]
  apply le_finInf
  rintro (_|y)
  · exact le_rfl
  · exact (hp y).le

lemma integrable_dummyProfile (t : ℝ) : Integrable M.dummyProfile (bose t) := by
  apply M.dummyProfile.integrable_bose _ t
  filter_upwards [M.eventually_profile, eventually_all.mpr M.eventually_sideProfile]
    with p hp hs
  simp [dummyProfile_apply, hp, hs]

end Mask
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Mask_Envelope
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_profile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_sideProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.norm_axis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Upper envelopes for mask families

A single nonnegative function (budget) can cover several masks
on the same signal: charge at most the integral of the budget,
not the sum of separate bounds. More generally we allow an arbitrary
finite collection of budgets each earmarked for a particular signal.
Each mask is either covered by an existing read, or by such a read
together with one budget for the signal.

We also give simpler formulations with an individual upper bound
for each mask, or when every mask is already covered by the existing
reads. In each case we can use as reference system either the base
system or the one after applying another family.
-/

open OAI.NumberTheory.Transcendence.Tensor MeasureTheory

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

variable {R K L X α β γ : Type} [CommRing R] [Field K] [Fintype γ]

-- Charge an expense to a budget. `can j` indicates budgets
-- earmarked for this signal. If no charge needed, no update.
private lemma charge {μ : Measure Plane} {b : γ → Plane → ℝ} {d : Plane → ℝ}
    (can : γ → Prop) (hb : ∀ j, Integrable (b j) μ) (hpos : ∀ j p, 0 ≤ b j p)
    (hd : Integrable d μ) (h : d = 0 ∨ ∃ j, can j ∧ d ≤ b j) :
    ∃ b' : γ → Plane → ℝ, (∀ j, Integrable (b' j) μ) ∧ (∀ j p, 0 ≤ b' j p) ∧
      (∀ j, b' j = b j ∨ can j ∧ b' j = b j - d) ∧
      (∫ p, d p ∂μ) + ∑ j, ∫ p, b' j p ∂μ = ∑ j, ∫ p, b j p ∂μ := by
  classical
  rcases h with rfl | ⟨j, hj, hj'⟩
  · exact ⟨b, hb, hpos, fun _ => .inl rfl, by simp⟩
  refine ⟨fun k => if k = j then b k - d else b k, ?_, ?_, ?_, ?_⟩ <;> beta_reduce
  · intro k
    split
    · exact (hb k).sub hd
    · exact hb k
  · intro k
    split
    · subst k
      exact fun p => sub_nonneg.mpr (hj' p)
    · exact hpos k
  · intro k
    split
    · subst k
      exact .inr ⟨hj, rfl⟩
    · exact .inl rfl
  · conv_lhs => rhs; rw [Fintype.sum_eq_add_sum_subtype_ne _ j]
    conv_rhs => rw [Fintype.sum_eq_add_sum_subtype_ne _ j]
    rw [ite_eq_left rfl, integral_sub' (hb j) hd, ← add_assoc, add_sub_cancel]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => by rw [ite_eq_right k.prop])

private lemma peel [Finite α] {t : ℝ} {b : γ → Plane → ℝ} {z : γ → Signal R L X}
    {T : Bose R L X} {M : α → Mask} {x : α → Signal R L X}
    (hb : ∀ j, Integrable (b j) (bose t)) (hpos : ∀ j p, 0 ≤ b j p)
    (hr : ∀ k, T.Covered (M k) (x k) b z) (i : α) :
    ∃ (G : PL) (b' : γ → Plane → ℝ), T.Read (x i) G ∧ (M i).profile 0 < G 0 ∧
      ((∫ p, ((M i).profile p - G p)⁺ ∂bose t) + ∑ j, ∫ p, b' j p ∂bose t =
        ∑ j, ∫ p, b j p ∂bose t) ∧
      (∀ j, Integrable (b' j) (bose t)) ∧ (∀ j p, 0 ≤ b' j p) ∧
      ∀ k, (T.mask (M i) (x i)).Covered (M k) (Signal.rename Sum.inl (x k)) b'
        (fun j => Signal.rename Sum.inl (z j)) := by
  unfold Covered at *
  choose g hg hlt hcover using hr
  -- Combine the reads of this signal.
  have : Nonempty {k // x k = x i} := ⟨⟨i, rfl⟩⟩
  let G := finSup (fun k : {k // x k = x i} => g k)
  have hG : T.Read (x i) G := .finSup fun k => by
    have hh := hg k
    rw [k.prop] at hh
    exact hh
  have hle (k) (hk : x k = x i) : g k ≤ G :=
    le_finSup (fun k : {k // x k = x i} => g k) ⟨k, hk⟩
  have hzero := (hlt i).trans_le (hle i rfl 0)
  -- Pay only the excess over G.
  let d := fun p => ((M i).profile p - G p)⁺
  have hc : d = 0 ∨ ∃ j, x i = z j ∧ d ≤ b j := by
    rcases hcover i with h | ⟨j, hx, h⟩
    · left
      exact funext fun p => posPart_eq_zero.mpr (sub_nonpos.mpr ((h p).trans (hle i rfl p)))
    · right
      refine ⟨j, hx, fun p => max_le (sub_le_iff_le_add'.mpr ?_) (hpos j p)⟩
      exact (h p).trans (add_le_add_left (hle i rfl p) _)
  obtain ⟨b', hb', hpos', hupd, hsum⟩ := charge (fun j => x i = z j) hb hpos
    (PL.integrable_excess hzero t) hc
  refine ⟨G, b', hG, hzero, hsum, hb', hpos', fun k => ?_⟩
  have e := T.embeds_mask (M i) (x i)
  rcases hcover k with h | ⟨j, hx, h⟩
  · exact ⟨g k, e.read (hg k), hlt k, .inl h⟩
  rcases hupd j with hb | ⟨hj, hb⟩
  · exact ⟨g k, e.read (hg k), hlt k, .inr ⟨j, congrArg _ hx, hb.symm ▸ h⟩⟩
  -- Strengthened read covers the mask with the reduced budget.
  have hk : x k = x i := hx.trans hj.symm
  refine ⟨G ⊔ (M i).profile, ?_, ?_, .inr ⟨j, congrArg _ hx, ?_⟩⟩
  · rw [hk]
    exact .sup (e.read hG) (T.read_mask _ _)
  · exact (hlt k).trans_le ((hle k hk 0).trans (le_max_left _ _))
  · intro p
    have hd : G p + d p = max (G p) ((M i).profile p) := by
      change _ + max _ 0 = _
      rw [add_max, add_zero, add_sub_cancel, max_comm]
    rw [PL.sup_apply, hb, Pi.sub_apply, ← hd, add_assoc, add_sub_cancel]
    exact (h p).trans (add_le_add_left (hle k hk p) _)

section

variable [Finite L] [Finite X] [Finite β] [Mask.Law]
  (T : Bose R L X) (P : Pricing R K) {t : ℝ} (ht : 0 < t) (w : BoseWeight K L X)
  (M : α → Mask) (x : α → Signal R L X) (N : β → Mask) (y : β → Signal R L X)

include ht

/-- Budget upper bound relative to the base system. -/
lemma normPress_le_base_budget [Finite α] {b : γ → Plane → ℝ} (z : γ → Signal R L X)
    (hb : ∀ j, Integrable (b j) (bose t)) (hpos : ∀ j p, 0 ≤ b j p)
    (hr : ∀ i, ∃ g, T.Read (x i) g ∧ (M i).profile 0 < g 0 ∧
      ((M i).profile ≤ g ∨ ∃ j, x i = z j ∧ ∀ p, (M i).profile p ≤ g p + b j p)) :
    T.normPress P t M x w ≤ T.press P t w + (↑(∑ j, ∫ p, b j p ∂bose t) : EReal) := by
  induction h : Nat.card α using Nat.strong_induction_on generalizing X α b with
  | h n ih =>
    cases isEmpty_or_nonempty α with
    | inl _ =>
      rw [normPress_empty _ _ ht]
      exact le_add_of_nonneg_right (EReal.coe_nonneg.mpr (Finset.sum_nonneg
        fun j _ => integral_nonneg (hpos j)))
    | inr hα =>
      obtain ⟨i⟩ := hα
      have hlt : Nat.card {j // j ≠ i} < n := by
        rw [← h]
        exact Finite.card_subtype_lt fun hi => hi rfl
      obtain ⟨G, b', hG, hzero, hsum, hb', hpos', hcov⟩ :=
        peel (T := T) (M := M) (x := x) (z := z) hb hpos hr i
      rw [T.normPress_split P ht w M x i]
      apply EReal.sub_le_of_le_add
      refine (ih _ hlt (T.mask (M i) (x i)) (BoseWeight.rename Sum.inl w)
        (fun j : {j // j ≠ i} => M j) (fun j => Signal.rename Sum.inl (x j))
        (fun j => Signal.rename Sum.inl (z j)) hb' hpos' (fun j => hcov j) rfl).trans ?_
      rw [← hsum, EReal.coe_add, add_right_comm _ (_ + _), ← add_assoc]
      exact add_le_add_left (Mask.Law.upper T P ht w _ hG hzero) _

/-- Upper bound with individual costs, relative to the base system. -/
lemma normPress_le_base_sum [Fintype α] {g : α → PL}
    (hr : ∀ i, T.Read (x i) (g i)) (hg : ∀ i, (M i).profile 0 < g i 0) :
    T.normPress P t M x w ≤ T.press P t w +
      (↑(∑ i, ∫ p, ((M i).profile p - g i p)⁺ ∂bose t) : EReal) := by
  refine T.normPress_le_base_budget P ht w M x x (fun i => PL.integrable_excess (hg i) t)
    (fun _ _ => posPart_nonneg _) ?_
  exact fun i => ⟨g i, hr i, hg i, .inr ⟨i, rfl, fun _ => sub_le_iff_le_add'.mp (le_max_left ..)⟩⟩

/-- Upper bound with individual costs, relative to another mask family. -/
lemma normPress_le_sum [Fintype α] {g : α → PL}
    (hr : ∀ i, (T.masks N y).Read (Signal.rename Sum.inl (x i)) (g i))
    (hg : ∀ i, (M i).profile 0 < g i 0) :
    T.normPress P t M x w ≤ T.normPress P t N y w +
      (↑(∑ i, ∫ p, ((M i).profile p - g i p)⁺ ∂bose t) : EReal) :=
  T.normPress_compare P ht w M x N y (normPress_le_base_sum _ _ ht _ _ _ hr hg)

end
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_MaskPrice_API
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Upper bounds for mask price

Specializations of the envelope inequalities for normalized pressure.
-/

section

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Pricing

variable [Mask.Law] {R K L α β : Type} [CommRing R] [Field K]
  [Finite L] [Nonempty L] [Finite β]
  (P : Pricing R K) {t : ℝ} (ht : 0 < t)
  (V : View Plane L) {M : α → Mask} (hM : ∀ i, (M i).profile 0 < 0) (x : α → L → R)
  {N : β → Mask} (hN : ∀ i, (N i).profile 0 < 0) (y : β → L → R)
include ht hM

include hN

/-- Comparison up to a per-mask excess budget. -/
lemma maskPrice_le_sum [Fintype α] {g : α → PL}
    (hr : ∀ i, (V.maskBose N y).Read (Signal.C (x i)) (g i))
    (hg : ∀ i, (M i).profile 0 < g i 0) :
    P.maskPrice t V M x ≤ P.maskPrice t V N y +
      ∑ i, ∫ p, ((M i).profile p - g i p)⁺ ∂bose t := by
  rw [← EReal.coe_le_coe_iff, EReal.coe_add, P.coe_maskPrice ht V hM,
    P.coe_maskPrice ht V hN]
  exact Bose.normPress_le_sum _ _ ht _ _ _ _ _
    (fun i => by rw [Signal.rename_C]; exact hr i) hg

end OAI.NumberTheory.ExtendedRiemannHypothesis.Pricing
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_MaskPrice_Convex
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_profile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_sideProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.powers_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_toPL _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.loweredDual_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_dual _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pricing.adjust_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.center_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_id _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_empty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copy_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copy_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.expand_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.has_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.join_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.join_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.map_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.map_id _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_finset_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.separates_map_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_layout _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_map _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.norm_axis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Mask price convexity

For positive scale `t` and a family of masks over finite labels, consider

* shifting each mask (varying its intercepts by a common additive term);
* scaling each mask by an arbitrary positive factor.

In each case price is jointly convex in these parameters while each
profile stays negative at zero. This is because the raw pressure is
convex, while the dummy pressures are affine along these variations
(constant in the first case and proportional to scale in the second).

Here we give forms convenient for sensors (shift) and probes (scaling).
-/

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {R K L α : Type} [CommRing R] [Field K] [Finite L]
variable [Mask.Law]

private theorem place_le [Fintype α] {X : Type} [Finite X]
    (P : Pricing R K) {t : ℝ} (ht : 0 < t)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v = 1)
    (W : Bose R L X)
    (r₁ r₂ : X → Pair) (a₁ a₂ : W.I → Pair)
    {p p₁ p₂ : ℝ} {d d₁ d₂ : α → ℝ}
    (h : W.press P t = ↑(p + ∑ i, d i))
    (h₁ : (W.place r₁ a₁).press P t = ↑(p₁ + ∑ i, d₁ i))
    (h₂ : (W.place r₂ a₂).press P t = ↑(p₂ + ∑ i, d₂ i))
    (hr : ∀ i, u • r₁ i + v • r₂ i = W.row i)
    (ha : ∀ i, u • a₁ i + v • a₂ i = W.loc i)
    (hd : ∀ i, d i = u * d₁ i + v * d₂ i) :
    p ≤ u * p₁ + v * p₂ := by
  have b := (Bose.Law.at_scale P ht).press_convex W r₁ r₂ a₁ a₂ hu hv hs 1
  rw [show u • r₁ + v • r₂ = W.row from funext hr,
      show u • a₁ + v • a₂ = W.loc from funext ha,
      show W.place W.row W.loc = W from rfl, h, h₁, h₂,
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at b
  simp_rw [hd] at b
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at b
  linarith

variable [Nonempty L] [Finite α]

/-- Mask price is convex in per-mask intercept shifts. -/
theorem Pricing.maskPrice_shift
    (P : Pricing R K) {t : ℝ} (ht : 0 < t)
    (V : View Plane L) (m : α → Mask) (x : α → L → R) :
    ConvexOn ℝ {c : α → ℝ | ∀ i, (m i).profile 0 + c i < 0}
      (fun c ↦ P.maskPrice t V (fun i ↦ (m i).shift (c i)) x) := by
  cases nonempty_fintype α
  let ms (c : α → ℝ) i := (m i).shift (c i)
  let S := {c : α → ℝ | ∀ i, (m i).profile 0 + c i < 0}
  have hneg {c} (hc : c ∈ S) (i) : (ms c i).profile 0 < 0 := by
    rw [Mask.shift_profile_apply]
    exact hc i
  have hS : Convex ℝ S := by
    intro b hb c hc u v hu hv hs i
    exact lt_sub_iff_add_lt'.mp <| (convex_Iio _)
      (lt_sub_iff_add_lt'.mpr (hb i)) (lt_sub_iff_add_lt'.mpr (hc i)) hu hv hs
  refine ⟨hS, ?_⟩
  intro b hb c hc u v hu hv hs
  let d := u • b + v • c
  let W₁ := V.maskBose (ms b) x
  let W₂ := V.maskBose (ms c) x
  have eqn (i : α) (a : Pair) :
      u • (a + ⟨0, b i⟩) + v • (a + ⟨0, c i⟩) = a + ⟨0, d i⟩ := by
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hs, one_smul]
    refine congrArg (a + ·) ?_
    ext1 <;> simp [d]
  refine place_le P ht hu hv hs (V.maskBose (ms d) x) W₁.row W₂.row W₁.loc W₂.loc
    (P.press_maskBose ht V (hneg (hS hb hc hu hv hs)) x)
    (P.press_maskBose ht V (hneg hb) x)
    (P.press_maskBose ht V (hneg hc) x) ?_ ?_ ?_
  · rintro (_ | ⟨i, y⟩)
    · contradiction
    exact eqn i ((m i).row y)
  · rintro (_ | ⟨i, a⟩)
    · contradiction
    change u • (ms b i).tapLoc a + v • (ms c i).tapLoc a = (ms d i).tapLoc a
    rw [Mask.shift_tapLoc, Mask.shift_tapLoc, Mask.shift_tapLoc]
    exact eqn ..
  · intro i
    simp only [ms, Mask.dummy, Mask.shift_dummyProfile]
    rw [← add_mul, hs, one_mul]

end OAI.NumberTheory.ExtendedRiemannHypothesis
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Sensor_Read
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The read of a sensor -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensors

open OAI.NumberTheory.Transcendence.Tensor (Plane)

lemma Has.read {R L : Type} [CommRing R]
    {S : Sensors R L} {z : L → R} {t : Tent}
    (V : View Plane L) (h : S.Has z t) :
    (S.bose V).Read (Signal.C z) t.mask.profile := by
  obtain ⟨i, rfl, rfl⟩ := h
  exact V.read_maskBose S.masks S.z i

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensors
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Primes_Digit_Width
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

open NumberField

variable {K : Type*} [Field K] [NumberField K] {x : 𝓞 K} {h : ℝ}

/-- A map from the ring of integers into `ℂ` extends to the number field. -/
lemma exists_embedding_of_ringOfIntegers (σ : 𝓞 K →+* ℂ) :
    ∃ σ' : K →+* ℂ, ∀ x : 𝓞 K, σ' x = σ x := by
  have inj : Function.Injective σ := by
    let := σ.toAlgebra
    exact Algebra.IsAlgebraic.injective_tower_top (R := ℤ) (𝓞 K)
      (FaithfulSMul.algebraMap_injective ℤ ℂ)
  exact ⟨IsFractionRing.lift inj, IsFractionRing.lift_algebraMap inj⟩

omit [NumberField K] in
lemma WidthLE.embedding (hx : WidthLE x h) (σ : K →+* ℂ) :
    ‖σ x‖ ≤ Real.exp h :=
  hx (σ.comp (algebraMap _ _))

omit [NumberField K] in
lemma WidthLE.place (hx : WidthLE x h) (v : InfinitePlace K) :
    v x ≤ Real.exp h := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact hx.embedding _

lemma WidthLE.of_embedding (hx : ∀ σ : K →+* ℂ, ‖σ x‖ ≤ Real.exp h) : WidthLE x h := by
  intro σ
  obtain ⟨σ', hσ'⟩ := exists_embedding_of_ringOfIntegers σ
  rw [← hσ' x]
  exact hx σ'

lemma WidthLE.of_place (hx : ∀ v : InfinitePlace K, v x ≤ Real.exp h) : WidthLE x h :=
  .of_embedding fun σ => hx (.mk σ)

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Sensor_ProductFormula
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_unit _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_toPL _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.loweredDual_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_dual _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pricing.adjust_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_twist _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_id _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_mul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_one _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_uniformizer _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Idele.count_ideal _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subgroup_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subring_fin _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.fin_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sensor product formula

Completes the sensor laws. For `Law.pf`:

1. Apply the product formula to all sensors (old and new), with
   intercept penalties (see `Arch.pf_sensor`).
2. Restore the non-uniform penalties using the mask and dummy estimates.
3. Take `t` to infinity.
4. Restore the shifts on old sensors using their charge bound.
-/

noncomputable section

/-!
## Damping a sensor

Lower *all* intercepts of the mask by an amount `r`, then the
head branch by an extra `p` and the non-row taps of the side branch
by an extra `q`. Estimate the cost of those extra changes using a
`ValidCut` called `d`. We are free to choose `q` sufficiently small.

There are two types of costs.

* Covering the original (uniformly lowered) profile from the damped
  profile, with zero also available. This needs to pay only to
  the right of `d`, since the original mask profile is nonpositive
  further left, and the original profile exceeds the damped by
  at most `p` (when `q ≤ p`). We will apply this via the envelope
  theorem.
* The dummy change. The dummy integrand for a sensor is max of the two
  branches minus the row line. Uniform shifts have no effect. To the
  right of `d`, pay `p`. To the left, the side branch already
  dominated, so pay just `q` (zero on a neighborhood of zero,
  where the unchanged row line dominates).
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation

open OAI.NumberTheory.Transcendence.Tensor MeasureTheory Filter
open scoped Topology RealInnerProductSpace

namespace Tent

lemma fee_nonneg {p : ℝ} (hp : 0 ≤ p) (d x : ℝ) : 0 ≤ fee p d x :=
  ite_nonneg hp le_rfl

variable {p q d t : ℝ}

private lemma budget_aux {u : Plane} (ht : 0 < t) (hu : ‖u‖ = 1) (hp : 0 ≤ p) (hd : 0 < d) :
    Integrable (fun P => fee p d ⟪u, P⟫) (bose t) ∧
    (∫ P, fee p d ⟪u, P⟫ ∂(bose t)) ≤ p / d := by
  let s := {P | d < ⟪u, P⟫}
  have hs : MeasurableSet s := measurableSet_lt measurable_const (by fun_prop)
  have h : bose t s = _ := BoseMeasure.mass ht hu hd
  have he : (fun P => fee p d ⟪u, P⟫) = s.indicator (fun _ => p) := by
    ext P; simp [fee, s, Set.indicator]
  rw [he]
  refine ⟨(integrable_indicator_iff hs).mpr
    (integrableOn_const (by rw [h]; exact ENNReal.ofReal_lt_top.ne)), ?_⟩
  rw [integral_indicator hs, setIntegral_const, smul_eq_mul, measureReal_def,
    h, ENNReal.toReal_ofReal (BoseMeasure.tail_nonneg ht hd), mul_comm _ p, div_eq_mul_inv p]
  apply mul_le_mul_of_nonneg_left _ hp
  rw [BoseMeasure.tail, div_div, ← one_div]
  apply one_div_le_one_div_of_le hd
  exact (div_le_iff₀ ht).mp (by linarith only [Real.add_one_le_exp (d / t)])

lemma budget (ht : 0 < t) (hp : 0 ≤ p) (hd : 0 < d) :
    Integrable (fun P : Plane => fee p d (P 0)) (bose t) ∧
    (∫ P, fee p d (P 0) ∂(bose t)) ≤ p / d := by
  simpa using budget_aux ht norm_axis hp hd

variable {s : Tent} (r : ℝ) {x : ℝ}

private lemma row_damp : (s.damp r p q).row x = s.row x - max r 0 :=
  Line.lower_apply ..

private lemma f_damp (hp : 0 ≤ p) :
    (s.damp r p q).f x = s.f x - (max r 0 + p) := by
  apply eq_of_forall_ge_iff
  intro
  simp only [f_le, sub_le_iff_le_add, damp, Line.lower_apply, max_eq_left hp]

private lemma g_damp (hq : 0 ≤ q) :
    s.g x ≤ (s.damp r p q).g x + (max r 0 + q) := by
  rw [g_le]
  constructor
  · have h := (s.damp r p q).row_le x
    rw [row_damp] at h
    linarith only [h, hq]
  · intro j
    rw [← sub_le_iff_le_add, ← Line.lower_apply]
    nth_rw 1 [← max_eq_left hq]
    exact (s.damp r p q).side_le x j

/-- Cover the uniformly lowered mask with the damped one and a half-line fee. -/
lemma lower_le_damp (hd : s.ValidCut d) (hq : 0 ≤ q) (hqp : q ≤ p) (x : ℝ) :
    (s.lower r).W x ≤ max ((s.damp r p q).W x) 0 + fee p d x := by
  rw [W_lower, fee]
  split_ifs with hx
  · refine le_trans ?_ (add_le_add_left (le_max_left _ _) _)
    unfold W
    rw [← min_add_add_right, sub_eq_add_neg, ← min_add_add_right]
    apply min_le_min
    · rw [f_damp _ (hq.trans hqp)]
      exact le_of_eq (by ring)
    · linarith only [g_damp (p := p) (s := s) (x := x) r hq, hqp]
  · rw [add_zero]
    exact le_max_of_le_right (sub_nonpos.mpr
      ((hd.nonpos (le_of_not_gt hx)).trans (le_max_right _ _)))

private lemma dummy_formula (s : Tent) (P : Plane) :
    s.mask.dummyProfile P = max (s.f (P 0)) (s.g (P 0)) - s.row (P 0) := by
  have hr : s.mask.row () P = s.row (P 0) := Line.pair_apply ..
  rw [Mask.dummyProfile_apply, Fintype.sum_unique, mask_headProfile, mask_sideProfile,
    mask_profile, hr, W]
  linarith only [min_add_max (s.f (P 0)) (s.g (P 0))]

private lemma row_near (hd : 0 < d) (s : Tent) :
    ∃ η, 0 < η ∧ η ≤ d ∧ ∀ x : ℝ, |x| ≤ η → s.g x ≤ s.row x := by
  have h : ∀ᶠ x in 𝓝 (0 : ℝ), s.g x ≤ s.row x := by
    simp only [g_le, le_refl, true_and, eventually_all]
    intro j
    exact ((s.side j).continuous.continuousAt.eventually_lt
      s.row.continuous.continuousAt (by simpa using s.side_lt j)).mono
        fun _ h => h.le
  obtain ⟨η, hη, hn⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  exact ⟨min η d, lt_min hη hd, min_le_right .., fun x h =>
    hn (by simpa [Metric.mem_closedBall] using (le_min_iff.mp h).1)⟩

private lemma dummy_loss (hd : s.ValidCut d) (hq : 0 ≤ q) (hqp : q ≤ p)
    {η : ℝ} (hn : ∀ x : ℝ, |x| ≤ η → s.g x ≤ s.row x) (P : Plane) :
    s.mask.dummyProfile P - (s.damp r p q).mask.dummyProfile P ≤
      fee p d (P 0) + (fee q η (P 0) + fee q η (-(P 0))) := by
  rw [dummy_formula, dummy_formula, row_damp]
  generalize P 0 = x
  have hp := hq.trans hqp
  have hf := le_max_left ((s.damp r p q).f x) ((s.damp r p q).g x)
  have hg := le_max_right ((s.damp r p q).f x) ((s.damp r p q).g x)
  have hf' := f_damp (s := s) (q := q) (x := x) r hp
  have hg' := g_damp (s := s) (p := p) (x := x) r hq
  have hnn := add_nonneg (fee_nonneg hq η x) (fee_nonneg hq η (-x))
  rcases lt_or_ge d x with hx | hx
  · rw [fee, ite_eq_left hx]
    rcases max_choice (s.f x) (s.g x) with e | e
    · linarith only [e, hf, hf', hnn]
    · linarith only [e, hg, hg', hnn, hqp]
  · rw [fee, ite_eq_right hx.not_gt, zero_add,
      max_eq_right ((s.f_mono hx).trans (hd.2.2.trans (s.g_anti hx)))]
    rcases le_or_gt |x| η with h | h
    · have hr := (s.damp r p q).row_le x
      rw [row_damp] at hr
      linarith only [hn x h, hg, hr, hnn]
    · have hz : q ≤ fee q η x + fee q η (-x) := by
        rcases lt_max_iff.mp h with h | h
        · rw [fee, ite_eq_left h]
          exact le_add_of_nonneg_right (fee_nonneg hq ..)
        · rw [add_comm, fee, ite_eq_left h]
          exact le_add_of_nonneg_right (fee_nonneg hq ..)
      linarith only [hg, hg', hz]

/-- Choose affordable positive side penalties. `a` allows factoring out a
shared scaling parameter as in the product formula inequality. -/
lemma exists_damp
    (hd : s.ValidCut d) (hp : 0 < p) {a : ℝ} (ha : 0 < a) :
    ∃ δ : ℝ, 0 < δ ∧ a * δ ≤ p ∧ ∀ t : ℝ, 0 < t →
      s.mask.dummy t ≤ (s.damp r p (a * δ)).mask.dummy t + 3 * (p / d) := by
  obtain ⟨η, hη, hηd, hn⟩ := row_near hd.1 s
  let q := η * (p / d)
  have hq : 0 < q := mul_pos hη (div_pos hp hd.1)
  have hqp : q ≤ p := by
    unfold q
    calc
      _ ≤ d * (p / d) := mul_le_mul_of_nonneg_right hηd (div_pos hp hd.1).le
      _ = p := mul_div_cancel₀ p hd.1.ne'
  refine ⟨q / a, div_pos hq ha, ?_⟩
  rw [mul_div_cancel₀ q ha.ne']
  refine ⟨hqp, fun t ht => ?_⟩
  obtain ⟨if₁, hf₁⟩ := budget ht hp.le hd.1
  obtain ⟨if₂, hf₂⟩ := budget ht hq.le hη
  have hf₃ := budget_aux ht (u := -axis) (by simp) hq.le hη
  simp only [inner_neg_left, axis_inner] at hf₃
  obtain ⟨if₃, hf₃⟩ := hf₃
  have hi := s.mask.integrable_dummyProfile t
  have hi' := (s.damp r p q).mask.integrable_dummyProfile t
  rw [add_comm, ← sub_le_iff_le_add, Mask.dummy, Mask.dummy,
    ← integral_sub hi hi']
  have h := integral_mono (hi.sub hi')
    (if₁.add (if₂.add if₃)) (dummy_loss r hd hq.le hqp hn)
  rw [integral_add' if₁ (if₂.add if₃), integral_add' if₂ if₃] at h
  have : q / η = p / d := mul_div_cancel_left₀ (p / d) hη.ne'
  exact h.trans (by linarith only [hf₁, hf₂, hf₃, this])

end Tent
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation

/-!
## Barred limits

Existence by a mask bound uniform over scale `t > 0`. The key
simplification here (as compared to general masks) is that despite
the two potentially unbounded branches, each sensor profile `W`
is actually bounded above. Thus the upper bound suffices for a
**finite** ultralimit.

Also derive monotonicity, convexity, and generic `Charged` from
the mask bounds at fixed `t`.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensors
open Filter Topology OAI.NumberTheory.Transcendence.Tensor Real NumberField MeasureTheory

variable [Mask.Law] {R A L : Type} [CommRing R] [Field A] [Finite L] [Nonempty L]

/-- Pay half-line fees to change systems, using per-sensor cover
or cover by zero. -/
lemma price_fee
    (S T : Sensors R L) (V : View Plane L) (P : Pricing R A) {t : ℝ} (ht : 0 < t)
    (p d : S.I → ℝ) (hp : ∀ i, 0 ≤ p i) (hd : ∀ i, 0 < d i)
    (h : ∀ i, (∀ x, (S.tent i).W x ≤ Tent.fee (p i) (d i) x) ∨
      ∃ τ, T.Has (S.z i) τ ∧ ∀ x,
        (S.tent i).W x ≤ max (τ.W x) 0 + Tent.fee (p i) (d i) x) :
    S.price V P t ≤ T.price V P t + ∑ i, p i / d i := by
  have aux (i : S.I) : ∃ g : PL,
      (T.bose V).Read (Signal.C (S.z i)) g ∧ (S.masks i).profile 0 < g 0 ∧
      ∀ x, (S.masks i).profile x ≤ g x + Tent.fee (p i) (d i) (x 0) := by
    have hz : (T.bose V).Read (Signal.C (S.z i)) 0 := by
      rw [← Pair.pl_zero]
      exact .tap (.center _)
    rcases h i with h | ⟨τ, h, h'⟩
    · exact ⟨0, hz, S.neg i, fun x => by simpa [masks] using h (x 0)⟩
    · refine ⟨_, (Has.read V h).sup hz, (S.neg i).trans_le (le_max_right ..), ?_⟩
      exact fun x => by simpa [masks] using h' (x 0)
  choose g hr hg h using aux
  apply le_trans (Pricing.maskPrice_le_sum P ht V S.neg S.z T.neg T.z hr hg)
  apply add_le_add le_rfl
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨hi, hb⟩ := Tent.budget ht (hp i) (hd i)
  refine le_trans (integral_mono_of_nonneg (.of_forall fun _ => posPart_nonneg _) hi ?_) hb
  exact .of_forall fun x => max_le (sub_le_iff_le_add'.mpr (h i x)) (Tent.fee_nonneg (hp i) _ _)

lemma price_mono
    (V : View Plane L) (P : Pricing R A) {t : ℝ} (ht : 0 < t)
    {S T : Sensors R L}
    (h : ∀ j, (∀ x, (S.tent j).W x ≤ 0) ∨ ∃ t, T.Has (S.z j) t ∧
      ∀ x, (S.tent j).W x ≤ max (t.W x) 0) :
    S.price V P t ≤ T.price V P t := by
  simpa using S.price_fee T V P ht (fun _ => 0) (fun _ => 1)
    (fun _ => le_rfl) (fun _ => zero_lt_one) (by simpa using h)

lemma price_empty
    (V : View Plane L) (P : Pricing R A) {t : ℝ} (ht : 0 < t) :
    empty.price V P t = P.price.center V := by
  have : IsEmpty (empty : Sensors R L).I := inferInstanceAs (IsEmpty Empty)
  exact Pricing.maskPrice_empty P ht V _ _

lemma tendsto_price (S : Sensors R L) (V : View Plane L) (P : Pricing R A) :
    Tendsto (S.price V P) barFilter (𝓝 (S.bar V P)) := by
  choose d hd using fun i => (S.tent i).exists_validCut
  let p (i : S.I) := max (S.tent i).row.b 0
  have bound : Set.Icc (P.price.center V) (P.price.center V + ∑ i, p i / d i)
      ∈ Ultrafilter.map (S.price V P) (Ultrafilter.of atTop) := by
    apply barFilter_pos.mono
    intro t ht
    rw [← price_empty V P ht]
    refine ⟨price_mono V P ht (fun i => Empty.elim i), ?_⟩
    refine S.price_fee _ V P ht p d (fun _ => le_max_right ..) (fun i => (hd i).1) ?_
    refine fun i => .inl (fun x => ?_)
    rw [Tent.fee]
    split_ifs with hx
    · exact ((S.tent i).W_le x).trans (le_max_left ..)
    · exact (hd i).nonpos (le_of_not_gt hx)
  obtain ⟨x, _, hx⟩ := isCompact_Icc.ultrafilter_le_nhds' _ bound
  exact tendsto_nhds_limUnder ⟨x, hx⟩

lemma convex_bar (S T : Sensors R L) (V : View Plane L) (P : Pricing R A) :
    ConvexOn ℝ (Set.Ici 0) (fun r => (S ++ T.lower (fun _ => r)).bar V P) := by
  refine ⟨convex_Ici _, fun x hx y hy a b ha hb hab => ?_⟩
  apply le_of_tendsto_of_tendsto (tendsto_price ..)
    (((tendsto_price ..).const_smul a).add ((tendsto_price ..).const_smul b))
  filter_upwards [barFilter_pos] with t ht
  let U := S ++ T
  let c (r : ℝ) : U.I → ℝ := Sum.elim (fun _ => 0) (fun _ => -r)
  have he (r : ℝ) (hr : 0 ≤ r) :
      (S ++ T.lower (fun _ => r)).price V P t =
      P.maskPrice t V (fun i => (U.masks i).shift (c r i)) U.z := by
    apply congrArg (fun M => P.maskPrice t V M U.z)
    funext i
    rcases i with i | i
    · change (S.tent i).mask = (S.tent i).mask.shift 0
      simpa only [Tent.lower_zero, max_self, neg_zero] using (S.tent i).mask_lower 0
    · change ((T.tent i).lower r).mask = (T.tent i).mask.shift (-r)
      rw [Tent.mask_lower, max_eq_left hr]
  have hc (r : ℝ) (hr : 0 ≤ r) (i : U.I) : (U.masks i).profile 0 + c r i < 0 := by
    apply add_neg_of_neg_of_nonpos (U.neg i)
    rcases i with i | i
    · exact le_rfl
    · exact neg_nonpos.mpr hr
  have hc' : c (a • x + b • y) = a • c x + b • c y := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply]
    rcases i with i | i <;> simp [c, neg_add_rev, add_comm]
  rw [he _ ((convex_Ici 0) hx hy ha hb hab), he x hx, he y hy, hc']
  exact (Pricing.maskPrice_shift P ht V U.masks U.z).2 (hc x hx) (hc y hy) ha hb hab

private lemma bar_lower
    (S T : Sensors R L) (V : View Plane L) (P : Pricing R A)
    (p d : S.I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hd : ∀ i, (S.tent i).ValidCut (d i)) :
    (S ++ T).bar V P - (S.lower p ++ T).bar V P ≤ ∑ i, p i / d i := by
  rw [sub_le_iff_le_add']
  apply le_of_tendsto_of_tendsto (tendsto_price ..)
    ((tendsto_price ..).add_const _)
  filter_upwards [barFilter_pos] with t ht
  refine le_trans (price_fee (S ++ T) (S.lower p ++ T) V P ht
    (Sum.elim p (fun _ => 0)) (Sum.elim d (fun _ => 1))
    (Sum.rec hp fun _ => le_rfl)
    (Sum.rec (fun i => (hd i).1) (fun _ => zero_lt_one)) ?_) ?_
  · rintro (i | i)
    · refine .inr ⟨_, ((S.lower p).has i).inl T, fun x => ?_⟩
      change (S.tent i).W x ≤ max (((S.tent i).lower (p i)).W x) 0 +
        Tent.fee (p i) (d i) x
      rw [Tent.W_lower, max_eq_left (hp i), Tent.fee]
      split_ifs with hx
      · exact sub_le_iff_le_add.mp (le_max_left ..)
      · rw [add_zero]
        exact ((hd i).nonpos (le_of_not_gt hx)).trans (le_max_right ..)
    · refine .inr ⟨_, (T.has i).inr _, fun x => ?_⟩
      simp only [Sum.elim_inr, Tent.fee_zero, add_zero]
      exact le_max_left ..
  · simp [sum_append]

variable {K : Type} [Field K] [NumberField K]

lemma charged_generic (S : Sensors (𝓞 K) L) (V : View Plane L) (P : Pricing (𝓞 K) A) :
    ∃ U, 0 ≤ U ∧ S.Charged V P U := by
  obtain ⟨h, hh, hw⟩ : ∃ h, 0 ≤ h ∧ ∀ i l, WidthLE (S.z i l) h := by
    let f (x : S.I × L × InfinitePlace K) := x.2.2 (S.z x.1 x.2.1)
    obtain ⟨h, h'⟩ := (Set.finite_range f).bddAbove
    refine ⟨max h 0, le_max_right .., fun i l => WidthLE.of_place fun v => ?_⟩
    exact (h' (Set.mem_range_self (i, l, v))).trans
      ((le_max_left h 0).trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)))
  choose d hd using fun i => (S.tent i).exists_validCut
  refine ⟨(∑ i, h / d i) + 4 * (∑ i, 1 / d i), ?_,
    fun _ => h, fun _ => 0, d, fun _ => hh, fun _ => le_rfl, hw, hd,
    fun T a ha => ?_⟩
  · exact add_nonneg (Finset.sum_nonneg fun i _ => div_nonneg hh (hd i).1.le)
      (mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun i _ => div_nonneg zero_le_one (hd i).1.le))
  · simpa [Finset.mul_sum, mul_div_assoc] using
      S.bar_lower T V P (fun _ => a * h) d (fun _ => mul_nonneg ha hh) hd

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensors

/-! ## Product formula -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensors
open Filter Topology OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith NumberField Real

variable [Mask.Law]
section
variable {R A L : Type} [CommRing R] [Field A] [Finite L] [Nonempty L]
    (S : Sensors R L) (V : View Plane L)

private lemma press_eq (P : Pricing R A) {t : ℝ} (ht : 0 < t) :
    (S.bose V).press P t = ↑(S.price V P t + S.dummy t : ℝ) :=
  Pricing.press_maskBose P ht V S.neg S.z

/-- Choose side penalties and budget to pay for nonuniform damping. -/
private lemma restore
    (P : Pricing R A) {a : ℝ} (ha : 0 < a)
    (r p d : S.I → ℝ) (hp : ∀ j, 0 < p j) (cut : ∀ j, (S.tent j).ValidCut (d j)) :
    ∃ δ : S.I → ℝ, (∀ j, 0 < δ j) ∧ ∀ t : ℝ, 0 < t →
      let T := S.damp r p (fun j => a * δ j)
      (S.lower r).price V P t + S.dummy t ≤
        T.price V P t + T.dummy t + 4 * ∑ j, p j / d j := by
  choose δ hδ hδ' hd using fun j => Tent.exists_damp (r j)
    (cut j) (hp j) ha
  refine ⟨δ, hδ, ?_⟩
  intro t ht T
  have hdum : S.dummy t ≤ T.dummy t + 3 * ∑ j, p j / d j := by
    unfold dummy
    change (∑ j : S.I, _) ≤ (∑ j : S.I, (T.masks j).dummy t) + _
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => hd j t ht
  have hprice : (S.lower r).price V P t ≤ T.price V P t + ∑ j, p j / d j := by
    refine price_fee (S.lower r) T V P ht p d (fun j => (hp j).le) (fun j => (cut j).1) ?_
    exact fun j => .inr ⟨_, T.has j,
      Tent.lower_le_damp (r j) (cut j) (mul_pos ha (hδ j)).le (hδ' j)⟩
  linarith only [hdum, hprice]

end

section
variable {K A L : Type} [Field K] [NumberField K] [Field A] [Finite L] [Nonempty L]
    {H : ColdPrice A} {i : K →+* A} (hPF : H.ProductFormulaAt i)
    {V : View Plane L} {S : Sensors (𝓞 K) L} {M c : ℝ}
    (h R d : S.I → ℝ)
    (hh : ∀ j, 0 ≤ h j + R j)
    (hw : ∀ j l, WidthLE (S.z j l) (h j))
    (cut : ∀ j, (S.tent j).ValidCut (d j))
    {D : Finset (FinPlace K)}
    (hm : M = ∑ v : D, v.val.place.weight)
    (hM : 0 < M) (hc : 0 < c)
include hPF hh hw cut hm hM hc

/-- Before limits. Combining the product formula with restoration and cancelling dummies. -/
private lemma pf_price :
    ∃ C : ℝ, ∀ (t : ℝ) (ht : 0 < t),
    ∃ P : ∀ v : D, H.Sample i (c / t) v,
      M * (S.lower (fun j => c / M * (h j + R j))).price V (H.global i) t ≤
        (∑ v : D, v.val.place.weight *
          S.price V ((P v).pricing (div_pos hc ht).le) t) +
          c / t * C + c * (4 * ∑ j, exp (-R j) / d j) := by
  let r j := c / M * (h j + R j)
  let p j := c / M * exp (-R j)
  obtain ⟨δ, hδ, hr⟩ := S.restore V (H.global i) (div_pos hc hM) r p d
    (fun j => mul_pos (div_pos hc hM) (exp_pos _)) cut
  let T := S.damp r p (fun j => c / M * δ j)
  obtain ⟨C, hC⟩ := Arch.pf_sensor S V h R δ hh hδ (fun j l => (hw j l).place) hPF
  refine ⟨C, fun t ht => ?_⟩
  obtain ⟨P, hP⟩ := hC D M c t hm hM hc ht _
    (fun _ Q => S.price V (Q.pricing (div_pos hc ht).le) t + S.dummy t)
    (T.press_eq V (H.global i) ht) (fun _ _ => S.press_eq V _ ht)
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← hm] at hP
  have hsum : M * (∑ j, p j / d j) = c * ∑ j, exp (-R j) / d j := by
    simp only [p, mul_div_assoc, ← Finset.mul_sum]
    rw [← mul_assoc, mul_div_cancel₀ c hM.ne']
  exact ⟨P, by linear_combination M * hr t ht + hP + 4 * hsum⟩

/-- Product formula at barred limits, without old sensors. -/
private lemma pf_bar {B : D → ℝ}
    (hb : ∀ ε > 0, ∀ᶠ t in barFilter,
        ∀ (v : D) (p : H.Sample i (c / t) v) (ht : 0 ≤ c / t),
          S.price V (p.pricing ht) t ≤ B v + ε) :
    M * (S.lower (fun j => c / M * (h j + R j))).bar V (H.global i) ≤
      (∑ v : D, v.val.place.weight * B v) + c * (4 * ∑ j, exp (-R j) / d j) := by
  obtain ⟨C, hC⟩ := pf_price (V := V) (S := S) hPF h R d hh hw cut hm hM hc
  have hz : Tendsto (fun t => c / t * C) barFilter (𝓝 0) := by
    simpa using ((tendsto_const_nhds.div_atTop (tendsto_id.mono_left barFilter_le)
      (a := c)).mul_const C)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [add_right_comm, ← add_zero ((∑ v : D, _) + ε)]
  apply le_of_tendsto_of_tendsto ((tendsto_price ..).const_mul M)
    ((hz.const_add _).add_const _)
  filter_upwards [barFilter_pos, hb _ (div_pos hε hM)] with t ht hb'
  obtain ⟨P, hP⟩ := hC t ht
  apply hP.trans
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  apply le_trans (Finset.sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_left (hb' v _ _) v.val.place.weight_pos.le)
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← hm, mul_div_cancel₀ ε hM.ne']
  exact le_rfl

end

/-- Sensor laws from mask estimates and product formula. -/
theorem law_q846_oai : Law where
  tendsto := tendsto_price
  mono V P _ _ h := le_of_tendsto_of_tendsto (tendsto_price ..) (tendsto_price ..)
    (barFilter_pos.mono fun _ ht => price_mono V P ht h)
  convex := convex_bar
  exists_charged := charged_generic
  pf := by
    intro K A L _ _ _ _ _ H i hPF V S T U h R M c d D B old hh hR hw cut hm hM hc hb
    obtain ⟨h', R', d', hh', hR', hw', cut', pay⟩ := old
    have bound := pf_bar (S := S ++ T) hPF
      (Sum.elim h' (fun _ => h)) (Sum.elim R' (fun _ => R)) (Sum.elim d' d)
      (Sum.rec (fun j => add_nonneg (hh' j) (hR' j)) (fun _ => add_nonneg hh hR))
      (Sum.rec hw' hw) (Sum.rec cut' cut) hm hM hc hb
    let r (_ : T.I) := c / M * (h + R)
    have e :
        (fun j : (S ++ T).I => c / M * (Sum.elim h' (fun _ => h) j +
          Sum.elim R' (fun _ => R) j)) =
        Sum.elim (fun j => c / M * (h' j + R' j)) r := by
      funext j; cases j <;> rfl
    rw [e, lower_append, sum_append] at bound
    simp only [Sum.elim_inl, Sum.elim_inr] at bound
    have paid := mul_le_mul_of_nonneg_left (pay (T.lower r) _ (div_pos hc hM).le) hM.le
    rw [← mul_assoc, mul_div_cancel₀ c hM.ne'] at paid
    linear_combination bound + paid

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensors
end
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensors.law_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensors.law_q846_oai
